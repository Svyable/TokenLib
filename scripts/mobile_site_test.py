# SPDX-License-Identifier: 0BSD
"""Smoke-test the exact static artifact, including narrow touch viewports.

Run against a locally prepared Pages folder: python scripts/mobile_site_test.py DIRECTORY
Requires Playwright and its installed Chromium (or Chrome on PATH).
"""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread
import json
import shutil
import sys
from playwright.sync_api import sync_playwright, expect

PAGES = ['', 'contribute.html', 'query.html', 'atlas.html', 'notation.html', 'workshop.html']

def check_page(page, url, path, width):
    errors = []
    page.on("pageerror", lambda error: errors.append(error))
    page.goto(url + path)
    page.wait_for_load_state("networkidle")
    assert page.evaluate("document.documentElement.clientWidth") == width
    assert page.evaluate("document.documentElement.scrollWidth") <= width + 1, (path, width, "document overflow")
    footer = page.locator("footer a.liblib-link")
    expect(footer).to_be_visible()
    expect(footer).to_have_attribute("href", "https://svyable.github.io/LibLib/")
    expect(footer).to_have_text("Explore LibLib ↗")
    assert footer.bounding_box()["height"] >= 43
    links = page.locator("header nav a, .nav nav a")
    assert links.count() >= 3
    for link in links.all():
        expect(link).to_be_visible()
        if width < 500:
            assert link.bounding_box()["height"] >= 43, link.inner_text()
    if path == "":
        expect(page.locator('header a[href="./atlas.html"]')).to_be_visible()
        expect(page.locator("#entries .entry").first).to_be_visible()
        page.locator("#search").fill("T101")
        expect(page.locator("#entries .entry").first).to_be_visible()
        page.locator("#entries .entry summary").first.click()
        expect(page.locator("#entries details[open]").first).to_be_visible()
        page.locator("#clear").click()
        page.locator("#additive").click()
        expect(page.locator("#i1")).to_have_text("0")
        expect(page.locator("#i2")).to_have_text("1")
        page.locator('[data-bit="4"]').click()
        expect(page.locator("#subset")).to_have_text("AB")
        page.locator("#reset").click()
        expect(page.locator("#subset")).to_have_text("ABC")
    elif path == "atlas.html":
        meters = page.locator("#meters b")
        expect(meters).to_have_text(["3", "5", "7", "13", "7", "10"], timeout=30000)
        expect(page.locator("#pick")).to_contain_text("ZERO WIDTH JOINER")
        page.locator(".r3 button").nth(1).click()
        expect(page.locator("#pick")).to_contain_text("Partial UTF-8")
        expect(page.locator("#cuts dd").nth(2)).to_contain_text("1 byte")
        page.locator("#budget").fill("9")
        expect(page.locator("#cuts dd").nth(2)).to_contain_text("12 bytes")
        page.locator("#text").fill("👩‍🔬")
        expect(meters).to_have_text(["1", "3", "5", "11", "5", "8"])
        with page.expect_download() as export:
            page.locator("#saveTrace").click()
        trace = json.loads(export.value.path().read_text())
        assert trace["text"] == "👩‍🔬"
        assert [x["id"] for x in trace["models"]["o200k_base"]["tokens"]] == [28823,102,2524,51843,105]
        assert [x["id"] for x in trace["models"]["cl100k_base"]["tokens"]] == [9468,239,102,378,235,9468,242,105]
        page.locator('[data-view="browse"]').click()
        query, record = page.locator("#lookup"), page.locator("#record")
        query.fill("U+D800")
        expect(record).to_contain_text("never a standalone Unicode scalar")
        query.fill("U+10FFFF")
        expect(record).to_contain_text("noncharacter")
        page.locator("#kind").select_option("emoji")
        expect(page.locator("#count")).to_contain_text("3,972")
        query.fill("👩‍🔬")
        expect(record).to_contain_text("U+1F469 U+200D U+1F52C")
        page.locator("#kind").select_option("o200k_base")
        expect(page.locator("#count")).to_contain_text("200,000", timeout=20000)
        query.fill("#28823")
        expect(record).to_contain_text("Byte fragment")
        expect(record).to_contain_text("F0 9F 91")
        page.locator("#kind").select_option("cl100k_base")
        expect(page.locator("#count")).to_contain_text("100,261", timeout=20000)
        query.fill("#100257")
        expect(record).to_contain_text("Special entry")
        page.locator('[data-view="map"]').click()
        expect(page.locator("#oneCounts strong")).to_have_text(["3,911", "1,353", "3"])
        page.locator("#costMatrix button").first.click()
        expect(page.locator("#mapCount")).to_contain_text("1,353")
        page.locator("#mapNext").click()
        expect(page.locator("#mapCount")).to_contain_text("13–24")
        page.locator('[data-preset="high"]').click()
        expect(page.locator("#mapCount")).to_contain_text("490")
        assert page.evaluate("document.documentElement.scrollWidth") <= width + 1
        page.locator('[data-preset="reverse"]').click()
        expect(page.locator("#mapList button")).to_have_count(3)
        page.locator("#mapList button").last.click()
        expect(page.locator("#text")).to_have_value("⟩")
        expect(meters).to_have_text(["1", "1", "1", "3", "3", "1"])
        page.locator('[data-view="studio"]').click()
        page.locator("#applySlot").click()
        expect(page.locator("#idea")).to_contain_text("U+E052")
        expect(page.locator("#impact .measure")).to_have_count(2)
        page.locator("#sketch").click(position={"x":40,"y":40})
        with page.expect_download() as export:
            page.locator("#svg").click()
        assert "<polyline" in export.value.path().read_text()
        with page.expect_download() as export:
            page.locator("#spec").click()
        proposal = json.loads(export.value.path().read_text())
        assert proposal["surface"] == chr(0xE052) and proposal["sketch"]["strokes"]
        with page.expect_download() as export:
            page.locator("#jsonl").click()
        training = export.value.path().read_text()
        assert proposal["evaluation"]["text"] not in training
        labels = [json.loads(line)["messages"][1]["content"] for line in training.splitlines()]
        assert labels == ["Yes", "Yes", "No", "No"]
        page.locator("#hold").fill(proposal["positive"][0])
        page.locator("#jsonl").click()
        expect(page.locator("#ideaError")).to_contain_text("distinct")
    elif path == "notation.html":
        source = page.locator("#source")
        expect(page.locator("#meters b")).to_have_text(["16","19","19","20","12","13"], timeout=30000)
        expect(page.locator("#detail")).to_contain_text("TokenLib v1 IDs")
        source.fill(r"x^{y_i}²")
        page.locator("#stream button").nth(5).click()
        expect(page.locator("#detail")).to_contain_text("Subscript")
        with page.expect_download() as export:
            page.locator("#export").click()
        cert = json.loads(export.value.path().read_text())
        assert cert["source"] == "x^{y_i}²" and cert["tokens"][-1] == ["supGlyph","²",7,8,7,9,0,"sup"]
        assert cert["ids"][-1] == 178
        page.locator("#plain").click()
        page.locator("#stream button").nth(1).click()
        expect(page.locator("#detail")).to_contain_text("LITERAL SCALAR")
        page.locator("#latex").click()
        source.fill(r"\alpha")
        page.locator("#idPanel summary").click()
        expect(page.locator("#idList")).to_have_value("1114132")
        page.locator("#decodeIds").click()
        expect(page.locator("#decoded")).to_have_text(r"\alpha")
        page.locator("#idList").fill("92,97,108,112,104,97")
        page.locator("#decodeIds").click()
        expect(page.locator("#idMessage")).to_contain_text("different IDs")
        page.locator("#idList").fill("55296")
        page.locator("#decodeIds").click()
        expect(page.locator("#useDecoded")).to_be_disabled()
        page.locator("#scriptLevel").select_option("sub")
        expect(page.locator("#scriptResult")).to_have_text("ₙ₊₁")
        page.locator("#reverse").click()
        expect(page.locator("#scriptResult")).to_have_text("n+1")
        page.locator("#scriptInput").fill("₀²")
        expect(page.locator("#scriptWarning")).to_contain_text("U+00B2")
        page.locator("#bits summary").click()
        expect(page.locator("#bitResult")).to_contain_text("4,835,703,278,458,516,698,824,704")
        page.locator("#search").fill(r"\sum")
        expect(page.locator("#context")).to_contain_text("Summation")
        page.locator("#collection").select_option("Equation")
        page.locator("#search").fill("")
        expect(page.locator("#refCount")).to_contain_text("of 29")
        assert page.evaluate("document.documentElement.scrollWidth") <= width + 1
        page.locator("#bpeDemo").click()
        expect(page.locator("#bpeStatus")).to_contain_text("match tiktoken", timeout=30000)
        expect(page.locator("#bpeDetail")).to_contain_text("Index 0")
        page.locator("#bpeModel").select_option("cl100k_base")
        expect(page.locator("#bpeIds")).to_contain_text("IDs")
        expect(page.locator("#mathStatus")).to_contain_text("Same labels")
        expect(page.locator("#mathCards")).to_contain_text("Rank 105")
        expect(page.locator("#designResult")).to_contain_text("16 → 8")
        for name, schema in [("Bpe","BPE"), ("Math","Math"), ("Invent","Invent")]:
            with page.expect_download() as export:
                page.locator("#save" + name).click()
            packet = json.loads(export.value.path().read_text())
            assert packet["schema"] == "TokenLib." + schema + ".1"
            if name == "Bpe":
                assert packet["models"]["o200k_base"][0]["moves"][0] == [0,3545]
            if name == "Invent":
                assert packet["dictionary"] == ["aaa","aba"] and packet["count"] == 8
        page.locator("#mathExamples").get_by_text("Scope", exact=True).click()
        expect(page.locator("#mathStatus")).to_contain_text("Different labels")
        page.locator("#slots").select_option("1")
        expect(page.locator("#designResult")).to_contain_text("16 → 11")
        page.locator("#corpus").fill("a"*65)
        expect(page.locator("#saveInvent")).to_be_disabled()
        expect(page.locator("#langCosts")).to_be_visible()
        page.locator("#langMode").select_option("tags")
        page.locator("#langCoverage").select_option("missing")
        expect(page.locator("#langStatus")).to_contain_text("647")
        page.locator("#languages").get_by_text("Find dzs",exact=True).click()
        page.locator("#langDetail").get_by_text("Load exact text ↑",exact=True).click()
        expect(source).to_have_value("dzs")
        expect(page.locator("#saveBpe")).to_be_disabled()
        page.locator("#langDetail").get_by_text("Trace bytes ↑",exact=True).click()
        expect(page.locator("#bpeStatus")).to_contain_text("match tiktoken")
        source.fill("H₂O")
        page.locator("#atlas").click()
        expect(page.locator("#text")).to_have_value("H₂O")
        page.locator("#text").fill("SO₄²⁻")
        page.locator("#toNotation").click()
        expect(page.locator("#source")).to_have_value("SO₄²⁻")
    elif path == "workshop.html":
        def choose(name):
            page.locator("#families").get_by_role("button", name=name, exact=True).click()

        def download(selector):
            with page.expect_download() as result:
                page.locator(selector).click()
            return result.value.path().read_bytes()

        source, ascii_box = page.locator("#source"), page.locator("#ascii")
        expect(page.locator("#stats")).to_have_text("6 graphemes · 9 scalars · 23 bytes")
        expect(page.locator("#pieces button")).to_have_count(6)
        page.locator("#pieces button").last.click()
        expect(page.locator("#facts .fact")).to_have_count(4)
        expect(page.locator("#facts")).to_contain_text("U+200D")
        expect(page.locator("#ids details")).to_have_count(2, timeout=30000)
        for model in ["o200k_base", "cl100k_base"]:
            expect(page.locator("#ids")).to_contain_text(model)
        page.locator("#ids summary").first.click()
        expect(page.locator("#ids details[open] p").last).to_contain_text("ASCII · ")
        original = "\ufeffA\r\nπ\u0000👩🏽‍🔬".encode()
        page.locator("#loadFile").set_input_files({"name":"sample.txt", "mimeType":"text/plain", "buffer":original})
        expect(ascii_box).to_have_value(r"\u{FEFF}A\u{D}\u{A}\u{3C0}\u{0}\u{1F469}\u{1F3FD}\u{200D}\u{1F52C}")
        assert download("#saveText") == original
        cert = json.loads(download("#saveCert"))
        assert cert["mode"] == "text" and cert["ascii"] == ascii_box.input_value()
        assert cert["atoms"] == [[0, ord(c)] for c in original.decode()]
        ascii_box.fill(r"\u{D800}")
        page.locator("#decode").click()
        expect(page.locator("#readError")).to_contain_text("scalar")
        expect(page.locator("#saveCert")).to_be_disabled()
        ascii_box.fill(r"e\u{301}")
        page.locator("#decode").click()
        expect(source).to_have_value("e\u0301")
        expect(page.locator("#pieces button")).to_have_count(1)
        expect(page.locator("#saveCert")).to_be_enabled()
        page.locator("#clear").click()
        choose("ASCII")
        expect(page.locator("#count")).to_contain_text("of 128")
        page.locator("#tray button").first.click()
        expect(ascii_box).to_have_value(r"\u{0}")
        choose("U+ code")
        page.locator("#search").fill("U+DFFF")
        expect(page.locator("#count")).to_have_text("No matches")
        page.locator("#search").fill("10FFFF")
        page.locator("#tray button").first.click()
        expect(ascii_box).to_have_value(r"\u{0}\u{10FFFF}")
        choose("Sub & super")
        expect(page.locator("#count")).to_contain_text("of 368")
        choose("Emoji")
        expect(page.locator("#count")).to_contain_text("of 3,972")
        page.locator("#search").fill("👩🏽‍🔬")
        page.locator("#tray button").first.click()
        expect(page.locator("#pieces button")).to_have_count(3)
        choose("Languages")
        expect(page.locator("#locale option")).to_have_count(656)
        page.locator("#search").fill("ñ")
        page.locator("#tray button").first.click()
        expect(ascii_box).to_have_value(r"\u{0}\u{10FFFF}\u{1F469}\u{1F3FD}\u{200D}\u{1F52C}\u{F1}")
        choose("Unicode")
        expect(page.locator("#count")).to_contain_text("of 172,808")
        page.locator("#next").click()
        expect(page.locator("#count")).to_contain_text("33–64")
        page.locator("#search").fill("cherokee letter a")
        expect(page.locator("#tray button").first).to_have_attribute("title", "CHEROKEE LETTER A · U+13A0", timeout=15000)
        page.locator("#reset").click()
        page.locator("#macro").click()
        page.locator("#literal").click()
        packet = page.locator("#packet")
        expect(packet).to_have_value(r"\u{E052}\\\u{E052}")
        page.locator("#restore").click()
        expect(page.locator("#message span")).to_have_count(2)
        tagged = json.loads(download("#savePacket"))
        assert tagged["atoms"] == [[1, 82], [0, 0xe052]] and tagged["mode"] == "tagged"
        packet.fill(r"\\x")
        page.locator("#restore").click()
        expect(page.locator("#wireError")).to_contain_text("escape")
        expect(page.locator("#savePacket")).to_be_disabled()
    elif path == "query.html":
        expect(page.locator("#choice")).to_have_text("B")
        expect(page.locator("#radius")).to_have_text("±5")
        with page.expect_download() as export:
            page.locator("#savePlan").click()
        assert export.value.suggested_filename == "TokenLib-QueryLab.json"
        assert '"radius": "5"' in export.value.path().read_text()
        page.locator("#frontier button").last.click()
        expect(page.locator("#radius")).to_have_text("±0")
        expect(page.locator("#budget")).to_have_value("3")
        page.locator("#budget").fill("-1")
        expect(page.locator("#message")).to_contain_text("budget")
        expect(page.locator("#results")).to_be_hidden()
        page.locator('[data-case="priced"]').click()
        expect(page.locator("#choice")).to_have_text("B + C")
        page.locator("#add").click()
        expect(page.get_by_label("Key row 7", exact=True)).to_be_focused()
        page.get_by_label("Key row 7", exact=True).fill("A")
        expect(page.locator("#message")).to_contain_text("only once")
        page.get_by_label("Remove row 7", exact=True).click()
        expect(page.locator("#radius")).to_have_text("±8")
        page.locator('[data-case="large"]').click()
        expect(page.locator("#radius")).to_have_text("±606298174300842802539010")
        page.locator(".trade summary").click()
        expect(page.locator("#ledger")).to_contain_text("100891344545564193334812497256")
        expect(page.locator("#adaptive")).to_have_text("20")
        expect(page.locator("#fixed")).to_have_text("1,048,575")
        page.locator("#depth").press("Home")
        expect(page.locator("#adaptive")).to_have_text("1")
        page.locator("#hiddenCut").fill("2")
        expect(page.locator("#cutResult")).to_be_hidden()
        page.locator("#depth").press("End")
        page.locator("#lastCut").click()
        expect(page.locator("#fixed")).to_have_text("1,152,921,504,606,846,975")
        page.locator("#cutResult summary").click()
        expect(page.locator("#cutSteps li")).to_have_count(60)
    else:
        expect(page.locator("#V10")).to_be_visible()
        expect(page.locator("nav[aria-label='Task levels'] a").first).to_be_visible()
    assert not errors, errors
    assert page.evaluate("document.documentElement.scrollWidth") <= width + 1, (path, width, "overflow after controls")

def main():
    root = Path(sys.argv[1] if len(sys.argv) > 1 else "docs").resolve()
    with ThreadingHTTPServer(("127.0.0.1", 0), partial(SimpleHTTPRequestHandler, directory=str(root))) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        with sync_playwright() as playwright:
            chrome = shutil.which("google-chrome") or shutil.which("google-chrome-stable")
            browser = playwright.chromium.launch(executable_path=chrome) if chrome else playwright.chromium.launch()
            for width in (320, 390, 1280):
                context = browser.new_context(viewport={"width":width,"height":850}, is_mobile=width<500, has_touch=width<500)
                for path in PAGES:
                    page = context.new_page()
                    check_page(page, f"http://127.0.0.1:{server.server_port}/", path, width)
                    page.close()
                    print(f"PASS: {path or 'home'} at {width}px")
                context.close()
            browser.close()
        server.shutdown()

if __name__ == "__main__":
    main()
