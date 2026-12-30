# SPDX-License-Identifier: 0BSD
"""Smoke-test the exact static artifact, including narrow touch viewports.

Run against a locally prepared Pages folder: python scripts/mobile_site_test.py DIRECTORY
Requires Playwright and its installed Chromium (or Chrome on PATH).
"""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread
import shutil
import sys
from playwright.sync_api import sync_playwright, expect

PAGES = ['', 'contribute.html', 'query.html']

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
