# SPDX-License-Identifier: 0BSD
"""Independent comparison with Python tiktoken==0.12.0 after npm run build.

The first run of get_encoding can download the published OpenAI ranks.
Use TIKTOKEN_CACHE_DIR to reuse a verified cache.
"""
from hashlib import sha256
import json
from pathlib import Path

import tiktoken


def main():
    here = Path(__file__).resolve().parents[1] / 'docs' / 'data'
    if tiktoken.__version__ != '0.12.0':
        raise ValueError('Use tiktoken==0.12.0')
    emoji = json.loads((here / 'unicode.json').read_text(encoding='utf-8'))['emoji']
    report = json.loads((here / 'costs.json').read_text(encoding='utf-8'))
    raw = (here / 'costs.bin').read_bytes()
    encoders = [tiktoken.get_encoding(k) for k in ('o200k_base', 'cl100k_base')]

    def costs(text):
        return [len(enc.encode_ordinary(text)) for enc in encoders]

    output = bytearray(0x110000)
    for cp in range(len(output)):
        if 0xD800 <= cp <= 0xDFFF:
            continue
        a, b = costs(chr(cp))
        output[cp] = 16 * a + b
    digest = sha256(output).hexdigest()
    if output != raw or digest != report['sha256']:
        raise ValueError('Scalar comparison failed')
    if [costs(text) for text, _, _ in emoji] != report['emoji']:
        raise ValueError('Emoji comparison failed')
    print(f'{len(output) - 2048:,} scalars and {len(emoji):,} emoji reproduced')
    print(digest)


if __name__ == '__main__':
    main()
