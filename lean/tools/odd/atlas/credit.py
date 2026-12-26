"""Reproduce the last ten C11 inputs needed for t=7. Run from lean/."""
import argparse
import hashlib
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'credit'))
from reproduce import emit_one, read_rows
from generate import emit

OUTPUT = HERE.parents[2]/'.lake'/'atlas'


def module(tmp, r):
    # Reuse the C11 theorem generator in an isolated temporary directory.
    original = Path.cwd()
    try:
        os.chdir(tmp)
        Path('Odd').mkdir(exist_ok=True)
        emit(r, 7, 26, 12, 7)
        text = Path(f'Odd/CreditR{r}T7.lean').read_text()
    finally:
        os.chdir(original)
    text = text.replace('tools/odd/credit/', '.lake/atlas/')
    text = text.replace('.lake/atlas/generate.py.', 'tools/odd/credit/generate.py with the v19 input directory.')
    if r >= 31:
        text = text.replace('import Odd.Credit\n','import Odd.AtlasWide\n')
        text = text.replace(' : Checked ', ' : Wide.Checked ')
    return text


def prepare(check):
    if not __debug__:
        raise SystemExit('Run without -O.')
    OUTPUT.mkdir(parents=True, exist_ok=True)
    records = read_rows()
    with tempfile.TemporaryDirectory(dir=OUTPUT) as folder:
        tmp = Path(folder)
        for r in range(24, 34):
            assert module(tmp, r) == (HERE.parents[2]/'Odd'/f'AtlasC{r}.lean').read_text()
            name = f'{r}-7.c11'
            path = OUTPUT/name
            if check or not path.exists():
                emit_one(tmp, records, r, 7, tmp/name)
                if check:
                    assert path.read_bytes() == (tmp/name).read_bytes()
                else:
                    (tmp/name).rename(path)
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            print(name, digest)
            assert digest == DIGESTS[r], 'unexpected C11 input'


DIGESTS = {
    24: 'a27e6880ff4e7bea22d572b980371b6058afa39eb17ff8923a9ce16089f2f552',
    25: 'd9481e86f4d9347c95e7fdc809695ea244a19f7a3537a93f56e8d460a1eaca51',
    26: '694b372224515cfea28b918b16211b40430213cf28808294ff4d369c1dda0ca0',
    27: '9d2a25bbb7eedae02c830739d3c2510d2e2a789a49e2c1a886b47c8cea4e39d9',
    28: '10cc743717c29732bae5fbefdabd87b28b98e425b2b301c20a3bc46f25f4c8b3',
    29: 'b0f9d72a90df3b9b60a6792b1bf605d201e91b3374a668af4e7e6c57586dc525',
    30: '8e60f5d38deed138eaefce731100dcb616fa50d28fd6882006adc8999db66f05',
    31: 'e646a03434c3a029bf778099b60d99dd062d27c5c5214a193d7b65bdb0b00008',
    32: 'b11b14b8f92b464dfbfb9da4e2e552cd774f4bfa986a6b01e22c407a2252b16c',
    33: '0aa9989562296d29415be2048f50ff271d1140746b7a304db317e9416e97efb4',
}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='also regenerate every witness')
    prepare(parser.parse_args().check)
