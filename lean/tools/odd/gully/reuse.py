"""Profile the two exact range caches on the first two sets of cut lists.
Use the ordinary reader to audit both extrema on every query.
"""
from words import build
import subprocess
from pathlib import Path
import tempfile
import hashlib

def main():
    print('first,last,words,points,singleton_words,position_requests,distinct_windows,position_nodes,position_internals,monotone_words,monotone_points,distinct_queries,step_nodes,join_nodes,trace_nodes',flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe=build(Path(tmp),measure=True)
        for a,b,sha in [(196,198,'67e0a7377ce6fbb123ff6b2cf4be1d129926feed5b4cc3e5218ee93ec45d7f9b'),
                        (199,201,'658f8c333d6c86c8d70a45dbd3e45fb350788eb7311892b082a5d6dc023a9664')]:
            cmd=[exe,str(a),str(b)]
            out=subprocess.run(cmd+['emit'],check=True,capture_output=True)
            if hashlib.sha256(out.stdout).hexdigest()!=sha:
                raise ValueError('cut data differ')
            res=subprocess.run(cmd+['read'],input=out.stdout,check=True,capture_output=True)
            if res.stderr!=out.stderr or not res.stdout:
                raise ValueError('producer and consumer disagree')
            print(res.stdout.decode().strip(),flush=True)

if __name__=='__main__':main()
