"""Negative controls for the independent R12 checker. No chart on disk is edited."""
import lzma
from pathlib import Path
import subprocess as sp
import tempfile
from reproduce import old, DATA as OUT, REACH


def reject(cmd,data,message):
    p=sp.run(cmd,input=data,capture_output=True)
    if p.returncode!=1 or p.stderr.decode().strip()!=message:
        raise ValueError((cmd[1],message,p.returncode,p.stderr[:180]))
    print("t",cmd[1],"rejected",message,flush=True)


def main():
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        for t in [8,9]:
            v=tmp/f'v{t}'
            old.export(t,v)
            with lzma.open(OUT/f'reserve{t}.r12.xz') as stream:
                header=stream.readline()
                tag,param,J,m=header.split()
                if tag!=b'R12' or int(param)!=t or int(J)!=REACH[t]:
                    raise ValueError('header')
                count=int(m)
                data=bytearray(header+stream.read())
            if len(data)!=len(header)+181*count:
                raise ValueError('length')
            cmd=[old.compile_tool(tmp,'verify'),str(t),v,J.decode()]
            start=len(header)+111
            # Removing the entire reserve leaves the ordinary transfers intact.
            for i in range(70):
                data[start+i::181]=bytes(count)
            reject(cmd,data,"reserve transfer")
            # Positive reserve on w=t in every tile forces a local failure.
            for i in [2*t-2,2*t-1]:
                data[start+i::181]=b'\xff'*count
            reject(cmd,data,"local transfer")


if __name__=='__main__':
    main()
