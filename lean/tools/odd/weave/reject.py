"""Two deliberate corruptions of each V14 witness. All edits stay in memory."""
from pathlib import Path
import subprocess as sp
import tempfile
from reproduce import HERE, compile_interval, old, surface


def reject(cmd,data,message):
    p=sp.run(cmd,input=data,capture_output=True)
    if p.returncode!=1 or p.stderr.decode().strip()!=message:
        raise ValueError((cmd[1],message,p.returncode,p.stderr[:180]))
    print("t",cmd[1],"rejected",message,flush=True)


def main():
    with tempfile.TemporaryDirectory() as directory:
        tmp=Path(directory)
        for t in [8,9]:
            v=tmp/f'v{t}'
            chart=HERE.parent/f'joint{t}.txt'
            if t==9:
                chart=surface(tmp,HERE/'moves9.txt',v,HERE.parents[2]/'Odd'/'WeaveVertex9.lean')
            else:
                old.export(t,v)
            prices=HERE/f'vary{t}.txt'
            with chart.open() as f:
                raw=sp.run([compile_interval(tmp,'rebuild'),prices],stdin=f,stdout=sp.PIPE,check=True)
            data=bytearray(raw.stdout)
            header=data[:data.index(10)+1]
            tag,param,J,m=header.split()
            if tag!=b'V14' or int(param)!=t or int(J)!={8:40,9:260}[t]:
                raise ValueError('header')
            count=int(m)
            if len(data)!=len(header)+181*count:
                raise ValueError('length')
            cmd=[compile_interval(tmp,'verify'),str(t),v,J.decode(),prices]
            start=len(header)+111
            # Zeroing Y relaxes the local inequality and tightens a crossing.
            for i in range(70):
                data[start+i::181]=bytes(count)
            reject(cmd,data,"reserve transfer")
            for i in [2*t-2,2*t-1]:
                data[start+i::181]=b'\xff'*count
            reject(cmd,data,"local transfer")


if __name__=='__main__':
    main()
