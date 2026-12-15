"""Regenerate the printed table from the witnesses and check the generator names."""
from pathlib import Path
import json
syms={0:('I',1,0),1:('T',1,1),2:('R',7,0),3:('S',5,0),4:('U',1,2),
      12:('L',5,2),21:('Z',1,4),26:('Y',3,4)}
if __name__=='__main__':
    from octics import init, affine
    init(15)
    from octics import G
    for g,(name,u,b) in syms.items():
        assert G[g]==affine(u,b)
    witnesses=json.loads(Path(__file__).with_name('witnesses.json').read_text())
    last=0
    for d,ijk,n,rows in witnesses:
        if d!=last:
            print(r'\midrule')
            last=d
        names=[syms[g][0]+'_{'+str(v)+'}^{'+str(e)+'}' for g,v,e in rows]
        print(' & '.join(str(i) for i in [d,*ijk,n])+' & $'+r',\; '.join(names)+r'$\\')
    print(r"\bottomrule")
