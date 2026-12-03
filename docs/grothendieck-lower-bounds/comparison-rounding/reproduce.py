"""Extract the proof packet and replay the integer computation from the entry."""
import argparse, os, subprocess, sys, tempfile, zipfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads",type=int,default=4)
    parser.add_argument("--compiler",default="g++")
    parser.add_argument("--arithmetic-only",action="store_true")
    parser.add_argument("--from-scratch",action="store_true")
    parser.add_argument("--orbit",action="store_true",help="also verify the intermediate witness")
    args=parser.parse_args()
    base=HERE.parent/"certificate-k3-1202/proof.zip"
    with tempfile.TemporaryDirectory() as tmp, zipfile.ZipFile(HERE/"verification.zip") as z:
        root=Path(tmp);z.extractall(root)
        for name in (["improved","orbit"] if args.orbit else ["improved"]):
            matrix=root/(name+".txt")
            cmd=[sys.executable,"-B",root/name/"verify.py","--base",base,"--threads",str(args.threads),
                 "--compiler",args.compiler,"--write-matrix",matrix]
            if args.arithmetic_only:cmd.append("--arithmetic-only")
            if args.from_scratch:cmd.append("--from-scratch")
            subprocess.run(cmd,check=True)
            subprocess.run([sys.executable,"-B",root/"check_ceiling.py",matrix,
                            root/name/"vector-upper.json",root/name/"Signing.txt"],check=True)
            if name=="improved":
                lean=HERE.parents[2]/"lean/Lemmata/GrothendieckLowerBounds/Data3Rounding.lean"
                if lean.is_file():
                    import re
                    src=lean.read_text()
                    for key,path in [("correctionRows","parent-change.txt"),("aliceRows","Alice.txt"),
                                     ("bobRows","Bob.txt"),("signingRows","Signing.txt")]:
                        block=re.search(r"^def "+key+r" : Array String := #\[\n(.*?)\n\]$",src,re.S|re.M)
                        if not block: raise ValueError("missing Lean array "+key)
                        vals=[s.strip().rstrip(",").strip('"').split(",") for s in block[1].splitlines()]
                        archived=[s.split() for s in (root/name/path).read_text().splitlines()]
                        if vals!=archived: raise ValueError("Lean input differs: "+key)
                    print("All four new Lean input tables match the archive.")
if __name__=="__main__":main()
