"""Check the rendered colours of all pages of the two papers and the earlier novelty report. Requires PyMuPDF."""
from pathlib import Path
import fitz
import re
# DeviceGray converted through an ICC profile can differ by a rounding unit
# between channels. Check direct RGB rendering and inspect the paint commands.
fitz.TOOLS.set_icc(False)
d = Path(__file__).resolve().parent
for file in (d.parent / "Arithmetic-reconstruction.pdf", d.parent / "Finite-witnesses.pdf", d.parent / "audit/history/Novelty-audit.pdf"):
    with fitz.open(file) as doc:
        for i, page in enumerate(doc, 1):
            if re.search(rb"(?<![\w.])(?:[\d.]+ ){3,4}(?:rg|RG|k|K)\b", page.read_contents()):
                raise ValueError(("RGB or CMYK paint", file.name, i))
            buf = page.get_pixmap(dpi=72, colorspace=fitz.csRGB, alpha=False).samples
            if not (buf[0::3] == buf[1::3] == buf[2::3]):
                raise ValueError((file.name, i))
        print(f'{file.name}, {len(doc)} pages. No RGB or CMYK page paint. RGB channels agree at 72 dpi with ICC off.')
