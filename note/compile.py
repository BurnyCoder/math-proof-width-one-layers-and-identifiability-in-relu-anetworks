"""Rebuild the note with Python, ReportLab and the typst Python binding."""
from pathlib import Path
import os
import typst
import plot
os.chdir(Path(__file__).resolve().parent)
plot.draw()
pdf, warnings = typst.compile_with_warnings('paper.typ')
for warning in warnings:
    print(warning)
Path('WidthOne.pdf').write_bytes(pdf)
