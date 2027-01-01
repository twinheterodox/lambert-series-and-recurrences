"""Divisor contributions after position eight. Regenerate with build_paper.py."""
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


def draw(path):
    c = Canvas(str(path), pagesize=(444, 144), pageCompression=1, invariant=1)
    c.setAuthor("twinheterodox")
    c.setTitle("Why no earlier copy contributes at place 13")
    ink, quiet, teal, rust = map(HexColor, ("#132E41", "#446273", "#006468", "#9D4216"))

    def label(x, y, text, font="Times-Roman", size=10.8, color=ink):
        c.setFont(font, size)
        c.setFillColor(color)
        c.drawCentredString(x, y, text)

    def col(n):
        return 84 + 46 * (n - 9)

    def row(d):
        return 98 - (d - 2) * 14

    c.setFillColor(HexColor("#FBECDF"))
    c.roundRect(col(13) - 16, 5, 32, 119, 4, fill=1, stroke=0)
    label(27, 112, "Row", "Times-Italic", 11, quiet)
    label(153, 134, "Places through 12", "Times-Italic", 11.2, quiet)
    label(337, 134, "Places after the cut", "Times-Italic", 11.2, teal)
    for n in range(9, 17):
        label(col(n), 112, str(n), "Times-Bold" if n == 13 else "Times-Roman",
              11.4, rust if n == 13 else ink)
    for d in range(2, 9):
        y = row(d)
        label(27, y-3.6, str(d))
        c.setStrokeColor(HexColor("#D3DFE3"))
        c.setLineWidth(.55)
        c.line(52, y, 423, y)
        for n in range(9, 17):
            if n % d == 0:
                c.setFillColor(teal if n > 12 else quiet)
                c.circle(col(n), y, 3.35, fill=1, stroke=0)
    c.setStrokeColor(rust)
    c.setLineWidth(1.0)
    c.setDash(3, 2.6)
    c.line((col(12)+col(13))/2, 5, (col(12)+col(13))/2, 125)
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw(Path(__file__).resolve().parents[1] / "paper" / "diagram.pdf")
