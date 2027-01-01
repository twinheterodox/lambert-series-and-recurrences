"""The small factors in the two progressions of Section 4."""

from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


def draw(path):
    c = Canvas(str(path), pagesize=(444, 102), pageCompression=1, invariant=1)
    c.setAuthor("twinheterodox")
    c.setTitle("The fixed divisor at each of five positions")
    ink, quiet, blue, signal = map(
        HexColor, ("#112D42", "#375364", "#165B70", "#97400F")
    )

    def label(x, y, text, font="Times-Roman", size=11, color=ink):
        c.setFont(font, size)
        c.setFillColor(color)
        c.drawCentredString(x, y, text)

    def line(x, y, u, v, color, width):
        c.setStrokeColor(color)
        c.setLineWidth(width)
        c.line(x, y, u, v)

    x0, step = 118, 63
    top, bottom = 58, 22
    c.setFillColor(HexColor("#FCF0E6"))
    c.roundRect(333, 7, 102, 68, 4, stroke=0, fill=1)
    label(48, 85, "Depth", "Times-Italic", 11.2, quiet)
    label(48, top - 4, "With 29", "Times-Roman", 11.6)
    label(48, bottom - 4, "Without 29", "Times-Roman", 11.6)
    for y in (top, bottom):
        line(87, y, 321, y, HexColor("#99B6C1"), 0.65)
    for j, value in enumerate(("8", "3", "2", "5")):
        x = x0 + j * step
        label(x, 85, str(j + 1), "Times-Italic", 11.2, quiet)
        line(x, bottom, x, top, blue, 0.7)
        for y in (top, bottom):
            c.setFillColor(HexColor("#E5F2F4"))
            c.setStrokeColor(blue)
            c.setLineWidth(0.6)
            c.circle(x, y, 11.6, fill=1, stroke=1)
            label(x, y - 4, value, "Times-Bold", 12.2, blue)
    label(384, 85, "5", "Times-BoldItalic", 11.6, signal)
    label(384, top - 4, "12 × 29", "Times-Bold", 12.2, signal)
    label(384, bottom - 4, "12", "Times-Bold", 12.2, signal)
    line(346, 40, 422, 40, HexColor("#DBAB85"), 0.55)
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw(Path(__file__).resolve().parents[1] / "paper" / "diagram.pdf")
