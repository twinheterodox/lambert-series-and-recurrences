"""Draw the isolated free digit inside its five-place input block in the proof of normality."""
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


def draw(path):
    c = Canvas(str(path), pagesize=(444, 94), pageCompression=1, invariant=1)
    c.setAuthor("twinheterodox")
    c.setTitle("Only division by 11 can read the digit at 241")
    ink, muted, teal, soft, ochre = map(
        HexColor, ("#142C40", "#4A6474", "#006768", "#DDE8EF", "#974211")
    )

    def x(n):
        return 222 + 6.5 * (n - 242)

    def label(z, y, text, size=10.6, color=ink, font="Times-Roman"):
        c.setFont(font, size)
        c.setFillColor(color)
        c.drawCentredString(z, y, text)

    label(78, 80, "Products of 12 or more", 11.0, muted)
    label(222, 80, "Product 11", 11.0, teal, "Times-Bold")
    label(369, 80, "Products of 10 or less", 11.0, muted)
    label(78, 66, "Start at or before 225", color=muted)
    label(222, 66, "Start at 240, vary digit 241", color=teal)
    label(369, 66, "Start at or after 264", color=muted)
    c.setStrokeColor(muted)
    c.setLineWidth(.6)
    c.line(9, 30, 435, 30)
    for j in range(210, 275):
        c.setStrokeColor(muted)
        c.line(x(j), 30, x(j), 25 if j in (220, 229, 240, 244, 264) else 28)
    for j in (220, 229, 240, 244, 264):
        label(x(j), 13, str(j), 10.2, teal if j in (240, 244) else ink)
    for start, end in ((210, 229), (264, 274)):
        c.setFillColor(soft)
        c.rect(x(start)-3, 36, x(end)-x(start)+6, 14, fill=1, stroke=0)
    label(78, 40, "No later than digit 229", 10, ink)
    for j in range(240, 245):
        c.setFillColor(ochre if j == 241 else teal)
        c.rect(x(j)-2.7, 36, 5.4, 14, fill=1, stroke=0)
    label(x(241), 1, "241", 10.2, ochre, "Times-Bold")
    for j in (225, 241, 264):
        c.setFillColor(ochre)
        p = c.beginPath()
        p.moveTo(x(j)-2.8, 59)
        p.lineTo(x(j), 52.5)
        p.lineTo(x(j)+2.8, 59)
        p.close()
        c.drawPath(p, fill=1, stroke=0)
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw(Path(__file__).resolve().parents[1] / "paper" / "diagram.pdf")
