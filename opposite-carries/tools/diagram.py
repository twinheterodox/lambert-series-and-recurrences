"""The first six columns for the binary message 001101 followed by zeros."""
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


def draw(path):
    c = Canvas(str(path), pagesize=(448, 176), invariant=1, pageCompression=1)
    c.setAuthor('twinheterodox')
    c.setTitle('The same six columns carried to the left and to the right')
    ink, grey, left, right = map(HexColor, ('#162F40','#445D70','#045E95','#00685A'))

    def text(x,y,s,size=11,tone=ink,bold=False,center=True):
        c.setFont('Times-Bold' if bold else 'Times-Roman', size)
        c.setFillColor(tone)
        (c.drawCentredString if center else c.drawString)(x,y,str(s))

    def x(j):
        return 155+51*j

    def row(y,s,data,tone=ink,bold=False):
        text(4,y,s,11,tone,bold,False)
        for j,k in enumerate(data):
            text(x(j),y,k,12,tone,bold)

    def carries(y,title,data,d,tone):
        text(4,y,title,11,tone,False,False)
        for j,k in enumerate(data):
            u=x(j)-25.5
            text(u,y+3,k,10.6,tone)
            c.setStrokeColor(tone)
            c.setLineWidth(.85)
            c.line(u-11*d,y,u+11*d,y)
            c.line(u+11*d,y,u+7*d,y+2.5)
            c.line(u+11*d,y,u+7*d,y-2.5)

    for y,col in ((4,'#E7F5F1'),(102,'#E9F3F9')):
        c.setFillColor(HexColor(col))
        c.roundRect(0,y,447,21,3,stroke=0,fill=1)
    c.setLineWidth(.45)
    c.setStrokeColor(HexColor('#BFCED5'))
    c.line(4,156,441,156)
    row(161,'Column',range(3,9),grey)
    row(139,'Copies taken',[2,1,2,4,1,2])
    row(108,'Ordinary bits',[0]*6,left,True)
    carries(86,'Carry left',[2,2,3,4,2,3,3],-1,left)
    row(63,'Column counts',[2,1,2,6,1,3],ink,True)
    carries(36,'Carry right',[0,1,1,1,3,2,2],1,right)
    row(10,'Message bits',[0,0,1,1,0,1],right,True)
    c.showPage()
    c.save()


if __name__=='__main__':
    draw(Path(__file__).resolve().parents[1]/'paper'/'diagram.pdf')
