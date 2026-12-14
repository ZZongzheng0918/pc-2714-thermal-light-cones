"""Vector illustration for the proof. Run from the source directory."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
c=Canvas(str(Path(__file__).with_name("cuts.pdf")),pagesize=(470,117),invariant=1)
navy="#192F49"; teal="#006F68"; gold="#A44720"
def fg(x): c.setFillColor(HexColor(x))
def line(x,y,X,Y,col,w=1):
    c.setStrokeColor(HexColor(col));c.setLineWidth(w);c.line(x,y,X,Y)
def label(x,y,s,col=navy,sz=9,bold=False):
    fg(col);c.setFont("Helvetica-Bold" if bold else "Helvetica",sz);c.drawCentredString(x,y,s)
for x,w,t,col in [(6,114,"A    arbitrary input","#DFEBF4"),(120,230,"B    buffer of length m","#DBF1EB"),(350,114,"C    Gibbs vector","#DFEBF4")]:
    fg(col);c.rect(x,36,w,36,stroke=0,fill=1);label(x+w/2,49,t,navy,9,True)
for x,t in [(120,"a"),(350,"b")]:
    line(x,25,x,86,teal,1.2);label(x,13,t,teal,10,True)
for x in range(12,469,9):
    fg(navy);c.circle(x,64,1.6,stroke=0,fill=1)
for x in (120,350):
    c.setStrokeColor(HexColor(teal));c.setLineWidth(1.45);c.bezier(x-16,64,x-13,90,x+13,90,x+16,64)
c.setStrokeColor(HexColor(gold));c.setLineWidth(1.5)
c.bezier(75,64,119,115,351,115,390,64)
label(235,108,"long bonds: replace the right factors by their thermal means",gold,9,True)
line(154,25,316,25,teal);line(154,22,154,28,teal);line(316,22,316,28,teal)
label(235,11,"short crossing terms stay separated",teal,9)
c.showPage();c.save()
