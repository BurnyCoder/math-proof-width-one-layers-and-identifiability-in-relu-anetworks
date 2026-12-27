"""Generate the vector plot for the first page with ReportLab."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

def draw():
    c = canvas.Canvas("ramp.pdf", pagesize=(492,151), invariant=1)
    c.setTitle("A change of the third hidden activation leaves the output fixed")
    ink, muted, faint = "#172F46","#495F70","#C2D0D9"
    theme = ["#214B77", "#007667", "#B85927"]

    def line(points, color, width=0.6):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        p = c.beginPath()
        p.moveTo(*points[0])
        for x,y in points[1:]:
            p.lineTo(x,y)
        c.drawPath(p, stroke=1, fill=0)

    def label(x,y,t,col=ink,size=9,weight=False,align='left'):
        c.setFillColor(HexColor(col))
        c.setFont("Helvetica-Bold" if weight else "Helvetica", size)
        {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[align](x,y,t)

    c.setLineJoin(1)
    c.setLineCap(1)
    for i,origin in enumerate([20,274]):
        label(origin-15,137,("Third hidden activation", "Network output")[i],size=10,weight=True)
        x=lambda u: origin+30*(u+1.6)
        y=lambda v: 22+14.2*v
        for b in [3,6]:
            c.setDash(2,2)
            line([(x(-1.6), y(b)),(x(4.5), y(b))],faint)
            c.setDash()
        for b in [0,3]:
            c.setDash(2,2)
            line([(x(b), y(0)),(x(b), y(6.6))],faint)
            c.setDash()
            label(x(b),8,str(b),muted,8,align='center')
        line([(x(-1.6),y(6.6)),(x(-1.6),y(0)),(x(4.5),y(0))],muted,0.65)
        for b in [0,3,6]:
            label(x(-1.6)-5,y(b)-2.5,str(b),muted,8,align='right')
        label(x(4.5),8,'x',muted,8,align='center')
        if i==0:
            for t,txt,col in zip([0,0.5,1],['0','0.5','1'],theme):
                line([(x(u),y(max(3-max(u,0),0)+3*t)) for u in [-1.6,0,3,4.5]],col,1.9)
                label(x(4.5)+5,y(3*t)-2.7,"t = "+txt,col,size=8.5,weight=True)
        else:
            line([(x(u),y(max(3-max(u,0),0))) for u in [-1.6,0,3,4.5]],ink,2.1)
            label(x(1.7),y(4.65),"All shifts",ink,size=9,weight=True)
            line([(x(2.2),y(4.3)),(x(2.2),y(3.75)),(x(1.47),y(1.53))],muted)
    c.showPage()
    c.save()

if __name__ == '__main__':
    draw()
