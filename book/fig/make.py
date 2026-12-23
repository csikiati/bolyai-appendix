"""Figures that are computed, not sketched: the plane S in the conformal disc, true to scale.  Writes TikZ files."""
import cmath, math
def mob(a,z): return (z+a)/(1+a.conjugate()*z)            # moves 0 to a
def geo(p,q,n=40):                                         # the segment pq
    w=mob(-p,q); return [mob(p,w*k/n) if False else mob(p, cmath.rect(math.tanh(math.atanh(abs(w))*k/n),cmath.phase(w))) for k in range(n+1)]
def ray(p,q,far=0.9999,n=60):                              # from p through q to the rim
    w=mob(-p,q); return [mob(p, cmath.rect(math.tanh(math.atanh(far)*k/n),cmath.phase(w))) for k in range(n+1)]
def end(p,u,far=0.9999,n=60):                              # from p to the end u of the rim
    return ray(p, mob(p, mob(-p,u*0.999999)*0.5))if False else ray(p, mob(p, cmath.rect(0.5,cmath.phase(mob(-p,u)))),far,n)
def path(ps,s,o="draw"): return "\\%s[%s] plot coordinates {%s};\n"%(o,s," ".join("(%.4f,%.4f)"%(z.real*S,z.imag*S) for z in ps))
def pt(z,pos,name,dot=True): return ("\\node[dot] at (%.4f,%.4f) {};"%(z.real*S,z.imag*S) if dot else "")+"\\node[lab,%s] at (%.4f,%.4f) {$%s$};\n"%(pos,z.real*S,z.imag*S,name)
def write(f,b): open("fig/"+f,"w").write("\\begin{tikzpicture}\n"+b+"\\end{tikzpicture}%\n")


def tang(p,q): return cmath.phase(mob(-p,q))               # the direction of pq at p (the model keeps angles)
def mark(p,q1,q2,S,rad=.32,sty="aux"):                     # the angle q1 p q2
    a,b=tang(p,q1),tang(p,q2); d=(b-a+math.pi)%(2*math.pi)-math.pi
    return "\\draw[%s] plot coordinates {%s};\n"%(sty," ".join("(%.3f,%.3f)"%((p.real*S+rad*math.cos(a+d*k/12)),(p.imag*S+rad*math.sin(a+d*k/12))) for k in range(13)))
def rim(S): return "\\fill[paper] (0,0) circle (%.3f);\\draw[quiet,line width=0.4pt] (0,0) circle (%.3f);\n"%(S,S)
def P(r,deg): return cmath.rect(r,math.radians(deg))
def bus(z,u): return math.log(abs(u-z)**2/(1-abs(z)**2))   # equal on corresponding points
def along(p,u,t):                                          # the point at the distance t from p towards the end u (t<0: behind)
    w=mob(-p,u*.99999999); w/=abs(w); return mob(p,w*math.tanh(t/2))
def corr(b,a,u):                                           # the point f of the line au that corresponds to b
    return along(a,u,bus(a,u)-bus(b,u))
def back(p,u): return [along(p,u,-9.9*k/60) for k in range(61)]
def horo(z,u):                                             # centre and radius of the L-line through z with its axes to u
    h=math.exp(bus(z,u)); r=h/(1+h); return u*(1-r),r
def circ(c,r,S,sty): return "\\draw[%s] (%.4f,%.4f) circle (%.4f);\n"%(sty,c.real*S,c.imag*S,r*S)
def lb(z,S,pos,name,sty=""): return "\\node[lab,%s%s] at (%.3f,%.3f) {$%s$};\n"%(pos,","+sty if sty else "",z.real*S,z.imag*S,name)

def plate(f,k,pts,lines,hid="",kx=None,extra=""):
    """A figure of the plate of 1832 from its measured points: name -> (x, y, place of the letter, letter)."""
    x0=min(p[0] for p in pts.values()); y1=max(p[1] for p in pts.values()); kx=kx or k
    b="% redrawn after the plate of 1832\n"
    for n,q in pts.items(): b+="\\coordinate (%s) at (%.3f,%.3f);\n"%(n,(q[0]-x0)*kx,(y1-q[1])*k)
    b+="".join("\\draw %s;\n"%"--".join("(%s)"%n for n in l.split()) for l in lines.split(","))
    b+="".join("\\draw[hid] %s;\n"%"--".join("(%s)"%n for n in l.split()) for l in hid.split(",") if l)
    b+=extra+"".join("\\p{%s}{%s}{%s}\n"%(n,q[2],q[3]) for n,q in pts.items() if q[3])
    write(f,b)
plate("f02.tex",.0056,dict(m=(510,475,"above","m"),s=(575,570,"left","s"),r=(597,485,"above","r"),o=(625,520,"right","o"),q=(720,470,"above","q"),n=(798,430,"right","n"),d=(640,655,"right","d"),
  a=(443,1090,"left","a"),c1=(780,855,"right","c"),b=(776,1120,"right","b"),c=(772,1440,"right","c"),p=(770,1580,"right","p")),"a m,a d,a c1,a b,a c,n c1 b c p,c1 d s,b d r,b q,c d o",kx=.0085)
plate("f03.tex",.0075,dict(m=(215,45,"right","m"),d=(205,128,"left","d"),p=(580,168,"right","p"),c=(178,325,"left","c"),b=(325,322,"above","b"),a=(168,395,"left","a"),n=(510,412,"right","n"),z=(150,520,"left",""),
  x=(512,325,"left",""),y=(508,250,"left","")),"m d c a z,d p,d b,c x,a b y,a n")
plate("f04.tex",.0068,dict(r=(168,590,"above","r"),n=(230,540,"above","n"),p=(360,555,"above","p"),m=(450,575,"above","m"),q=(560,600,"right","q"),p2=(632,565,"above","p"),d=(455,765,"right","d"),
  a=(458,975,"below right","a"),c=(360,1040,"below","c"),b=(180,1160,"left","b"),c2=(640,1140,"right","c"),z=(461,1152,"left","")),"b r,b n,c p,m d a z,b d q,b c a c2,d c2 p2,b c2")
plate("f05.tex",.0088,dict(n=(710,370,"above","n"),b=(695,655,"left","b"),m=(845,350,"above","m"),a=(908,632,"below","a"),p=(985,305,"above","p"),c=(1110,615,"right","c"),q=(1070,320,"right","q"),t=(1015,735,"right","t")),
  "b n,a m,c p,b a c,b q,b t")
plate("f06.tex",.0086,dict(p=(855,490,"above","p"),m=(1015,405,"above","m"),e=(1060,425,"left","e"),d=(1097,408,"above","d"),n=(1195,405,"above","n"),f=(1190,595,"above right","f"),c=(1262,685,"right","c"),
  a=(1020,790,"below left","a"),b=(1290,795,"below","b"),z=(1022,885,"left","")),"a p,m a z,a b,a c,a f,c f e,b f d,b c n")
plate("f08.tex",.0105,dict(m=(1388,460,"above","m"),s1=(1505,458,"above","s"),n=(1550,450,"above","n"),l=(1695,460,"above","l"),s=(1770,460,"above","s"),o=(1813,460,"above","o"),
  f=(1372,720,"left","f"),a=(1365,790,"left","a"),b=(1530,715,"right","b"),e=(1455,750,"below","e"),r1=(1490,757,"below","r"),g=(1527,770,"below","g"),h=(1670,815,"below","h"),r=(1765,844,"below","r"),k=(1803,856,"below","k"),
  p=(1935,500,"above","p"),q=(2070,500,"above","q"),c=(1920,800,"below","c"),d=(2052,865,"below","d")),"a f m,a e b,r1 s1,g b n,h l,r s,k o,f e r1 g h r k,p c d q")

# ---------- computed figures: S true to scale ----------
S=2.3; u=1j
# §1
a,b=P(.45,200),P(.50,-25); A=end(a,u); B=end(b,u)
s=rim(S)+path(A,"line width=0.9pt")+path(back(a,u),"aux,hid")
for t in (.7,1.4,2.2,3.2): s+=path(geo(b,along(a,u,t)),"aux,quiet")
s+=path(B,"key")
for g in (.35,.75,1.15): s+=path(ray(b,mob(b,cmath.rect(.5,tang(b,u*.99999)-g))),"aux,hid")
s+=path(geo(a,b),"aux")+pt(a,"below left","a")+pt(b,"below right","b")+pt(u,"above","m,\\,n",False)+lb(A[13],S,"left","\\RY am")+lb(B[13]+.02,S,"right","\\RY bn","sepia")
write("s01-disc.tex",s)
# §2: the parallel may start at any of its points
a,b=P(.5,205),P(.42,-20); c=along(b,u,1.0); c2=along(b,u,-1.1)
s=rim(S)+path(end(a,u),"line width=0.9pt")+path(back(a,u),"aux,hid")+path(back(b,u),"aux,hid")+path(end(b,u),"key")+path(geo(c2,b),"key")
for z in (c,c2):
    for t in (.9,1.9): s+=path(geo(z,along(a,u,t)),"aux,quiet")
s+=pt(a,"below left","a")+pt(b,"right","b")+pt(c,"right","c")+pt(c2,"right","c'")+pt(u,"above","m,\\,n",False)
write("s02-disc.tex",s)
# §4: the angle slides along am
a,b=P(.62,215),P(.33,-12); dirm=-0.62+.62j; m=P(1,100)
al=abs(tang(a,b)-tang(a,m*.99999)); 
def angle_at(t):
    c=along(a,m,t); return c,abs((tang(c,b)-tang(c,m*.9999999)+math.pi)%(2*math.pi)-math.pi)
target=math.radians(80); lo,hi=0,6
for _ in range(80):
    mid=(lo+hi)/2; lo,hi=(mid,hi) if angle_at(mid)[1]<target else (lo,mid)
c,_=angle_at(lo)
s=rim(S)+path(end(a,m),"line width=0.9pt")+path(geo(a,b),"aux")+path(ray(a,mob(a,cmath.rect(.5,tang(a,m*.99999)-target))),"")
s+=path(ray(c,b),"key")
for t in (lo*.5,lo*1.55):
    z=along(a,m,t); s+=path(ray(z,mob(z,cmath.rect(.5,tang(z,m*.9999999)-target))),"aux,hid")
s+=mark(a,m*.9999,mob(a,cmath.rect(.5,tang(a,m*.99999)-target)),S)+mark(c,m*.9999999,b,S,.28,"sepia,line width=.6pt")
s+=pt(a,"below left","a")+pt(b,"below","b")+pt(c,"left","c")+pt(m,"above","m",False)+lb(ray(a,mob(a,cmath.rect(.5,tang(a,m*.99999)-target)))[-1],S,"below","n")
write("s04-disc.tex",s)
# §5: corresponding points
a,b=P(.45,200),P(.48,-22); f=corr(b,a,u); e=along(f,u,-.85); c=along(f,u,1.0)
s=rim(S)+path(end(e,u),"line width=0.9pt")+path(back(e,u),"aux,hid")+path(end(b,u),"line width=0.9pt")+path(back(b,u),"aux,hid")
s+=path(geo(e,b),"aux,quiet")+path(geo(c,b),"aux,quiet")+path(geo(f,b),"key")
s+=mark(f,u*.99999,b,S,.34,"sepia,line width=.6pt")+mark(b,u*.99999,f,S,.34,"sepia,line width=.6pt")
s+=pt(e,"left","e")+pt(f,"left","f")+pt(c,"left","c")+pt(b,"right","b")+pt(u,"above","m,\\,n",False)
write("s05-disc.tex",s)
# §7: from above, all parallels to am are points; §9: the same view
k="\\coordinate (a) at (0,0);\\coordinate (b) at (-1.7,-.75);\\coordinate (c) at (1.2,-1.05);\n"
def pillar(x,y,name,top,h=3.1): return "\\draw (%.2f,%.2f)--(%.2f,%.2f);\\node[dot] at (%.2f,%.2f){};\\node[lab,below] at (%.2f,%.2f){$%s$};\\node[lab,above] at (%.2f,%.2f){$%s$};\n"%(x,y,x,y+h,x,y,x,y,name,x,y+h,top)
a,b,c=(1.55,1.15),(.35,.15),(3.35,.35); h=3.0
face=lambda p,q,sty:"\\fill[%s] (%.2f,%.2f)--(%.2f,%.2f)--(%.2f,%.2f)--(%.2f,%.2f)--cycle;\n"%(sty,*p,*q,q[0],q[1]+h,p[0],p[1]+h)
s="\\draw[quiet,line width=.4pt] (-.5,-.5)--(3.9,-.5)--(5.0,1.7)--(.6,1.7)--cycle;\n"+face(a,b,"proof!14,opacity=.75")+face(a,c,"proof!14,opacity=.75")+face(b,c,"sepia!14,opacity=.6")
s+="\\draw[aux] (%.2f,%.2f)--(%.2f,%.2f)--(%.2f,%.2f)--cycle;\n"%(*a,*b,*c)+pillar(*a,"a","m",h)+pillar(*b,"b","n",h)+pillar(*c,"c","p",h)
write("s07-half.tex",s)
s="\\coordinate (a) at (0,0);\\coordinate (b) at (3.1,0);\\coordinate (x) at (0,2.35);\n\\draw (a)--(b);\\draw[line width=.9pt] (a)--(0,3.1);\\draw[key] (b)--($(b)!1.28!(x)$);\\draw[aux] (.2,0)|-(0,.2);\n"
s+="\\draw[sepia,line width=.6pt] ($(b)+(-.55,0)$) arc[start angle=180,end angle=142.8,radius=.55];\n\\node[dot] at (a){};\\node[dot] at (b){};\\node[dot] at (x){};\\p{a}{below}{\\RY am}\\p{b}{below}{\\RY bn}\\p{0,3.1}{above}{map}\\p{$(b)!1.28!(x)$}{left}{nbd}\\p{1.55,0}{below}{mabn}\n"
write("s09-floor.tex",s)
# §8
b,c=P(.55,195),P(.55,-15); 
d=mob(-b,c); a=mob(b,cmath.rect(math.tanh(math.atanh(abs(d))/2),cmath.phase(d)))
s=rim(S)+path(end(b,u),"line width=0.9pt")+path(end(c,u),"line width=0.9pt")+path(end(a,u),"key")+path(geo(b,c),"aux")
z=along(a,u,1.3); s+=path(ray(b,z)[:36],"aux,quiet")+mark(b,u*.99999,c,S)+mark(c,u*.99999,b,S)
s+=pt(b,"below left","b")+pt(c,"below right","c")+pt(a,"below","a")+pt(u,"above","m,\\,n,\\,p",False)+lb(ray(b,z)[35],S,"right","q")
write("s08-disc.tex",s)
# §11: L in the plane, F in space
a=P(.18,-90); C,R=horo(a,u)
s=rim(S)+circ(C,R,S,"key")
def onL(deg): return C+cmath.rect(R,math.radians(deg))
for g in (-150,-120,-90,-60,-30,195,-15): s+=path(end(onL(g),u),"aux")
s+=pt(a,"below","a")+pt(onL(-30),"right","b")+pt(u,"above","m,\\,n",False)+lb(onL(-150),S,"left","L","sepia")
write("s11-disc.tex",s)
Rr=.60*S; cy=S-Rr
s="\\draw[quiet,line width=0.4pt] (0,0) circle (%.3f);\\draw[quiet,aux,hid] (%.3f,0) arc[start angle=0,end angle=180,x radius=%.3f,y radius=.55];\\draw[quiet,aux] (%.3f,0) arc[start angle=0,end angle=-180,x radius=%.3f,y radius=.55];\n"%(S,S,S,S,S)
s+="\\fill[sepia!14] (0,%.3f) circle (%.3f);\\draw[key] (0,%.3f) circle (%.3f);\\draw[sepia,aux] (%.3f,%.3f) arc[start angle=0,end angle=-180,x radius=%.3f,y radius=.36];\n"%(cy,Rr,cy,Rr,Rr,cy,Rr)
s+=path([z for z in end(1j*(cy-Rr)/S,u)],"aux,hid")+"\\node[dot] at (0,%.3f){};\\node[lab,below] at (0,%.3f){$a$};\\node[lab,above] at (0,%.3f){$m$};\\node[lab,sepia] at (%.3f,%.3f){$F$};\n"%(cy-Rr,cy-Rr,S,Rr*.62,cy+.2)
write("s11-ball.tex",s)
# §12: one L, and the axes of two of its points
u=P(1,35); a=P(.35,205); C,R=horo(a,u); 
pts=[C+cmath.rect(R,math.radians(g)) for g in (155,205,262)]
s=rim(S)+circ(C,R,S,"key")+"".join(path(end(z,u),"line width=0.8pt") for z in pts)+path(geo(pts[0],pts[1]),"aux,hid")+path(geo(pts[1],pts[2]),"aux,hid")+path(geo(pts[0],pts[2]),"aux,hid")
s+=pt(pts[0],"left","b")+pt(pts[1],"left","a")+pt(pts[2],"below","c")+lb(u,S,"right","m,\\,n,\\,p")+lb(C+cmath.rect(R,math.radians(95)),S,"below","L\\!=\\!l","sepia")
write("s12-disc.tex",s)
# §14: the half-plane, verticals are parallels; the sum of the angles at every width
s="\\draw[quiet,line width=.4pt] (-.6,0)--(3.6,0);\n"; W=2.6
for h,pos in ((.45,"below"),(1.25,"below"),(2.75,"below")):
    R=math.hypot(W/2,h); t0=math.atan2(h,-W/2); t1=math.atan2(h,W/2)
    s+="\\draw[key] plot coordinates {%s};\n"%" ".join("(%.3f,%.3f)"%(W/2+R*math.cos(t0+(t1-t0)*k/30),R*math.sin(t0+(t1-t0)*k/30)) for k in range(31))
    sm=2*math.degrees(math.atan2(h,W/2)); s+="\\node[dot] at (0,%.3f){};\\node[dot] at (%.3f,%.3f){};\\node[font=\\footnotesize,right] at (%.3f,%.3f) {$%.0f^\\circ$};\n"%(h,W,h,W+.15,h,sm)
s+="\\draw[line width=.9pt] (0,0.02)--(0,4);\\draw[line width=.9pt] (%.2f,0.02)--(%.2f,4);\n\\node[lab,above] at (0,4){$m$};\\node[lab,above] at (%.2f,4){$n$};\n"%(W,W,W)
write("s14-half.tex",s)
# §15: S and Sigma, one figure each
s="\\begin{scope}\\draw (0,0)--(3.4,0) (-.2,1.5)--(3.6,1.5);\\node[dot] at (1.7,1.5){};\\p{1.7,1.5}{above}{b}\\p{3.4,0}{right}{m}\\p{3.6,1.5}{right}{n}\\node[sepia] at (1.7,-.65){Σ};\\end{scope}\n"
aa=.35; q=1.55
s+="\\begin{scope}[shift={(5.6,0)}]\\draw (-.3,0)--(3.7,0);\\coordinate (b) at (1.7,1.5);\\fill[sepia!12] (b)--(3.75,1.0)--(3.75,2.0)--cycle;\\fill[sepia!12] (b)--(-.35,1.0)--(-.35,2.0)--cycle;\n\\draw[key] (b)--(3.75,1.0) (b)--(-.35,1.0);\\draw[aux,hid] (b)--(3.75,2.0) (b)--(-.35,2.0);\\node[dot] at (b){};\\p{b}{above}{b}\\p{3.7,0}{right}{m}\\p{3.75,1.0}{right}{n}\\node[sepia] at (1.7,-.65){S};\\end{scope}\n"
write("s15-two.tex",s)

# §43: seven triangles and the circle; T from tan(pi T/14)=T/(4+T)
f=lambda T:14*math.atan(T/(4+T))-math.pi*T
lo,hi=.1,1
for _ in range(90):
    mid=(lo+hi)/2; lo,hi=(mid,hi) if f(mid)>0 else (lo,mid)
T=lo; r=math.acosh(1+T/2); e=math.tanh(r/2); S=4.6
tri=[0j]+geo(e+0j,e*1j)+[0j]
s="\\fill[sepia!12] (0,0) circle (%.4f);\\draw[key] (0,0) circle (%.4f);\n"%(e*S,e*S)+path(tri,"proof,line width=0.8pt,fill=proof!18")
s+=pt(0j,"below left","u")+pt(e+0j,"right","v")+pt(e*1j,"above","w")+"\\draw[aux] (.16,0) |- (0,.16);\n\\node at (%.3f,0) {$=$};\n"%(e*S+.75)
for j in range(7):
    s+="\\begin{scope}[shift={(%.3f,%.3f)},scale=0.62]"%(e*S+1.45+(j%4)*1.18+(.59 if j>3 else 0),.35 if j<4 else -.85)+path(tri,"proof,line width=0.6pt,fill=proof!18").replace("\n","")+"\\end{scope}\n"
write("s43-seven.tex",s)
