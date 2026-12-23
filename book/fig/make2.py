"""Figures of §16–§31.  Run fig/make.py first or alone; this file uses its functions."""
import math,cmath,re,os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"make.py")).read().split("plate(\"f02.tex\"")[0]
exec(src)

# ---------- the plate of 1832, Fig. 9–16 ----------
def smooth(ps): return "\\draw plot[smooth,tension=.85] coordinates {%s};\n"%" ".join("(%.3f,%.3f)"%p for p in ps)
def plate2(f,k,pts,lines,hid="",curves=(),hcurves=(),tags=(),extra=""):
    x0=min(p[0] for p in pts.values()); y1=max(p[1] for p in pts.values()); T=lambda x,y:((x-x0)*k,(y1-y)*k)
    b="% redrawn after the plate of 1832\n"
    for n,q in pts.items(): b+="\\coordinate (%s) at (%.3f,%.3f);\n"%((n,)+T(q[0],q[1]))
    b+="".join("\\draw %s;\n"%"--".join("(%s)"%n for n in l.split()) for l in lines.split(",") if l.strip())
    b+="".join("\\draw[hid] %s;\n"%"--".join("(%s)"%n for n in l.split()) for l in hid.split(",") if l.strip())
    b+="".join(smooth([T(*(pts[p][:2] if isinstance(p,str) else p)) for p in c]) for c in curves)
    b+="".join(smooth([T(*(pts[p][:2] if isinstance(p,str) else p)) for p in c]).replace("\\draw","\\draw[hid]") for c in hcurves)
    b+=extra+"".join("\\p{%s}{%s}{%s}\n"%(n,q[2],q[3]) for n,q in pts.items() if q[3])
    b+="".join("\\node[lab,quiet] at (%.3f,%.3f) {$%s$};\n"%(T(x,y)+(t,)) for x,y,t in tags)
    write(f,b)
plate2("f09.tex",.0085,dict(m=(103,35,"above","m"),n=(275,70,"above","n"),p=(404,60,"above","p"),h=(98,123,"left","h"),l=(278,133,"right","l"),g=(90,282,"left","g"),k=(284,292,"right","k"),
  c=(80,448,"above left","c"),d=(292,455,"above right","d"),f=(462,434,"above right","f"),a=(72,626,"below","a"),b=(300,632,"below","b"),e=(486,598,"below right","e")),
  "m a,n b,p e",curves=[("h",(190,134),"l"),("g",(190,292),"k"),((18,437),"c",(190,458),"d",(380,450),"f",(570,404)),((10,617),"a",(190,637),"b",(400,620),"e",(570,572))])
R=285
plate2("f10.tex",.0078,dict(m=(352,102,"above","m"),a=(352,308,"above left","a"),e=(350,430,"below","e"),g=(66,322,"left","g"),f=(635,297,"right","f"),b=(540,300,"above left","b"),c=(552,110,"above right","c"),
  d=(566,360,"below right","d"),n=(475,130,"above","n"),p=(452,68,"left","p"),z=(523,533,"left","")),"",
  "m a e,g a b f,a c,c b z,n b d,p c",curves=[("g",(140,380),(240,420),"e",(460,410),"d",(610,325),"f"),("c",(515,230),(440,350),"e"),("c",(574,200),(577,290),"d")],
  extra="\\draw ($(a)+(0,0)$) circle (%.3f);\n"%(R*.0078),tags=[(432,270,"u")])
plate2("f11.tex",.0085,dict(o=(93,38,"above left","o"),e=(95,150,"left","e"),a=(103,455,"below left","a"),c=(390,160,"above right","c"),d=(262,208,"below left","d"),b=(450,395,"right","b")),
  "o a,o c,e c","o d b,e d c",curves=[("c",(350,300),(250,395),"a"),("c",(430,260),"b"),("a",(200,470),(340,455),"b")])
plate2("f12.tex",.0072,dict(c=(388,124,"above","c"),e=(388,148,"left","e"),d=(678,95,"above","d"),a=(402,475,"below","a"),b=(692,453,"below right","b"),k=(248,235,"above","k"),h=(492,222,"above","h"),
  g=(266,592,"below","g"),f=(508,568,"below","f"),m=(915,155,"right","m"),n=(890,437,"right","n"),y=(70,153,"left",""),y2=(90,502,"left","")),
  "y c d,y y2,k g,h f,d b,d m,b n,k h d","c e a,e d,a d,y2 a b,g f b",
  curves=[("y",(130,85),(260,45),(450,25),(610,50),"d"),("y",(120,210),"k",(380,238),"h",(610,175),"d"),("y2",(150,565),"g",(390,592),"f",(630,520),"b")],
  hcurves=[("y2",(160,435),(290,395),(440,382),(590,400),"b")],tags=[(424,425,"u"),(652,172,"v"),(715,142,"z")])
plate2("f13.tex",.0085,dict(a=(60,50,"left","a"),b=(437,78,"above right","b"),f=(72,162,"left","f"),e=(418,175,"right","e"),c=(85,293,"left","c"),g=(395,288,"right","g"),d=(377,378,"right","d"),m=(97,412,"below","m"),n=(355,468,"below","n")),
  "a m,b n,a e,f b,c b,c d",curves=[("a",(150,30),(250,24),(350,42),"b"),("c",(180,270),(270,267),(340,276),"g")],tags=[(118,250,"u"),(408,120,"v")])
plate2("f14.tex",.0094,dict(n=(308,142,"above","n"),m=(447,148,"above","m"),p=(580,108,"above","p"),b=(188,533,"below left","b"),a=(457,527,"below right","a"),l=(592,522,"below","l"),c=(766,515,"below","c"),h=(910,508,"below","h"),g=(1013,503,"below","g"),
  q=(1270,495,"right","q"),s=(690,28,"left","s"),e=(735,52,"above right","e"),k=(893,150,"above right","k"),d=(993,208,"above right","d"),f=(1065,255,"above right","f"),t=(1245,360,"right","t"),z1=(45,543,"left",""),z2=(458,590,"left","")),
  "z1 b a l c h g q,b n,m a z2,c p,b e,c d,s e k d f t",curves=[("b",(300,575),(458,590),(620,570),"c",(915,430),(1010,330),"f"),("e",(650,190),(600,350),"l"),("k",(820,280),(780,400),"c"),("d",(942,320),(915,430),"h"),("f",(1030,350),(1015,430),"g")],
  tags=[(247,490,"u"),(728,480,"u")])
plate2("f15.tex",.0082,dict(m1=(78,45,"above","m'"),m=(281,45,"above","m"),n1=(380,55,"above","n'"),n=(465,70,"above","n"),b=(560,178,"right","b"),c1=(65,472,"left","c'"),c=(290,488,"below left","c"),a=(556,503,"above right","a"),
  d=(553,597,"right","d"),d1=(550,712,"right","d'"),z1=(560,70,"left",""),z2=(675,512,"left","")),
  "c1 m1,c m,c1 n1,c n,c1 b,c b,z1 b a d d1,c1 c a z2",curves=[("c",(380,555),(460,585),"d"),("c1",(200,600),(350,680),(460,706),"d1")],
  tags=[(300,365,"z"),(385,375,"w"),(352,462,"u"),(92,385,"z'"),(135,340,"w'"),(170,447,"u'"),(535,235,"v"),(510,268,"v'"),(605,340,"p"),(440,522,"y"),(395,608,"r"),(330,695,"r'")])
plate2("f16.tex",.0088,dict(al=(75,422,"left","α"),ga=(345,424,"below","γ"),be=(335,283,"above left","β"),de=(65,282,"left","δ"),m=(515,298,"right","m"),n=(500,426,"right","n"),a1=(300,137,"above left","α'"),b1=(517,38,"above","β'"),g1=(540,140,"right","γ'"),z=(58,150,"left","")),
  "de be m,al ga n,al be ga,al a1 b1 g1 ga,be b1,z de al","a1 g1",tags=[(325,358,"a"),(215,440,"b"),(222,335,"c"),(130,270,"d"),(362,318,"u")])

# ---------- S true to scale: the disc ----------
S=2.3; u=1j
def rayto(z,w,name=""): return ray(z,w)
def horopt(b,u,direction):                                   # the second point of the L of b on the ray from b in this direction
    f=lambda r:mob(b,cmath.rect(r,direction)); lo,hi=.02,.99999
    for _ in range(80):
        mid=(lo+hi)/2; lo,hi=(mid,hi) if bus(f(mid),u)<bus(b,u) else (lo,mid)
    return f(lo)
# §16
a=P(.12,-90); C,R=horo(a,u); on=lambda g:C+cmath.rect(R,math.radians(g)); b,c=on(200),on(-20)
s=rim(S)+circ(C,R,S,"key")+"".join(path(end(z,u),"") for z in (a,b,c))+path(geo(b,c),"line width=.8pt")+path(geo(b,a),"aux")+path(geo(a,c),"aux")
s+=mark(a,b,u*.99999,S,.3)+mark(a,u*.99999,c,S,.36)+pt(a,"below","a")+pt(b,"left","b")+pt(c,"right","c")+pt(u,"above","m,\\,n,\\,p",False)
write("s16-disc.tex",s)
# §19
b=P(.10,-90); C,R=horo(b,u); q=horopt(b,u,math.radians(38))
s=rim(S)+circ(C,R,S,"key")+path(end(b,u),"line width=.9pt")+path(ray(b,mob(b,.5)),"")+path(ray(b,mob(b,-.5)),"")+path(ray(b,q),"aux")
s+="".join(path(ray(b,horopt(b,u,math.radians(g))),"aux,quiet") for g in (12,65,115,142,168))
s+=pt(b,"below","b")+pt(q,"right","q")+pt(u,"above","n",False)+lb(ray(b,mob(b,.5))[-1],S,"right","t")+"\\draw[aux] (%.3f,%.3f) |- (%.3f,%.3f);\n"%(.16,b.imag*S,0,b.imag*S+.16)+lb(on(150) if 0 else C+cmath.rect(R,math.radians(150)),S,"left","L","sepia")
write("s19-disc.tex",s)
# §22
a=P(.45,-90); s=rim(S); x=.8; cc=along(a,u,x)
C,R=horo(a,u); s+=circ(C,R,S,"key"); C2,R2=horo(cc,u); s+=circ(C2,R2,S,"key,proof")
for g in (-150,-118,-62,-30):
    z=C+cmath.rect(R,math.radians(g)); s+=path(end(z,u),"aux,quiet")+path(geo(z,along(z,u,x)),"line width=1pt")
b=C+cmath.rect(R,math.radians(-62)); s+=path(end(a,u),"")+path(geo(a,cc),"line width=1pt")
s+=pt(a,"below","a")+pt(cc,"above left","c")+pt(b,"below right","b")+pt(along(b,u,x),"above right","d")+pt(u,"above","m,\\,n",False)
write("s22-disc.tex",s)
# §27: the curve at a constant height over a line
a=-.42+0j; b=.42+0j; hgt=1.0
def over(p,t): return mob(p,1j*math.tanh(t/2))               # p on the real axis
s=rim(S)+path([-.9999,.9999],"aux,quiet")+path([-.9999+0j]+[over(complex(math.tanh(k/8)),hgt) for k in range(-40,41)]+[.9999+0j],"aux,hid")
s+=path([a,b],"line width=1pt")+path([over(complex(math.tanh(math.atanh(a.real)+(math.atanh(b.real)-math.atanh(a.real))*k/30)),hgt) for k in range(31)],"key")
c,d=over(a,hgt),over(b,hgt)
s+=path(geo(a,c),"")+path(geo(b,d),"")+path(geo(a,d),"aux")+mark(a,c,d,S,.42)+mark(d,a,b,S,.42)
for p in (a,b): s+="\\draw[aux] (%.3f,.14) -| (%.3f,0);\n"%(p.real*S,p.real*S+.14*(1 if p.real<0 else -1))
ma=(tang(a,c)+tang(a,d))/2; md=(tang(d,a)+tang(d,b))/2
s+=pt(a,"below","a")+pt(b,"below","b")+pt(c,"above left","c")+pt(d,"above right","d")+lb(a+cmath.rect(.27,ma),S,"","u").replace("[lab,]","[lab]")+lb(d+cmath.rect(.29,md),S,"","v").replace("[lab,]","[lab]")
write("s27-disc.tex",s)
# §31: a right triangle in S, sides in units of i
A,B=1.0,1.4; g=0j; be=complex(0,math.tanh(A/2)); al=complex(-math.tanh(B/2),0); C_=math.acosh(math.cosh(A)*math.cosh(B))
aa=math.degrees(math.atan(math.tanh(A)/math.sinh(B))); bb=math.degrees(math.atan(math.tanh(B)/math.sinh(A))); K=1.22
sh=lambda z:z+.28-.2j
s="\\begin{scope}[scale=%.2f]"%K+rim(S)
P0=lambda z:mob(.28-.2j,z)
al,be,g=P0(al),P0(be),P0(g)
s+=path(geo(al,g),"line width=.9pt")+path(geo(g,be),"line width=.9pt")+path(geo(al,be),"key")
for p,q in ((al,g),(g,be),(al,be)): 
    s+=path(ray(p,q),"aux,hid,quiet")+path(ray(q,p),"aux,hid,quiet")
s+=mark(al,g,be,S,.42)+mark(be,al,g,S,.25)+"\\end{scope}\n"
SS=S*K
r1=tang(g,al); r2=tang(g,be); t=.17
s+="\\draw[aux] (%.3f,%.3f)--(%.3f,%.3f)--(%.3f,%.3f);\n"%(g.real*SS+t*math.cos(r1),g.imag*SS+t*math.sin(r1),g.real*SS+t*(math.cos(r1)+math.cos(r2)),g.imag*SS+t*(math.sin(r1)+math.sin(r2)),g.real*SS+t*math.cos(r2),g.imag*SS+t*math.sin(r2))
s+=pt(al*K,"left","\\alpha")+pt(be*K,"above","\\beta")+pt(g*K,"below right","\\gamma")
mid=lambda p,q:geo(p,q)[20]
s+="\\node[font=\\footnotesize,right] at (%.3f,%.3f) {$a=%.1f$};\\node[font=\\footnotesize,below] at (%.3f,%.3f) {$b=%.1f$};\\node[font=\\footnotesize,above left,sepia] at (%.3f,%.3f) {$c=%.3f$};\n"%(mid(g,be).real*SS,mid(g,be).imag*SS,A,mid(g,al).real*SS,mid(g,al).imag*SS,B,mid(al,be).real*SS,mid(al,be).imag*SS,C_)
write("s31-disc.tex",s); print("§31: c=%.4f α=%.2f β=%.2f; Σ: c=%.4f α=%.2f"%(C_,aa,bb,math.hypot(A,B),math.degrees(math.atan(A/B))))

# ---------- the half-plane: verticals are parallels, the floor is infinitely far ----------
def hg(p,q,n=30):                                            # the straight line pq
    if abs(p.real-q.real)<1e-9: return [p,q]
    x=(abs(q)**2-abs(p)**2)/(2*(q.real-p.real)); t0,t1=cmath.phase(p-x),cmath.phase(q-x); r=abs(p-x); return [x+cmath.rect(r,t0+(t1-t0)*k/n) for k in range(n+1)]
def floor(x0,x1): return "\\draw[quiet,line width=.4pt] (%.2f,0)--(%.2f,0);\n"%(x0,x1)
def harc(p,d0,d1,r,sty="aux"): return "\\draw[%s] (%.3f,%.3f) arc[start angle=%.1f,end angle=%.1f,radius=%.2f];\n"%(sty,p.real+r*math.cos(math.radians(d0)),p.imag+r*math.sin(math.radians(d0)),d0,d1,r)
def hdir(p,q): w=hg(p,q,400); return math.degrees(cmath.phase(w[1]-w[0]))
# §23
s=floor(-.5,4.9); h1,h2=1.0,1.9; xs=(0,2.2,4.4)
for x_,t in zip(xs,"mnp"): s+="\\draw (%.2f,0.02)--(%.2f,3.3);\\node[lab,above] at (%.2f,3.3){$%s$};\n"%(x_,x_,x_,t)
s+="\\draw[key] (0,%.2f)--(4.4,%.2f);\\draw[key,proof] (0,%.2f)--(4.4,%.2f);\n"%(h1,h1,h2,h2)
for x_,t,w in zip(xs,"abe","cdf"): s+=pt(x_+1j*h1,"below left" if x_==0 else "below right",t).replace("%","") if 0 else "\\node[dot] at (%.2f,%.2f){};\\node[lab,below right] at (%.2f,%.2f){$%s$};\\node[dot] at (%.2f,%.2f){};\\node[lab,above right] at (%.2f,%.2f){$%s$};\n"%(x_,h1,x_,h1,t,x_,h2,x_,h2,w)
write("s23-half.tex",s)
# §24: equal steps on the axis, and the true lengths of the arcs
X=1.6; s=floor(-.4,2.5); h=.62; L0=2.0; names=[("a","b"),("c","d"),("g","k"),("h","l")]
s+="\\draw (0,.02)--(0,3.5) (2,.02)--(2,3.5);\\node[lab,above] at (0,3.5){$m$};\\node[lab,above] at (2,3.5){$n$};\n"
for k,(p,q) in enumerate(names):
    y=h*X**k; s+="\\draw[key] (0,%.3f)--(2,%.3f);\\node[lab,left] at (0,%.3f){$%s$};\\node[lab,right] at (2,%.3f){$%s$};\n"%(y,y,y,p,y,q)
    s+="\\draw[sepia,line width=1.6pt] (3.9,%.3f)--(%.3f,%.3f);\\node[lab,left] at (3.85,%.3f){$%s$};\n"%(y,3.9+2.6/X**k,y,y,p+q)
write("s24-half.tex",s)
# §28
s=floor(-.6,3.4); a,b=0+1j,2.5+1j; X=2.2; c,g=0+X*1j,2.5+X*1j
s+="\\draw[line width=.9pt] (0,.02)--(0,3.6);\\draw[line width=.9pt] (2.5,.02)--(2.5,3.6);\\node[lab,above] at (0,3.6){$m$};\\node[lab,above] at (2.5,3.6){$n$};\n"
s+="\\draw[key] (0,1)--(2.5,1);\\draw[key,proof] (0,%.2f)--(2.5,%.2f);\n"%(X,X)+path(hg(c,b),"").replace("(%.4f"%0,"(%.4f"%0) if 0 else ""
s+=floor(-.6,3.4)+"\\draw[line width=.9pt] (0,.02)--(0,3.6);\\draw[line width=.9pt] (2.5,.02)--(2.5,3.6);\\node[lab,above] at (0,3.6){$m$};\\node[lab,above] at (2.5,3.6){$n$};\\draw[key] (0,1)--(2.5,1);\\draw[key,proof] (0,%.2f)--(2.5,%.2f);\n"%(X,X)
SS=S; S=1; s+=path(hg(c,b),"line width=.8pt")
du=hdir(c,b); dv=hdir(b,c); s+=harc(c,-90,du,.42)+harc(b,90,dv if dv>0 else dv+360,.42)
s+=pt(a,"left","a")+pt(b,"right","b")+pt(c,"left","c")+pt(g,"right","g")
s+=lb(c+cmath.rect(.62,math.radians((du-90)/2)),1,"","u").replace("[lab,]","[lab]")+lb(b+cmath.rect(.62,math.radians((90+(dv%360))/2)),1,"","v").replace("[lab,]","[lab]")
su=math.sin(math.radians(du+90)); sv=math.sin(math.radians((dv%360)-90)); print("§28: sin u : sin v = %.4f, X = %.4f"%(su/sv,X)); 
write("s28-half.tex",s)

# ---------- the half-space ----------
def pr(x,y,z): return complex(x+.45*y,z+.33*y)
def poly(ps,sty): return "\\path[%s] %s--cycle;\n"%(sty,"--".join("(%.3f,%.3f)"%(p.real,p.imag) for p in ps))
def slab(x0,x1,y0,y1,z,sty): return poly([pr(x0,y0,z),pr(x1,y0,z),pr(x1,y1,z),pr(x0,y1,z)],sty)
def hull(ps):
    ps=sorted(set((round(p.real,4),round(p.imag,4)) for p in ps)); 
    def half(q):
        h=[]
        for p in q:
            while len(h)>1 and (h[-1][0]-h[-2][0])*(p[1]-h[-2][1])-(h[-1][1]-h[-2][1])*(p[0]-h[-2][0])<=0: h.pop()
            h.append(p)
        return h[:-1]
    return [complex(*p) for p in half(ps)+half(ps[::-1])]
def dome(x,y,R,sty): return poly(hull([pr(x+R*math.cos(f)*math.cos(t),y+R*math.cos(f)*math.sin(t),R*math.sin(f)) for f in [k*math.pi/60 for k in range(31)] for t in [k*math.pi/45 for k in range(90)]]),sty)
def ring(x,y,r,z,sty): return "\\draw[%s] plot[smooth cycle] coordinates {%s};\n"%(sty," ".join("(%.3f,%.3f)"%(pr(x+r*math.cos(t),y+r*math.sin(t),z).real,pr(x+r*math.cos(t),y+r*math.sin(t),z).imag) for t in [k*math.pi/18 for k in range(36)]))
def seg(p,q,sty=""): a,b=pr(*p),pr(*q); return "\\draw[%s] (%.3f,%.3f)--(%.3f,%.3f);\n"%(sty,a.real,a.imag,b.real,b.imag)
def P3(p,pos,name,dot=True): return pt(pr(*p),pos,name,dot)
FL="draw=quiet,line width=.4pt,fill=paper"; FF="draw=sepia,line width=.9pt,fill=sepia!12,fill opacity=.75,draw opacity=1"; DO="draw=quiet,line width=.4pt,fill=proof!18,fill opacity=.55,draw opacity=1"
S=1
# §17
z=1.15; R=1.6; r=math.sqrt(R*R-z*z); s=slab(-1.9,3.0,-1.7,1.9,0,FL)+dome(0,0,R,DO)+slab(-1.9,3.0,-1.7,1.9,z,FF)+ring(0,0,r,z,"proof,line width=1pt")
s+=seg((0,0,0),(0,0,z),"hid")+seg((0,0,z),(0,0,3.6))+seg((2.1,.4,0),(2.1,.4,z),"hid")+seg((2.1,.4,z),(2.1,.4,3.6))
s+=P3((0,0,z),"below right","a")+P3((2.1,.4,z),"below right","b")+P3((0,0,3.6),"above","m",False)+P3((2.1,.4,3.6),"above","n",False)+P3((-1.9,-1.7,z),"left","F",False).replace("[lab,left]","[lab,left,sepia]")
write("s17-half.tex",s)
# §18
R=1.75; r=math.sqrt(R*R-z*z); A_,B_,C_3=[(r*math.cos(t),r*math.sin(t),z) for t in (math.radians(200),math.radians(-50),math.radians(50))]
s=slab(-2.0,2.4,-1.8,1.9,0,FL)+dome(0,0,R,DO)+slab(-2.0,2.4,-1.8,1.9,z,FF)+ring(0,0,r,z,"proof,line width=1pt")
s+=seg((0,0,0),(0,0,z),"hid")+seg((0,0,z),(0,0,3.6),"key")
for p,t,nm,pos in ((A_,"m","a","below left"),(B_,"n","b","below right"),(C_3,"p","c","right")): s+=seg((p[0],p[1],0),p,"hid")+seg(p,(p[0],p[1],3.6))+P3(p,pos,nm)+P3((p[0],p[1],3.6),"above",t,False)+seg((0,0,z),p,"aux")
s+=P3((0,0,z),"below","f")+P3((0,0,R),"above right","h")+P3((0,0,3.6),"above","s",False)+P3((-2.0,-1.8,z),"left","F",False).replace("[lab,left]","[lab,left,sepia]")
write("s18-half.tex",s)
# §20
h=3.1; s=slab(-1.2,3.3,-1.6,1.8,0,FL)+slab(-1.2,3.3,-1.6,1.8,z,FF); a=(-.5,-.2,z); d1=(2.6,-1.1,z); d2=(2.0,1.5,z)
for d,sty in ((d2,"proof"),(d1,"sepia")): s+=poly([pr(*a),pr(*d),pr(d[0],d[1],h),pr(a[0],a[1],h)],"fill=%s!25,fill opacity=.6"%sty)+seg(a,d,"line width=1pt")
s+=seg(a,(a[0],a[1],h+.4),"line width=.9pt")
def onF(a,d,r): n=math.hypot(d[0]-a[0],d[1]-a[1]); return (a[0]+(d[0]-a[0])*r/n,a[1]+(d[1]-a[1])*r/n,a[2])
t1=math.atan2(d1[1]-a[1],d1[0]-a[0]); t2=math.atan2(d2[1]-a[1],d2[0]-a[0])
s+="\\draw[line width=.6pt] plot coordinates {%s};\n"%" ".join("(%.3f,%.3f)"%(q.real,q.imag) for q in [pr(a[0]+.7*math.cos(t1+(t2-t1)*k/12),a[1]+.7*math.sin(t1+(t2-t1)*k/12),z) for k in range(13)])
s+=P3(a,"below left","a")+P3((a[0],a[1],h+.4),"above","m",False)+P3(d1,"below right","b")+P3(d2,"above right","c")+P3((-1.1,-1.5,z),"left","F",False).replace("[lab,left]","[lab,left,sepia]")
write("s20-half.tex",s)
# §21
h=3.1; s=slab(-1.2,3.6,-1.7,1.9,0,FL)+slab(-1.2,3.6,-1.7,1.9,z,FF); a=(-.5,-1.1,z); b=(2.6,-1.1,z); x=(.75,1.05,z)
def past(p,q,t): return (p[0]+(q[0]-p[0])*t,p[1]+(q[1]-p[1])*t,p[2])
s+=poly([pr(*a),pr(*x),pr(x[0],x[1],h),pr(a[0],a[1],h)],"fill=proof!25,fill opacity=.6")+poly([pr(*b),pr(*x),pr(x[0],x[1],h),pr(b[0],b[1],h)],"fill=sepia!25,fill opacity=.6")
s+=seg(a,b)+seg(a,past(a,x,1.28),"line width=1pt")+seg(b,past(b,x,1.28),"line width=1pt")+seg(a,(a[0],a[1],h+.3))+seg(b,(b[0],b[1],h+.3))+seg(x,(x[0],x[1],h),"aux")
s+=P3(a,"below left","a")+P3(b,"below right","b")+P3(x,"below","")+P3(past(a,x,1.28),"above right","p",False)+P3(past(b,x,1.28),"above left","d",False)+P3((a[0],a[1],h+.3),"above","m",False)+P3((b[0],b[1],h+.3),"above","n",False)
write("s21-half.tex",s)
# §25: the plane abc is the dome with its top at a; the triangle ced lies on F
R=2.6; bx,cy=1.7,1.25; H=lambda x,y:math.sqrt(R*R-x*x-y*y); zc=H(bx,cy); a=(0,0,R); b=(bx,0,H(bx,0)); c=(bx,cy,zc); d=(bx,0,zc); e=(0,0,zc)
def ln(p,q,sty): return path([pr(p[0]+(q[0]-p[0])*k/30,p[1]+(q[1]-p[1])*k/30,H(p[0]+(q[0]-p[0])*k/30,p[1]+(q[1]-p[1])*k/30)) for k in range(31)],sty)
s=slab(-1.0,3.0,-1.0,2.0,zc,FF)+seg(e,d,"line width=.9pt")+seg(d,c,"line width=.9pt")+seg(e,c,"line width=.9pt")
s+=seg(e,a,"aux,hid")+seg(d,b,"aux,hid")+seg(a,(0,0,3.8))+seg(b,(bx,0,3.8))+seg(c,(bx,cy,3.8))+ln(a,b,"key")+ln(b,c,"key")+ln(a,c,"key")
s+=P3(a,"above left","a")+P3(b,"above left","b")+P3(c,"right","c")+P3(d,"below","d")+P3(e,"below left","e")+P3((0,0,3.8),"above","m",False)+P3((bx,0,3.8),"above","n",False)+P3((bx,cy,3.8),"above","p",False)+P3((-1.0,-1.0,zc),"left","F",False).replace("[lab,left]","[lab,left,sepia]")
write("s25-half.tex",s)

# ---------- graphs ----------
def axes(w,h,xl,yl): return "\\draw[quiet,line width=.4pt] (0,%.2f)--(0,0)--(%.2f,0);\\node[lab,right] at (%.2f,0){$%s$};\\node[lab,above] at (0,%.2f){$%s$};\n"%(h,w,w,xl,h,yl)
s=axes(4.9,3.2,"y","u"); sx,sy=1.5,2.7/90
for k in (1,2,3): s+="\\draw[quiet] (%.2f,0)--(%.2f,-.08);\\node[font=\\footnotesize,below] at (%.2f,-.05){$%si$};\n"%(k*sx,k*sx,k*sx,"" if k==1 else k)
for g in (30,60,90): s+="\\draw[quiet] (0,%.2f)--(-.08,%.2f);\\node[font=\\footnotesize,left] at (-.05,%.2f){$%d^\\circ$};\n"%(g*sy,g*sy,g*sy,g)
Pi=lambda y:math.degrees(2*math.atan(math.exp(-y)))
s+="\\draw[aux,hid] (0,%.2f)--(4.7,%.2f);\\node[font=\\footnotesize,above] at (4.3,%.2f){Σ};\n"%(90*sy,90*sy,90*sy)+path([complex(k*.05*sx,Pi(k*.05)*sy) for k in range(63)],"key")
for k in (1,2): s+="\\node[dot] at (%.3f,%.3f){};\\node[font=\\footnotesize,above right] at (%.3f,%.3f){$%.1f^\\circ$};\n"%(k*sx,Pi(k)*sy,k*sx,Pi(k)*sy,Pi(k))
write("s29-graph.tex",s)
s=axes(4.3,3.6,"y","\\bigcirc y"); sx,sy=1.7,.058
for k in (1,2): s+="\\draw[quiet] (%.2f,0)--(%.2f,-.08);\\node[font=\\footnotesize,below] at (%.2f,-.05){$%si$};\n"%(k*sx,k*sx,k*sx,"" if k==1 else k)
s+=path([complex(k*.05*sx,2*math.pi*math.sinh(k*.05)*sy) for k in range(61) if 2*math.pi*math.sinh(k*.05)*sy<3.4],"key")+path([0,complex(2.3*sx,2*math.pi*2.3*sy)],"aux,hid")
s+="\\node[font=\\footnotesize,right] at (%.2f,%.2f){Σ};\\node[font=\\footnotesize,sepia,left] at (%.2f,3.0){S};\n"%(2.3*sx,2*math.pi*2.3*sy,4.35)
for k in (1,2): s+="\\node[dot] at (%.3f,%.3f){};\n"%(k*sx,2*math.pi*math.sinh(k)*sy)
print("§30: circumference at i, 2i in units of i: %.3f %.3f; Euclid %.3f %.3f"%(2*math.pi*math.sinh(1),2*math.pi*math.sinh(2),2*math.pi,4*math.pi))
write("s30-graph.tex",s)
