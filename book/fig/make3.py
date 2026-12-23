"""Figures of §32–§43.  Uses the functions of make.py and make2.py."""
import os
d_=os.path.dirname(os.path.abspath(__file__))
s_=open(os.path.join(d_,"make2.py")).read(); a_,b_=s_.split("# ---------- the plate of 1832, Fig. 9–16 ----------")
exec(a_.replace("__file__","os.path.join(d_,'make2.py')")); exec(b_.split('plate2("f09.tex"')[0])
exec("def pr"+s_.split("def pr")[1].split("S=1\n# §17")[0]); exec("def hg"+s_.split("def hg")[1].split("# §23")[0]); exec("def axes"+s_.split("def axes")[1].split("s=axes")[0])
# ---------- the plate ----------
plate2("f10b.tex",.0092,dict(m=(352,102,"above","m"),a=(352,308,"above left","a"),e=(350,430,"below","e"),g=(66,322,"left","g"),f=(635,297,"right","f"),b=(540,300,"above left","b"),c=(552,110,"right","c"),
  d=(566,360,"below right","d"),n=(475,130,"above","n"),p=(452,68,"left","p"),s=(490,25,"above","s"),q=(540,20,"above","q"),r=(585,28,"above right","r"),z=(523,533,"left","")),"c s,c q,c r",
  "m a e,g a b f,a c,c b z,n b d,p c",curves=[("g",(140,380),(240,420),"e",(460,410),"d",(610,325),"f"),("c",(515,230),(440,350),"e"),("c",(574,200),(577,290),"d")],
  extra="\\draw (a) circle (%.3f);\n"%(285*.0092),tags=[(418,278,"u"),(652,185,"x")])
plate2("f12b.tex",.0072,dict(c=(388,124,"above","c"),e=(388,148,"left","e"),d=(678,95,"above","d"),a=(402,475,"below","a"),b=(692,453,"below right","b"),k=(248,235,"above","k"),h=(492,222,"above","h"),
  g=(266,592,"below","g"),f=(508,568,"below","f"),m=(915,155,"right","m"),n=(890,437,"right","n"),o=(688,320,"above right","o"),t=(742,450,"above right","t"),y=(70,153,"left",""),y2=(90,502,"left","")),
  "y c d,y y2,k g,h f,d b,d m,b t n,k h d","c e a,e d,a d,y2 a b,g f b,a o",
  curves=[("y",(130,85),(260,45),(450,25),(610,50),"d"),("y",(120,210),"k",(380,238),"h",(610,175),"d"),("y2",(150,565),"g",(390,592),"f",(630,520),"b")],
  hcurves=[("y2",(160,435),(290,395),(440,382),(590,400),"b"),((655,268),"o",(722,380),"t")],tags=[(424,425,"u"),(652,172,"v"),(715,142,"z"),(545,440,"p"),(712,240,"q"),(530,88,"r")])
plate2("f14b.tex",.0094,dict(n=(308,142,"above","n"),m=(447,148,"above","m"),p=(580,108,"above","p"),r=(250,165,"above","r"),o=(82,475,"below left","o"),b=(188,533,"below left","b"),a=(457,527,"below right","a"),l=(592,522,"below","l"),c=(766,515,"below","c"),h=(910,508,"below","h"),g=(1013,503,"below","g"),
  q=(1270,495,"right","q"),s=(690,28,"left","s"),e=(735,52,"above right","e"),k=(893,150,"above right","k"),d=(993,208,"above right","d"),f=(1065,255,"above right","f"),t=(1245,360,"right","t"),z1=(45,543,"left",""),j=(458,590,"below","j")),
  "z1 b a l c h g q,b n,m a j,c p,b e,c d,s e k d f t,o r",curves=[("b",(300,575),"j",(620,570),"c",(915,430),(1010,330),"f"),("e",(650,190),(600,350),"l"),("k",(820,280),(780,400),"c"),("d",(942,320),(915,430),"h"),("f",(1030,350),(1015,430),"g")],
  tags=[(247,490,"u"),(728,480,"u")])
plate2("f17.tex",.0105,dict(m=(12,415,"left","m"),f=(182,403,"below","f"),c=(262,398,"below","c"),a=(357,388,"right","a"),b=(251,92,"above right","b"),h=(155,97,"left","h"),g=(152,32,"above","g"),n=(45,262,"left","n"),y=(125,25,"left","")),
  "m f c a,c b,f h g,b n",curves=[("y","g","b",(325,195),(355,300),"a"),("h",(205,87),"b")],tags=[(232,270,"y"),(312,310,"u"),(308,372,"x"),(362,235,"z")])
plate2("f18.tex",.0090,dict(b=(20,525,"left","b"),n=(182,65,"above","n"),f=(213,460,"below","f"),s=(208,200,"above","s"),r=(257,207,"above","r"),a=(275,548,"below","a"),m=(307,120,"above","m"),c=(527,568,"below","c"),p=(400,122,"above","p"),o=(388,170,"left","o"),h=(450,390,"below","h"),e=(478,383,"above right","e"),
  d=(668,322,"above","d"),k=(767,288,"above right","k"),g=(870,258,"below right","g"),q=(930,238,"right","q"),l=(557,45,"left","l"),t=(592,28,"above","t")),"b n,b f h e d k g q,b a c,f s,f r,a m,c p,h o,c d,c k,c g,k l,g t",
  extra="",tags=[])
plate2("f19.tex",.0098,dict(p=(18,110,"left","p"),h=(72,85,"above","h"),k=(207,45,"above","k"),f=(268,35,"above","f"),c=(422,42,"above","c"),q=(545,75,"right","q"),m=(22,250,"left","m"),b=(145,244,"above left","b"),e=(290,238,"above","e"),d=(422,232,"below right","d"),n=(545,226,"right","n"),
  s=(12,415,"left","s"),a=(152,447,"below","a"),g=(300,440,"below","g"),t=(442,393,"right","t")),"m b e d n,h a,h g,k a,k g,f a,c a,c g,b a,c d".replace("k a,",""),
  curves=[("p","h",(140,60),"k","f",(340,32),"c","q"),("s",(80,436),"a",(225,452),"g","t")])
plate2("f20.tex",.0098,dict(p=(15,102,"left","p"),c=(190,30,"above","c"),f=(528,45,"above","f"),q=(600,65,"right","q"),l=(168,138,"left","l"),o=(490,140,"right","o"),m=(20,253,"left","m"),g=(143,247,"above left","g"),h=(290,235,"above right","h"),e=(452,217,"above right","e"),n=(592,207,"right","n"),
  s=(118,320,"above left","s"),t=(312,303,"below","t"),k=(424,290,"above right","k"),d=(412,325,"right","d"),a=(105,418,"below left","a"),b=(378,403,"below right","b"),z1=(85,322,"left",""),z2=(530,282,"left",""),l0=(58,178,"left",""),o2=(540,152,"left","")),
  "m g h e n,z1 s t k z2,a s g l c,c h t b,a b,a d,a o,a f,b k o f,l b",curves=[("p",(95,58),"c",(330,17),(440,25),"f","q"),("l0","l",(310,117),(400,122),"o","o2")])
plate2("f21.tex",.0098,dict(r=(42,200,"left","r"),g=(135,157,"above","g"),c=(305,125,"above left","c"),k=(420,127,"above right","k"),s=(500,140,"right","s"),l=(340,62,"above","l"),m=(42,262,"left","m"),n=(458,238,"right","n"),a=(170,372,"below","a"),b=(353,343,"below","b"),z=(110,380,"left",""),z2=(510,322,"left",""),
  t=(548,40,"left","t"),h=(588,32,"above","h"),f=(700,18,"above","f"),o=(775,22,"right","o"),p=(582,168,"left","p"),q=(800,140,"right","q"),d=(622,320,"below","d"),e=(780,308,"below","e")),
  "m n,z a b z2,g a,a c l,a k,c b,l b,k b,h d,d f e,p q,d e",curves=[("r","g",(230,133),"c",(365,122),"k","s"),("t","h",(645,20),"f","o")])
plate2("f22.tex",.0095,dict(c=(136,240,"above","c"),a=(20,420,"below left","a"),g=(103,415,"below","g"),h=(185,410,"below","h"),b=(262,405,"below","b"),f=(352,70,"above","f"),d=(305,400,"below","d"),k=(390,395,"below","k"),e=(455,390,"below","e")),"a g h b,c a,c g,c h,c b,f d,f k,f e,d k e")
plate2("f23.tex",.0098,dict(x1=(28,60,"left",""),x2=(210,55,"left",""),c=(400,48,"above right","c"),y1=(37,257,"left",""),a=(220,243,"below left","a"),b=(410,232,"right","b"),w1=(44,430,"left",""),w2=(228,424,"left",""),w3=(416,418,"left","")),
  "x1 x2 c b w3 w2 w1 y1 x1,x2 a w2,y1 a b,a c",tags=[(420,140,"x"),(290,212,"½R"),(368,125,"¼R")])

S=2.3; u=1j
def deg(x): return math.degrees(x)
def perp(p,q): return mob(p,cmath.rect(.5,tang(p,q)+math.pi/2))                 # a point on the left perpendicular at p
def dist(p,q): return 2*math.atanh(abs(mob(-p,q)))
def go(p,dirn,t): return mob(p,cmath.rect(math.tanh(t/2),dirn))
def sq(p,d,S,t=.15): return "\\draw[aux] (%.3f,%.3f)--(%.3f,%.3f)--(%.3f,%.3f);\n"%tuple(x for z in (p*S+cmath.rect(t,d),p*S+cmath.rect(t,d)+cmath.rect(t,d+math.pi/2),p*S+cmath.rect(t,d+math.pi/2)) for x in (z.real,z.imag))
# §32: the four kinds of uniform lines with one tangent
s=rim(S)+path([-.9999,.9999],"line width=.9pt")
r=1.1; ce=go(0j,math.pi/2,r); s+=path([go(ce,2*math.pi*k/72,r) for k in range(73)],"proof,line width=.9pt")
C,R=horo(0j,1j); s+=circ(C,R,S,"key")
h=.55; f=go(0j,math.pi/2,h); left=lambda t:go(f,0,t)
pts=[]
for k in range(-90,91):
    q=go(f,0,k/8); dq=tang(q,go(f,0,k/8+.01)); pts.append(go(q,dq-math.pi/2,h))
s+=path(pts,"line width=.9pt,quiet")+"\\node[dot] at (0,0){};\n"
write("s32-uniform.tex",s+"\\node[lab,sepia] at (1.28,1.45){$L$};\n")
# §32 III: the solid over the plane figure p, by its sections
S=1; sx,sy=2.6,.95; H=1.35
s="\\fill[sepia!12] (0,0) -- plot coordinates {%s} -- (%.3f,0) -- cycle;\n"%(" ".join("(%.3f,%.3f)"%(k*.05*sx,math.cosh(k*.05)**2*sy) for k in range(21)),sx)
s+=axes(H*sx+.2,3.6,"q","t:p")+path([complex(k*.05*sx,math.cosh(k*.05)**2*sy) for k in range(27)],"key")+path([1j*sy,complex(H*sx,sy)],"aux,hid")
s+="\\draw[aux] (%.2f,0)--(%.2f,%.3f);\\node[font=\\footnotesize,below] at (%.2f,-.03){$i$};\\node[font=\\footnotesize,left] at (0,%.2f){$1$};\\node[font=\\footnotesize,right] at (%.2f,%.2f){Σ};\n"%(sx,sx,math.cosh(1)**2*sy,sx,sy,H*sx,sy)
write("s32-solid.tex",s); S=2.3
g=lambda c:c*(math.exp(2)-math.exp(-2))+.5
print("§32 III, q=i, in units of pi: 1/8 -> %.3f, printed 1/2 -> %.3f, Σ -> 1"%(g(1/8),g(1/2)))
# §32 V
s="\\shade[bottom color=sepia!22,top color=white] (0,1) rectangle (2.4,3.7);\n"+floor(-.6,3.2)+"\\draw (0,.02)--(0,3.7) (2.4,.02)--(2.4,3.7);\\draw[key] (0,1)--(2.4,1);\\draw[key,proof] (0,2.2)--(2.4,2.2);\n"
s+="\\p{0,1}{left}{a}\\p{2.4,1}{right}{b}\\p{0,2.2}{left}{c}\\p{2.4,2.2}{right}{d}\\p{0,3.7}{above}{m}\\p{2.4,3.7}{above}{n}\\p{1.2,1}{below}{r}\\p{1.2,2.2}{above}{y}\\p{0,1.6}{left}{x}\n"
write("s32-strip.tex",s)
# §32, the end: S and Σ side by side
rows=[(r"\bigcirc x",r"\pi i\bigl(e^{\frac xi}-e^{\frac{-x}i}\bigr)",r"2\pi x"),(r"\odot x",r"\pi i^2\bigl(e^{\frac xi}-2+e^{\frac{-x}i}\bigr)",r"\pi x^2"),(r"cabdc",r"\tfrac12pi\bigl(e^{\frac qi}-e^{\frac{-q}i}\bigr)",r"pq"),
 (r"t:p",r"\tfrac14\bigl(e^{\frac qi}+e^{\frac{-q}i}\bigr)^2",r"1"),(r"\text{III}",r"\tfrac18pi\bigl(e^{\frac{2q}i}-e^{\frac{-2q}i}\bigr)+\tfrac12pq",r"pq"),(r"\text{VI}",r"\tfrac{\bigcirc x^2}{\pi}",r"4\pi x^2"),(r"\text{VII}",r"\tfrac12\pi i^3\bigl(e^{\frac{2x}i}-e^{\frac{-2x}i}\bigr)-2\pi i^2x",r"\tfrac43\pi x^3")]
open("fig/s32-table.tex","w").write("{\\small\\renewcommand\\arraystretch{1.45}\\begin{tabular}{@{}lll@{}}\n & \\textcolor{sepia}{S} & \\textcolor{sepia}{Σ}\\\\\\hline\n"+"".join("$%s$ & $%s$ & $%s$\\\\\n"%r for r in rows)+"\\end{tabular}}%\n")
# §33: the same numbers, three units
s=rim(S); a=-.62-.35j; out=[]
for t,col in ((3.0,"sepia"),(1.5,"proof"),(.5,"ink")):
    b,c=go(a,.0,t),go(a,math.pi/3,t); s+=path(geo(b,c),col+",line width=.9pt"); out.append((t,deg(math.atan(1/math.tan(math.pi/6)/math.cosh(t))),2*math.asinh(math.sinh(t)*.5)/t))
s+=path(geo(a,go(a,0,3.0)),"line width=.8pt")+path(geo(a,go(a,math.pi/3,3.0)),"line width=.8pt")+pt(a,"below left","a"); print("§33 (unit, angle, ratio):",[tuple(round(v,3) for v in o) for o in out])
write("s33-disc.tex",s)
# §34: the parallel with ruler and compass
b=.02-.34j; a=go(b,math.pi,.62); d=go(b,math.pi/2,1.3); end_n=mob(b,.999999)
da=tang(a,b); c=ray(a,go(a,da+math.pi/2,1)); 
def foot(p,q,dirn):                                          # the foot of p on the line through q in direction dirn
    lo,hi=-6,6
    for _ in range(90):
        mid=(lo+hi)/2; x=go(q,dirn,mid); v=(tang(x,p)-tang(x,go(q,dirn,mid+.01))+math.pi)%(2*math.pi)-math.pi
        lo,hi=(mid,hi) if abs(v)<math.pi/2 else (lo,mid)
    return go(q,dirn,lo)
e=foot(d,a,da+math.pi/2); rr=dist(d,e)
lo,hi=0,1.3
for _ in range(80):
    mid=(lo+hi)/2; lo,hi=(mid,hi) if dist(a,go(b,math.pi/2,mid))<rr else (lo,mid)
o=go(b,math.pi/2,lo); z=abs((tang(o,a)-tang(o,b)+math.pi)%(2*math.pi)-math.pi); par=abs((tang(d,end_n)-tang(d,b)+math.pi)%(2*math.pi)-math.pi)
print("§34: aob = %.4f°, angle of the parallel at d = %.4f°"%(deg(z),deg(par)))
s=rim(S)+path(geo(a,b),"")+path(ray(b,end_n*.99999),"line width=.8pt")+path(ray(a,go(a,da+math.pi/2,1)),"aux")+path(geo(b,d),"")+path(geo(d,e),"proof,line width=.9pt")+path(geo(a,o),"proof,line width=.9pt")+path(ray(d,end_n*.999),"key")
s+=path([go(a,da+x*math.pi/2/40,rr) for x in range(41)],"aux,hid")+mark(o,a,b,S,.3,"sepia,line width=.6pt")+mark(d,b,end_n*.9999,S,.3,"sepia,line width=.6pt")+sq(b,tang(b,d),S)+sq(a,da,S)+sq(e,tang(e,a),S)
s+=pt(a,"below","a")+pt(b,"below","b")+pt(d,"above","d")+pt(e,"left","e")+pt(o,"right","o")+pt(end_n,"right","m,\\,n",False)
write("s34-disc.tex",s)
# §35: the perpendicular to bq that is parallel to bn
b=-.62-.3j; n=P(1,97); al=math.radians(38); dq=tang(b,n*.99999)-al; tt=math.log(1/math.tan(al/2)); h=go(b,dq,tt)
s=rim(S)+path(end(b,n),"line width=.9pt")+path(ray(b,h),"line width=.9pt")+path(end(h,n),"key")+mark(b,n*.99999,h,S,.42)+sq(h,tang(h,b)-math.pi/2,S)
print("§35: right angle at h: %.3f°"%deg(abs((tang(h,n*.9999999)-tang(h,b)+math.pi)%(2*math.pi)-math.pi)))
s+=pt(b,"below left","b")+pt(h,"below right","h")+pt(n,"above","n,\\,o",False)+lb(ray(b,h)[-1],S,"right","q")
write("s35-disc.tex",s)
# §37: from above, on F
s="\\coordinate (b) at (0,0);\\coordinate (c) at (4.4,0);\\coordinate (a) at (1.5,2.7);\\coordinate (g) at (2.2,0);\\coordinate (d) at (.75,1.35);\n\\draw (b)--(c)--(a);\\draw[line width=.9pt] (b)--(a);\\draw[proof,line width=.9pt] (g)--(d);\\draw[key] ($(d)!-1.15cm!90:(a)$)--($(d)!1.15cm!90:(a)$);\n"
s+="\\draw[aux] ($(d)!.16cm!(a)$)--($(d)!.16cm!(a)!.16cm!90:(a)$)--($(d)!.16cm!90:(a)$);\n"
for q,pos in (("a","above"),("b","below left"),("c","below right"),("g","below"),("d","below left")): s+="\\node[dot] at (%s){};\\p{%s}{%s}{%s}\n"%(q,q,pos,q)
write("s37-F.tex",s+"\\p{$(d)!1.15cm!90:(a)$}{left}{q}\n")
# §38: nbq = R/3, X = 2
b=-.52-.38j; n=P(1,95); al=math.pi/6; dq=tang(b,n*.99999)-al; a=go(b,dq,math.log(1/math.tan(al/2))); j=corr(b,a,n); x=dist(a,j); print("§38: x = %.4f, ln 2 = %.4f"%(x,math.log(2)))
C,R=horo(b,n); s=rim(S)+circ(C,R,S,"sepia!45,line width=.5pt")+path(end(b,n),"line width=.9pt")+path(ray(b,a),"")+path(end(j,n),"line width=.9pt")+path(geo(j,a),"key")+mark(b,n*.99999,a,S,.45)+sq(a,tang(a,b)-math.pi/2,S)
s+=pt(b,"left","b")+pt(a,"below right","a")+pt(j,"below right","j")+pt(n,"above","m,\\,n",False)+lb(ray(b,a)[-1],S,"right","q")+lb(geo(j,a)[18],S,"left","x","sepia")
write("s38-disc.tex",s)
# §39–§40: triangles of equal area on ab
def area(p,q,r):
    an=lambda x,y,z:abs((tang(x,y)-tang(x,z)+math.pi)%(2*math.pi)-math.pi)
    return math.pi-an(p,q,r)-an(q,r,p)-an(r,p,q)
def curve(q,line_at,dist_,k):  # the point of the parallel at the abscissa k
    m0=go(0j,0,k); return go(m0,tang(m0,go(0j,0,k+.01))+math.pi/2,dist_)
hh=.62; top=lambda k:curve(None,None,hh,k); bot=lambda k:curve(None,None,-hh,k)
A,B=bot(-.55),bot(.55); s=rim(S)+path([-.9999,.9999],"aux")+path([top(k/8) for k in range(-50,51)],"key")+path([bot(k/8) for k in range(-50,51)],"aux,hid"); ars=[]
for k,col,nm in ((-1.55,"quiet","h"),(.1,"ink","c"),(1.7,"proof","f")):
    c=top(k); s+=path(geo(A,c),col+",line width=.7pt")+path(geo(B,c),col+",line width=.7pt")+pt(c,"above",nm); ars.append(area(A,B,c))
s+=path(geo(A,B),"line width=1pt")+pt(A,"below","a")+pt(B,"below","b")+lb(1+0j,S,"right","n")+lb(-1+0j,S,"left","m"); print("§40 areas:",[round(v,6) for v in ars])
write("s40-disc.tex",s)
# §43: three lines, each parallel to the two others
E3=[P(1,g) for g in (90,210,330)]
def full(u1,u2):
    m=(u1+u2); m0=m/abs(m); half=abs(cmath.phase(u1/u2))/2; p=m0*(1-math.sin(half))/math.cos(half); return [z for z in ray(p,mob(p,mob(-p,u1*.99999)*.5))[::-1]]+ray(p,mob(p,mob(-p,u2*.99999)*.5))
sides=[full(E3[k],E3[(k+1)%3]) for k in range(3)]
s=rim(S)+path(sides[0]+sides[1]+sides[2],"key,fill=sepia!14")
for t,col in ((.8,"proof"),(1.8,"proof"),(3.2,"proof")): v=[go(0j,cmath.phase(q),t) for q in E3]; s+=path(geo(v[0],v[1])+geo(v[1],v[2])+geo(v[2],v[0]),"proof,line width=.6pt"); print("§43 part of the whole: %.3f"%(area(*v)/math.pi))
write("s43-three.tex",s)
# §43: the regular quadrilateral □
rc=math.acosh(1/math.tan(math.pi/8)); rb=math.acosh(math.cos(math.pi/8)/math.sin(math.pi/4)); v=[go(0j,math.pi/4+k*math.pi/2,rc) for k in range(4)]; m=[go(0j,k*math.pi/2,rb) for k in range(4)]
s=rim(S)+path(sum([geo(v[k],v[(k+1)%4]) for k in range(4)],[]),"key,fill=sepia!8")+path(geo(0j,m[0])+geo(m[0],v[0])+geo(v[0],0j),"proof,line width=.9pt,fill=proof!20")
for k in range(4): s+=path(geo(0j,v[k]),"aux")+path(geo(0j,m[k]),"aux")
s+=pt(0j,"below left","a")+pt(m[0],"right","b")+pt(v[0],"above right","c")+lb(geo(m[0],v[0])[20],S,"right","x"); print("§43 quadrilateral: area/□ = %.4f, angle %.3f°, x=%.4f"%(8*area(0j,m[0],v[0])/math.pi,deg(2*abs((tang(v[0],0j)-tang(v[0],m[0])+math.pi)%(2*math.pi)-math.pi)),dist(m[0],v[0])))
write("s43-quad.tex",s)
