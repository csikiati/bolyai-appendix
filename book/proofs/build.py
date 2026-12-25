"""src/*.txt -> en/*.tex, hu/*.tex, and the table of theorems. Every `name` is looked up in the Lean files.
   python3 build.py <folder with the .lean files>"""
import re, sys, os, glob, collections
here = os.path.dirname(os.path.abspath(__file__))
LEAN = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, '..', '..', 'Bolyai')
KW = r'^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable )*(theorem|lemma|def|structure|class|abbrev|instance|inductive)\s+([^\s:({\[]+)'
DECL = collections.defaultdict(dict); TEXT = {}
for f in sorted(glob.glob(os.path.join(LEAN, '*.lean'))):
    m = os.path.basename(f)[:-5]; s = open(f, encoding='utf8').read().replace('\r\n', '\n')
    p = [(x.start(), x.group(1), x.group(2)) for x in re.finditer(KW, s, re.M)]
    for k, (a, kd, n) in enumerate(p):
        b = re.split(r'\n/-[-!]|\n(?:end|section|namespace|variable|open) ', s[a:p[k+1][0] if k+1 < len(p) else len(s)])[0].rstrip()
        sh = n.split('.')[-1]
        if m not in DECL[sh] or kd in ('theorem', 'lemma'):
            DECL[sh][m] = (kd, s.count('\n', 0, a) + 1, b.count('\n') + 1, b)
ORDER = ['Absolute','Measure','Area','Construct','Free','OnF','EuclidF','Curves','Solid','SolidF','Midline','Round','Sine','Sphere','Tangent','Uniform','Excess','Limit','Rings','Unit','Gauss','Regular','Only','Curvature','Evolute','Space','Figures','Ratio','Unknown','Surface','Conic','Quodnam','Corollaries','Sigma','ByLimit','FigSeven','OwnWay','Ending','Polygon','Nonnisi']
bad = []; used = collections.OrderedDict()
PLAIN = {'propext', 'Classical.choice', 'Quot.sound'}
def name(t, where):
    if t in PLAIN: return r'\texttt{%s}' % t
    if t.endswith('.lean'):
        if not os.path.exists(os.path.join(LEAN, t)): bad.append((where, t))
        return r'\href{https://github.com/csikiati/bolyai-appendix/blob/main/Bolyai/%s}{\texttt{\color{proof}%s}}' % (t, t)
    f, _, n = t.rpartition(':')
    c = DECL.get(n.split('.')[-1], {})
    if f and f not in c or not c: bad.append((where, t)); return r'\texttt{%s}' % n.replace('_', r'\_')
    if not f:
        c2 = [m for m in ORDER if m in c] or list(c); f = c2[0]
    used.setdefault((f, n.split('.')[-1]), where)
    return r'\lean{%s}{%s}' % (f, n)
U = {'∥': r'\ppar ', '≏': r'\pc ', '□': r'\sq ', '½': r'\tfrac12', '¼': r'\tfrac14', '⅛': r'\tfrac18', '⅓': r'\tfrac13', '⅙': r'\tfrac16', '○': r'\mdlgwhtcircle ', '⊙': r'\odot ', '°': r'^{\circ}', '→': r'\to ', '′': "'"}
def math(x):
    x = x.group(1)
    for a, b in U.items(): x = x.replace(a, b)
    return '$' + x + '$'
def inline(t, where):
    out = []
    for part in re.split(r'(`[^`]+`|\$[^$]+\$)', t):
        if part.startswith('`'): out.append(name(part[1:-1], where))
        elif part.startswith('$'): out.append(re.sub(r'\$([^$]+)\$', math, part))
        else:
            q = re.sub(r'§§(\d+)', r'§§\\,\1', part); q = re.sub(r'§(\d+)', r'\\sect{\1}', q)
            out.append(q.replace('%', r'\%').replace('_', r'\_').replace('&', r'\&'))
    s = re.sub(r'\*\*(.+?)\*\*', r'\\textbf{\1}', ''.join(out))
    return re.sub(r'\*(.+?)\*', r'\\emph{\1}', s)
def title(lang, n):
    return re.search(r'\\Par\{\d+\}\{(.*)\}', open(os.path.join(here, '..', lang, 's%02d.tex' % n), encoding='utf8').readline()).group(1)
def convert(lang, src):
    w = os.path.basename(src); out = []; st = [None]
    def close():
        if st[0]: out.append({'#': r'\end{steps}', '=': r'\end{claim}', '-': r'\end{itemize}'}[st[0]]); st[0] = None
    for ln in open(src, encoding='utf8').read().split('\n'):
        ln = ln.rstrip()
        if not ln: close(); out.append(''); continue
        k, r = ln[0], ln[1:].strip()
        if ln.startswith('@c '): close(); out.append(r'\Chap{%s}' % inline(ln[3:], w))
        elif ln.startswith('@s '): close(); out.append(r'\Tool{%s}' % inline(ln[3:], w))
        elif k == '@': close(); out.append(r'\Par{%s}{%s}' % (r, title(lang, int(r))))
        elif k in '#=-' and ln[1] == ' ':
            if st[0] != k: close(); out.append({'#': r'\begin{steps}', '=': r'\begin{claim}', '-': r'\begin{itemize}'}[k]); st[0] = k
            elif k == '=': out.append(r'\par')
            out.append((r'\item ' if k in '#-' else '') + inline(r, w))
        elif k == '~': close(); out.append(r'\own{%s}' % inline(r, w))
        elif k == '!':
            close(); figs = [x.split('|') for x in r.split('||')]
            out.append(r'\par\medskip\noindent ' + r'\hfill '.join(r'\onefig{%s}{fig/%s}{\figcap{%s}{%s}}' % (a[1].strip(), a[0].strip(), a[2].strip(), inline(a[3].strip(), w) if len(a) > 3 else '') for a in figs) + r'\par\medskip')
        else: close(); out.append(inline(ln, w))
    close()
    open(os.path.join(here, lang, w[3:-4] + '.tex'), 'w', encoding='utf8').write('\n'.join(out) + '\n')
def tokens(src):
    t = open(src, encoding='utf8').read()
    return re.findall(r'^@\d+|`[^`]+`', t, re.M), sum(1 for l in t.split('\n') if l[:2] == '# '), sum(1 for l in t.split('\n') if l[:2] == '= ')
E1 = sorted(glob.glob(os.path.join(here, 'src', 'en-*.txt')))
for f in E1: convert('en', f)
use_en = collections.OrderedDict(used)
for f in sorted(glob.glob(os.path.join(here, 'src', 'hu-*.txt'))):
    convert('hu', f); e = f.replace('hu-', 'en-'); a, b = tokens(e), tokens(f)
    if sorted(a[0]) != sorted(b[0]) or a[1:] != b[1:]:
        print('DIFF', os.path.basename(f), a[1:], b[1:], (collections.Counter(a[0]) - collections.Counter(b[0])), (collections.Counter(b[0]) - collections.Counter(a[0])))
# the table: every theorem named in the text, in the order of the files, with what it uses directly
CNT = collections.Counter(t for n in DECL for m in DECL[n] for t in set(re.findall(r"[A-Za-z][\w'₀-₉]*", DECL[n][m][3])))
thm = {(m, n) for n in DECL for m in DECL[n] if DECL[n][m][0] in ('theorem', 'lemma')}
rows = []
for f in ORDER + sorted({m for m, _ in use_en} - set(ORDER)):
    l = sorted((DECL[n][f][1], n) for m, n in use_en if m == f)
    if not l: continue
    rows.append(r'\filehead{%s}' % f)
    for line, n in l:
        kd, _, size, body = DECL[n][f]; seen = []
        if kd in ('theorem', 'lemma'):
            for t in re.findall(r"[A-Za-z][\w'₀-₉]*", re.sub(r'--[^\n]*', '', body)):
                if t != n and len(t) > 4 and '_' in t and t not in seen and any((m, t) in thm for m in (f,) + tuple(ORDER)) : seen.append(t)
        size_of = lambda x: max(DECL[x][m][2] for m in DECL[x])
        big = sorted([x for x in seen if size_of(x) > 9 and CNT[x] < 160], key=lambda x: -size_of(x) / (1 + CNT[x]) ** .3)[:7]
        big = [x for x in seen if x in big]
        rows.append(r'\row{%s}{%s}{%d}{%d}{%s}' % (f, n, line, size, ', '.join(r'\tname{%s}' % x for x in big) if big else r'\textemdash' if kd in ('theorem', 'lemma') else r'\defn'))
open(os.path.join(here, 'table.tex'), 'w', encoding='utf8').write('\n'.join(rows) + '\n')
print('names', len(use_en), 'unknown', bad)
