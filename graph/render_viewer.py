"""Write the self-contained viewer page (docs/index.html) from viewer_template.html + graph_data.json."""
import os
here = os.path.dirname(os.path.abspath(__file__))
tpl = open(os.path.join(here, "viewer_template.html"), encoding="utf-8").read()
data = open(os.path.join(here, "graph_data.json"), encoding="utf-8").read()
out = os.path.join(here, "..", "docs", "index.html")
open(out, "w", encoding="utf-8").write(tpl.replace("/*DATA*/null", data))
print("wrote", os.path.normpath(out))
