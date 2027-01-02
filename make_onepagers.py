#!/usr/bin/env python3
"""Render the swap-distance-lean v1.4.1 technical one-pager (ReportLab, US Letter), then the 300 DPI PNG.

    python3 make_onepagers.py

Writes, in the repository root:
    swap-distance-lean-one-pager-v1.4.1.pdf / .png

Every statement and number on this page comes from the committed README.md and the
Lean sources in SwapDistance/. The axiom line is from the lean-integrity CI run on
b03b7f8 (sorry-detect lean-integrity at 80a2877), whose Lean sources this packaging
release leaves unchanged. The PNG step needs pdftoppm (poppler-utils) and stamps 300 DPI.
"""
import shutil
import subprocess
from pathlib import Path

from reportlab.lib.pagesizes import letter
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors

pdfmetrics.registerFont(TTFont("DejaVu", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"))
pdfmetrics.registerFont(TTFont("DejaVu-Bold", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"))

ROOT = Path(__file__).resolve().parent
W, H = letter
LM, RM = 46, W - 46

INK = colors.HexColor("#111111")
MUT = colors.HexColor("#555555")
ACC = colors.HexColor("#0b3d91")
HEADBG = colors.HexColor("#e8eef8")
LINE = colors.HexColor("#bbbbbb")

VERSION = "v1.4.1"


class Page:
    def __init__(self, out, title):
        self.c = canvas.Canvas(str(out), pagesize=letter)
        self.c.setTitle(title)
        self.c.setAuthor("Heywood Geblomi")
        self.y = H - 44

    def header(self, kicker, title, subtitle, byline):
        c = self.c
        y = self.y
        c.setFillColor(MUT); c.setFont("DejaVu-Bold", 8)
        c.drawString(LM, y, kicker)
        y -= 26
        c.setFillColor(INK); c.setFont("DejaVu-Bold", 22)
        c.drawString(LM, y, title)
        y -= 17
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", 11.5)
        c.drawString(LM, y, subtitle)
        y -= 14
        c.setFillColor(MUT); c.setFont("DejaVu", 9)
        c.drawString(LM, y, byline)
        y -= 10
        c.setStrokeColor(INK); c.setLineWidth(1); c.line(LM, y, RM, y)
        self.y = y

    def para(self, text, size=9, leading=11.6, font="DejaVu", color=INK, indent=0):
        c = self.c
        y = self.y
        c.setFont(font, size); c.setFillColor(color)
        line = ""
        for w in text.split():
            t = (line + " " + w).strip()
            if c.stringWidth(t, font, size) > RM - LM - indent:
                c.drawString(LM + indent, y, line); y -= leading; line = w
            else:
                line = t
        if line:
            c.drawString(LM + indent, y, line); y -= leading
        self.y = y
        return y

    def head(self, text):
        c = self.c
        y = self.y - 6
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", 11)
        c.drawString(LM, y, text)
        self.y = y - 13

    def table(self, cols, hdr, rows, rh=15, size=8.5):
        c = self.c
        y = self.y
        top = y + 4
        c.setFillColor(HEADBG); c.rect(LM, y - 4, RM - LM, rh, stroke=0, fill=1)
        c.setFillColor(INK); c.setFont("DejaVu-Bold", size)
        for x, h in zip(cols, hdr):
            c.drawString(x + 3, y, h)
        y -= rh
        for r in rows:
            for x, val in zip(cols, r):
                c.setFillColor(INK); c.setFont("DejaVu", size)
                c.drawString(x + 3, y, val)
            c.setStrokeColor(LINE); c.setLineWidth(0.4); c.line(LM, y - 4, RM, y - 4)
            y -= rh
        c.setStrokeColor(LINE); c.line(LM, top, RM, top)
        self.y = y

    def code(self, lines):
        c = self.c
        for ln in lines:
            c.setFillColor(INK); c.setFont("Courier", 8.5)
            c.drawString(LM, self.y, ln)
            self.y -= 11

    def footer(self, left, right):
        c = self.c
        y = self.y - 5
        c.setStrokeColor(LINE); c.line(LM, y, RM, y)
        y -= 11
        c.setFillColor(MUT); c.setFont("DejaVu", 7.5)
        c.drawString(LM, y, left)
        c.drawRightString(RM, y, right)
        self.y = y

    def save(self):
        print(self.c._filename, "bottom y =", round(self.y, 1))
        self.c.showPage(); self.c.save()


def stat_cards(p, items, h=62):
    c = p.c
    y = p.y
    gap = 10
    w = (RM - LM - gap * (len(items) - 1)) / len(items)
    for k, (big, l1, l2, col) in enumerate(items):
        x = LM + k * (w + gap)
        c.setFillColor(colors.HexColor("#f3f6fb")); c.rect(x, y - h, w, h, stroke=0, fill=1)
        c.setFillColor(col); c.rect(x, y - h, 4, h, stroke=0, fill=1)
        c.setFont("DejaVu-Bold", 24); c.drawString(x + 14, y - 28, big)
        c.setFillColor(INK); c.setFont("DejaVu", 8.2)
        c.drawString(x + 14, y - 42, l1)
        c.drawString(x + 14, y - 53, l2)
    p.y = y - h - 10


def main_page():
    out = ROOT / f"swap-distance-lean-one-pager-{VERSION}.pdf"
    p = Page(out, f"swap-distance-lean {VERSION}: Lean 4 formalization of the swap-distance theorem")
    p.header(
        f"SWAP-DISTANCE-LEAN  /  {VERSION}  /  LEAN 4.35.0 + MATHLIB v4.35.0  /  KENDALL AND ADJACENT-SWAP DISTANCE",
        "SWAP-DISTANCE-LEAN",
        "Minimum adjacent swaps into tier, fairness, and lock targets, formalized in Lean 4.",
        f"Heywood Geblomi  |  January 1, 2027  |  {VERSION}  |  packaging of main b03b7f8 (tag v1.4)",
    )
    p.y -= 12
    stat_cards(p, [
        ("666", "declarations checked by the", "lean-integrity gate: pass", ACC),
        ("L0\u2013L15", "README lemmas proved;", "L16 tested, not proved", ACC),
        ("28,207,510", "exhaustive n \u2264 8 cases in the", "gate differential tests", ACC),
    ])
    p.para("swap-distance-lean formalizes the swap-distance theorem from HeywoodGeblomi/fbs-gyro-pipeline. "
           "Rankings are permutations of Fin n in one-line notation, d(p) is the Kendall distance from the "
           "reference ranking rs, and moves are adjacent swaps. It proves the minimum number of adjacent swaps "
           "from rs into a tier target, into a two-sided fairness target {\u0394 \u2264 \u0394*}, and into their "
           "front-first composition, and then studies which lock targets are gated.")

    p.head("What is proved")
    cols = [LM, LM + 150]
    rows = [
        ("Part A (tier targets)", "min d into T_f = |V_f|; stable sort by (f i, i) is the unique closest  [L6_tier_distance]"),
        ("Theorem A (fairness)", "if 1 ≤ Δ* ∨ Even (S(rs)), min d into {Δ ≤ Δ*} = K*  [theoremA]"),
        ("Composition", "min adjacent swaps into the front-first combined target = |V_front| + K*  [composition]"),
        ("Theorem A, gated", "the stable sort gate f σ is the gate of T_f from every σ  [A_tier_gated]"),
        ("Theorem B", "L(P) is geodesically convex but not gated: n = 3, P = {1 ≺ 2}, σ = 231  [B_LP_not_gated]"),
        ("Theorem C", "from σ ∈ L(P), geodesics to the front and layer gates stay in L(P)  [C_lock_preserving_retraction]"),
        ("Layer decomposition", "d(σ, T_layers) = |brokenLocks σ| + |buryingInv ℓ σ|  [layer_distance_decomp]"),
        ("Sandwich of L(P)", "|brokenLocks σ| ≤ d(σ, L(P)) ≤ |brokenLocks σ| + |buryingInv ℓ σ|  [LP_distance_sandwich]"),
        ("231 obstruction", "positive tax iff σ has a 231 sandwich; unique inclusion-minimal obstruction  [tax_pos_iff_sandwich231]"),
        ("Nested gates", "P ⊆ Q: L(Q) gated in L(P) iff no new triple; in S_n iff Q is a weak order  [nested_gated_iff]"),
        ("Certified projections", "no 231 sandwich: the repair is the unique nearest point of L(P)  [certified_projections]"),
        ("Out-degree certificate", "no 231 sandwich iff lock-tournament out-degrees are {0, …, n−1}  [not_sandwich231_iff_outDeg]"),
        ("Count formula", "number of 231 triples = C(n,3) − Σ_u C(s_u, 2)  [n231_count_formula]"),
        ("Pareto instances", "lock and layer hypotheses discharged for concrete point sets  [pareto_A_layers, …]"),
    ]
    p.table(cols, ["result", "statement  [Lean name]"], rows, size=8.0, rh=13.5)

    p.head("Witness rows (decide checks, \u03c8 = 9/10)")
    p.para("K* is not a layer-pair count. On the three smallest witnesses from the pipeline's PR #4 table: "
           "n = 4, layers 1,2,3,4 gives K* = 1 with every layer count 0; n = 3, layers 1,3,2 gives K* = 0 with "
           "non-front layer count 1; n = 2, layers 2,1 gives K* = 0 with |V_front| = |V_layers| = 1.",
           size=8.5, leading=10.8)

    p.head("Axioms and verification")
    p.para(AXIOMS, size=8.5, leading=10.8)

    p.head("What this does not claim")
    p.para("L16, the pipeline's own gate (gate_layer, layer_distance, and the C++ gate_layer_fast and "
           "layer_distance_fast in fbs-gyro-pipeline at a3ea0d7), is not proved: it is covered by the exhaustive "
           "n \u2264 8 differential test, 28,207,510 cases. The C++ kernel behind lock_cert.certify is likewise "
           "tested, not proved. The count formula is proved for the scores scores_brute computes, over a "
           "LinearOrder, so float64 NaNs are excluded. The nested-gate characterization was not found in the "
           "sources checked; no priority claim is made here. The rest of the pipeline is not tested in this repo.",
           size=8.5, leading=10.8)

    p.head("Reproduce")
    p.code(["lake exe cache get", "lake build", "lake exe gate_diff_test"])
    p.footer("README.md  |  github.com/HeywoodGeblomi/swap-distance-lean  |  from fbs-gyro-pipeline", "Apache-2.0 License")
    p.save()
    return out


AXIOMS = ("The lean-integrity gate (sorry-detect at 80a2877) passed on main b03b7f8, the commit this packaging release leaves unchanged in its Lean sources: ""666 declarations checked, build, warnings-as-errors, sorry/admit scan, axiom allowlist and leanchecker replay all pass. ""Axiom sets: 514 declarations use propext, Classical.choice and Quot.sound; 68 use propext and Quot.sound; 43 use propext; 19 use Quot.sound; 22 use none. ""No sorry, no admit, no extra axioms, no declared trust boundary. GitHub CI on b03b7f8 is green, including the gate differential test.")


def to_png(pdf):
    if not shutil.which("pdftoppm"):
        raise SystemExit("pdftoppm (poppler-utils) is required for the 300 DPI PNG")
    stem = pdf.parent / pdf.name[:-len(".pdf")]
    subprocess.run(["pdftoppm", "-png", "-r", "300", "-singlefile", str(pdf), str(stem)], check=True)
    png = pdf.parent / (stem.name + ".png")
    try:
        from PIL import Image
        im = Image.open(png)
        im.save(png, dpi=(300, 300))
    except ImportError:
        pass
    print("wrote", png)


if __name__ == "__main__":
    to_png(main_page())
