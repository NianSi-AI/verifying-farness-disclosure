# Verifying Distributional Farness as Data Become Public

[![Lean](https://github.com/NianSi-AI/verifying-farness-disclosure/actions/workflows/lean.yml/badge.svg)](https://github.com/NianSi-AI/verifying-farness-disclosure/actions/workflows/lean.yml)

**Haoyu Wang** · Independent Researcher · [Preprint, 17 December 2026](paper/paper.pdf)

How much does it cost to ask for evidence *after* publishing the data that could have checked it? A verifier holds labelled pairs, one independent draw from each of two unknown laws. The honest prover receives independent data over time. A dishonest prover can invent each new report after seeing past releases, but cannot revise earlier commitments.

## Main result

Fix an alphabet of size $n\ge 2$, $0<\varepsilon\le 1/4$, and $R\ge 0$ trusted pairs. Before pair $j$ becomes public, the honest prover has $m_j$ private pairs. For **every** deterministic nondecreasing schedule of nonnegative integers and every positive integer $s$ or $s=\infty$, Theorem 3 gives two guarantees. A level is a distinct positive mass of $(P+Q)/2$.

Verification requires confirmation with probability at most $1/3$ under $P=Q$ against every prover, and at least $2/3$ under $\mathrm{TV}(P,Q)\ge\varepsilon$ with the honest prover. Communication and computation are unrestricted.

Put $k_j=\max(R,m_j)$. Equations (6)–(7) use **one** nonnegative measure on positive reals across all stages, of mass at most one and support size at most $s-1$ (no support restriction for infinity).

```math
\mathcal I_s=\inf_\mu\sum_{j=1}^R
\min\left\lbrace \varepsilon^2,
\frac{\varepsilon^4 k_j^2}{n^2\left(k_j/n+\int k_j u e^{-k_j u}\,d\mu(u)\right)}\right\rbrace.
```

- At $\mathcal I_s\le 10^{-16}$, even arbitrary interaction fails with both hypotheses capped at $s$ levels.
- At $\mathcal I_s\ge 5\cdot 10^{15}$, a single verifier given only $R$ in advance works for all such alternatives against unrestricted equality nulls. It uses letter equality and arriving report lengths.

The score is zero for $R=0$. The cutoffs leave the optimal risk in between open.

**One archive.** With $h$ public pairs, $m$ private pairs and $t$ blind pairs, $R=h+t$. The unrestricted score is the maximum of the direct testing and independent validation terms in (2). In example (3), disclosing the archive first raises the required history from order $n^{47/50}$ to $n^{6/5}$. Two levels exhibit a logarithmic transition. Three recover the unrestricted rate.

**Many releases.** Weak stages can jointly succeed even when every single predetermined checkpoint fails. Recovering the unrestricted rate can require $\Theta(\log n)$ levels. The adaptive guarantee in Proposition 4 bounds a joint failure event under freshness, without asserting conditional power for each realized schedule.

## What Lean proves

See [Section 7](paper/scope.tex). The formal boundary concerns **finite direct reports, deterministic schedules and positive integer level caps**.

| Paper | Lean 4 |
| --- | --- |
| Theorem 3, both cutoffs | [deterministic_boundary](lean/Joint/ReleaseLower.lean) uses [Draw.Works](lean/Joint/DrawGap.lean) with the cap on **both** hypotheses and finite weighted designs. |
| Stronger null guarantee | [deterministic_upper](lean/Joint/ReleaseUpper.lean) gives one test per fixed alphabet and plan, simultaneously for all eligible caps and separations. Size is at most 1/16 at unrestricted equality and power is at least 19/20 above or at the upper cutoff. |
| §5 randomized verifier | A different witness uses the last half (rounded up), one visible training prefix per step, and exact averaging over training choices and both scores. No efficiency guarantee. |
| §6 Poisson extraction | A separate fixed-sample argument uses groups of 64 positions and conditional reconstruction. Its intermediate gap is at least 1/5. The paper obtains a gap exceeding 0.30 in a different experiment. |
| Further paper arguments | The general staged interaction reduction, general measures, adaptive arrivals, the randomized implementation, the conditional comparison in §4.2 and class recovery at the start of §6 are outside this formal result. |

## Reproduce

From the repository root, use TeX Live with Libertinus, TikZ and the packages in [the preamble](paper/preamble.tex). Build into a separate directory to preserve the distributed PDF.

~~~sh
cd paper
mkdir -p build
for i in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=build paper.tex || exit 1
done
cd ..
~~~

With [elan](https://github.com/leanprover/elan), Git and Python 3.10+ installed, run the following from the root. The project pins Lean 4.36.0 and the mathlib revision in [the manifest](lean/lake-manifest.json). The first run needs network access for dependencies and cache files.

~~~sh
cd lean
elan toolchain install "$(cat lean-toolchain)"
python3 ../scripts/check_lean.py sources
lake exe cache get
lake build Joint
python3 ../scripts/check_lean.py axioms
~~~

The source check scans project Lean files for proof holes and axiom declarations. A fresh import of Joint must report exactly `propext`, `Classical.choice` and `Quot.sound` for each of the two named theorems.

## Citation

~~~bibtex
@misc{wang2026verifying,
  author = {Wang, Haoyu},
  title  = {Verifying Distributional Farness as Data Become Public},
  year   = {2026},
  note   = {Preprint, 17 December 2026},
  url    = {https://github.com/NianSi-AI/verifying-farness-disclosure}
}
~~~

[License](LICENSE) · MIT for code, workflow, scripts and README. CC BY 4.0 for the preprint PDF and TeX sources.
