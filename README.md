<!-- AUTOGEN:research-state START -->
## Current research status / 当前研究状态

Generated from the strategy registry. This block is authoritative for current
state; dated project notes and receipts below retain their historical scope.

- `closed-geodesics-homotopy-crosses`: current research stage **working-paper**; formalization progress **partial**; public edition **not-public**; SSRN **not-recorded** (—).

See `RESEARCH_STATUS.json` for identifiers and next actions. Do not edit this block.
<!-- AUTOGEN:research-state END -->

# Closed Geodesics on Homotopy Rank-One Spaces

Alex Chengyu Li's manuscript gives an affirmative answer to Question 1 in Section 7 of Chen, Deng, and Zhang. It proves that every smooth Riemannian metric on a closed smooth manifold homotopy equivalent to a simply connected compact rank-one symmetric space admits infinitely many nonconstant prime closed geodesics with pairwise distinct geometric images. The models are $S^n$ for $n\ge2$, $\mathbb{C}P^m$ and $\mathbb{H}P^m$ for $m\ge1$, and $\mathbb{O}P^2$. [Chen–Deng–Zhang, arXiv:2610.21054v2, §7](https://arxiv.org/html/2610.21054v2#S7)

[Read the manuscript (PDF)](Closed-Geodesics-on-Homotopy-Rank-One-Spaces.pdf) · [LaTeX source](paper.tex) · [Bibliography](references.bib) · [Lean verification scope](FORMALIZATION_BOUNDARY_REPORT.md)

The proof transports the unfiltered loop-space structures and obtains the needed length and energy estimates in the prescribed metric on the target manifold. Its main inputs are Clivio's based Goresky–Hingston coproduct naturality, the fixed-degree filling theorem of Block, Manin, and Weinberger, and Chen–Deng–Zhang's cut constructions and finite-prime criterion. Appendix A gives an alternative proof for simply connected mod-2 homology spheres and discusses prior results for that class. [Clivio, arXiv:2510.23812v1](https://arxiv.org/abs/2510.23812v1) · [Block–Manin–Weinberger, GAFA](https://doi.org/10.1007/s00039-026-00752-2) · [Chen–Deng–Zhang, arXiv:2610.21054v2](https://arxiv.org/abs/2610.21054v2)

## Lean 4 components

The code checks scalar Fekete bounds, degree and polynomial identities, and algebraic implications with specified abstract chain or comparison data. See the boundary report for the assumptions of those declarations. The toolchain is Lean v4.34.1 and Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612. [Formalization boundary report](FORMALIZATION_BOUNDARY_REPORT.md)

**Verification boundary.** The retired reference-gated assembly uses six extra axioms and is retained for historical reference. The fixed-degree filling axiom is false for the arbitrary filtered complexes it quantifies over, and the finite-prime axiom does not bind its hypotheses to the geometric loop spaces. These declarations and their replay do not constitute a reference-gated proof of the manuscript's theorems. [Gate declarations](HomotopyCrossGateStatements.lean) · [Historical assembly](HomotopyCrossReferenceGate.lean)

## Building locally

```powershell
lake exe cache get
lake build
```

The default build includes the four component modules. The retired gate specifications and assembly are outside the default build. The [Lake configuration](lakefile.toml) defines the library and the [manifest](lake-manifest.json) pins dependencies. The [kernel check script](closed-geodesics-kernel-check.py) and [kernel verification policy](closed-geodesics-kernel-policy.json) specify the audited declaration and axiom checks.

## License and citation

The Lean code and verification scripts are under the [MIT License](LICENSE). The manuscript source and PDF are under Creative Commons Attribution 4.0 International. Citation metadata is in [CITATION.cff](CITATION.cff).
