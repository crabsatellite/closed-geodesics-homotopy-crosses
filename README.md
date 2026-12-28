# Closed Geodesics on Homotopy Rank-One Spaces

Alex Chengyu Li's manuscript gives an affirmative answer to Question 1 in Section 7 of Chen, Deng, and Zhang. It proves that every smooth Riemannian metric on a closed smooth manifold homotopy equivalent to a simply connected compact rank-one symmetric space admits infinitely many nonconstant prime closed geodesics with pairwise distinct geometric images. The models are $S^n$ for $n\ge2$, $\mathbb{C}P^m$ and $\mathbb{H}P^m$ for $m\ge1$, and $\mathbb{O}P^2$. [Chen–Deng–Zhang, arXiv:2610.21054v2, §7](https://arxiv.org/html/2610.21054v2#S7)

[Read the manuscript (PDF)](Closed-Geodesics-on-Homotopy-Rank-One-Spaces.pdf) · [LaTeX source](paper.tex) · [Bibliography](references.bib) · [Lean verification scope](FORMALIZATION_BOUNDARY_REPORT.md)

The proof transports the unfiltered loop-space structures and obtains the needed length and energy estimates in the prescribed metric on the target manifold. Its main inputs are Clivio's based Goresky–Hingston coproduct naturality, the fixed-degree filling theorem of Block, Manin, and Weinberger, and Chen–Deng–Zhang's cut constructions and finite-prime criterion. Appendix A gives an alternative proof for simply connected mod-2 homology spheres and discusses prior results for that class. [Clivio, arXiv:2510.23812v1](https://arxiv.org/abs/2510.23812v1) · [Block–Manin–Weinberger, GAFA](https://doi.org/10.1007/s00039-026-00752-2) · [Chen–Deng–Zhang, arXiv:2610.21054v2](https://arxiv.org/abs/2610.21054v2)

[Paper archive](https://doi.org/10.5281/zenodo.24792128)

For Proposition 4.6 the input is a cycle below the specified length threshold that bounds in the entire based loop space. The proposition gives a filling with a controlled length bound. The original filling can have arbitrarily large length.

## What the Lean code proves

The four modules in the default build verify statements about sequences, degrees, polynomial identities and algebraic consequences of the specified chain and cut data. The paper supplies the geometric constructions and the proof that each metric satisfies the required conditions. Neither geometric infinitude theorem has a complete Lean proof.

See the [list of checked results and their assumptions](FORMALIZATION_BOUNDARY_REPORT.md). The build uses Lean v4.34.1 and Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612.

## Building locally

```powershell
lake exe cache get
lake build
```

The default build includes the four component modules. The files HomotopyCrossGateStatements.lean and HomotopyCrossReferenceGate.lean assume extra statements and are excluded from this proof check. The [Lake configuration](lakefile.toml) defines the library and the [manifest](lake-manifest.json) pins dependencies. The [kernel check script](closed-geodesics-kernel-check.py) and [kernel verification policy](closed-geodesics-kernel-policy.json) specify the audited declaration and axiom checks.

## License and citation

The Lean code and verification scripts are under the [MIT License](LICENSE). The manuscript source and PDF are under Creative Commons Attribution 4.0 International. Citation metadata is in [CITATION.cff](CITATION.cff).
