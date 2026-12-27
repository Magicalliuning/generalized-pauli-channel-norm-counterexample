# Counterexample to Generalized Pauli Channel Maximum Output Norm Formulas and Exact Rank-4 Weyl Projector Overlap

**Author:** Liuning Peng (ORCID: [0009-0004-2819-1782](https://orcid.org/0009-0004-2819-1782))

## Summary

This repository provides exact rational, algebraic, and Lean 4.33.1 machine-checked proofs (standard three axioms only: `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero `native_decide`, zero extra axioms) for two tightly linked qutrit results:

1. **Counterexample to axis-state maximum output norm formulas (in the cited arXiv v1 preprints):**
   For the two-MUB decoherence mixture on $\mathbb{C}^3$ with parameter vector $p = (0, 1/2, 1/2, 0, 0)$ (multipliers $\lambda = (1/4, 1/4, -1/2, -1/2)$),
   $$\Phi(A) = \frac{1}{4}\sum_{U \in \{Z, Z^*, X, X^*\}} UAU^* = -\frac{1}{2}\operatorname{id} + \frac{3}{4}(\Delta_Z + \Delta_X),$$
   every axis state yields maximum output eigenvalue $B(p) = 1/2$, whereas:
   - Pure rational witness $x = (1,-1,0)^T/\sqrt{2}$, $y = (1,1,-1)^T/\sqrt{3}$ achieves $\operatorname{Tr}(P_y \Phi(P_x)) = 7/12 > 1/2$;
   - Algebraic Weyl witness $v = (6, 1+i\sqrt{11}, 1+i\sqrt{11})^T/\sqrt{60}$, $x = \bar{v}$, $y = v$ achieves $\operatorname{Tr}(P_v \Phi(P_{\bar{v}})) = 3/5 > 1/2$;
   - Strictly positive interior parameter vectors with four distinct multipliers (e.g., $p = (4, 27, 25, 9, 7)/72$ with $B = 31/72$ vs. $197/432$ and $7/15$) show an open set in the relative interior of the probability simplex violates the formula;
   - For Schatten exponent $s = 4$, the rational witness achieves $\operatorname{Tr}(\Phi(P_x)^4) = 65/512 > 1/8 = \max_{\text{axis}} \operatorname{Tr}(\Phi(P_{\text{axis}})^4)$ (and for all real $s \ge 4$, the Weyl witness exceeds the axis bound since $(6/5)^4 > 2$).

   This refutes:
   - K. Siudzińska, `arXiv:1810.05160v1` (*Phys. Rev. A* 99, 012340 (2019)), Proposition 2 Eq. (36) and the first sentence of Corollary 3 (it does **not** refute the multiplicative statement assuming $|\lambda_{\max}| \ge |\lambda_{\min}|$);
   - M. Nathanson and M. B. Ruskai, `arXiv:quant-ph/0611106v1` (*J. Phys. A* 40, 8171 (2007)), Appendix B.2 Theorem 27 Eq. (67) and the universal axis-state maximum output norm claim in Conjecture 9 for $s \ge 4$ (when negative multipliers are allowed; it does **not** address non-negative-multiplier theorems, $s=2$, minimum output entropy, or multiplicativity).

2. **Exact maxima of the rank-4 Weyl projector and channel (`lean/WeylProjector.lean`, `lean/WeylChannel.lean`):**
   - For $P_{\rm W} = \frac{1}{3}\sum_{U \in \{Z,Z^*,X,X^*\}} \mathrm{vec}(U)\mathrm{vec}(U)^*$ (self-adjoint, idempotent, rank 4 on $\mathbb{C}^3 \otimes \mathbb{C}^3$), the exact maximum product-state overlap is $p_{\max}(P_{\rm W}) = 4/5$, refuting any universal $5/6$ lower bound on rank-4 two-qutrit subspaces;
   - Equivalently, $\nu_\infty(\Phi) = \frac{3}{4} p_{\max}(P_{\rm W}) = 3/5$.
   - The companion document `docs/WEYL4.md` and integer script `scripts/cert_p4_weyl.py` give the full argument for $p_{\max}(P_{\rm W}) = 4/5$; note that the universal lower bound $p_{\max}(P) > 373/500$ for all rank-4 projections is **not** formalized in Lean here.

## Honest Scope, Version Caveats, and Prior-Art Attribution

- **Preprint vs. journal PDFs:** The equation-by-equation refutation applies strictly to the two cited arXiv v1 preprints (`arXiv:1810.05160v1` and `arXiv:quant-ph/0611106v1`). As of 2026-12-27, Crossref update queries for both DOIs (`10.1103/PhysRevA.99.012340` and `10.1088/1751-8113/40/28/S22`) returned 0 linked updates; publisher final PDFs have **not** yet been inspected page-by-page.
- **Equivalence classification:** The affine equivalence of four-point Bell subsets containing no full line (including $\{Z, Z^*, X, X^*\}$) is prior art due to Baumgartner, Hiesmayr, and Narnhofer (`arXiv:quant-ph/0606083`, Theorem 3). No novelty is claimed for that classification.
- **Scope boundary:** This is a counterexample to generalized Pauli channel maximum output norm formulas; it is **not** a counterexample to APPT $\Leftrightarrow$ AS for two-qutrit quantum states.
- **Priority caveat:** No claim of global priority over unindexed errata or unpublished notes is made.

## Repository Contents

- `lean/` — Eight self-contained Lean 4.33.1 modules (using only Mathlib + standard three axioms):
  - `PauliAudit.lean` → `PauliFinite.lean` (counterexample witnesses for $\nu_\infty$ and Schatten $s=4$)
  - `PauliAudit.lean` → `WeylGram.lean` + `WeylUpper.lean` → `WeylOperator.lean` → `WeylProduct.lean` → `WeylProjector.lean` & `WeylChannel.lean` (exact maxima $4/5$ and $3/5$)
- `scripts/pauli_compare.py` — Exact arithmetic verification in $\mathbb{Q}(\sqrt{-3}, \sqrt{-11})$ across all 12 rays, 9 matrix units, and 4 parameter vectors.
- `scripts/cert_p4*.py` — Exact integer/rational scripts from the companion rank-4 Weyl analysis.
- `docs/PAULI_COMPARISON.md` — Detailed Chinese technical report with exact derivations and equation references.
- `docs/WEYL4.md`, `docs/PROOF_P4.md` — Companion rank-4 Weyl subspace notes.

## Quick Verification

```bash
python3 scripts/pauli_compare.py
shasum -a 256 -c SHA256SUMS.txt
```

To check the Lean 4.33.1 files against a matching Mathlib environment (with `LEAN_PATH` including `lean/` and Mathlib):

```bash
cd lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o PauliAudit.olean PauliAudit.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o PauliFinite.olean PauliFinite.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o WeylUpper.olean WeylUpper.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o WeylGram.olean WeylGram.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o WeylOperator.olean WeylOperator.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o WeylProduct.olean WeylProduct.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o WeylProjector.olean WeylProjector.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o WeylChannel.olean WeylChannel.lean
```

## License

Original code and documentation are released under the MIT License (see `LICENSE`). Third-party papers are cited, not redistributed.

*AI assistance disclosure:* Computational verification scripts, Lean 4 formalizations, and documentation were developed with substantial AI assistance; independent human peer review is not claimed.
