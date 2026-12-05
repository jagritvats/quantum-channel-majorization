# The Weight-Two Erasure Sector of the Four-Qubit Depolarizing Majorization Conjecture

**Author:** Jagrit Vats (Independent Researcher, Bengaluru, India · [ORCID 0009-0007-6256-031X](https://orcid.org/0009-0007-6256-031X) · [github.com/jagritvats](https://github.com/jagritvats))  
**Repository:** [github.com/jagritvats/quantum-channel-majorization](https://github.com/jagritvats/quantum-channel-majorization)  
**Archive:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24866749.svg)](https://doi.org/10.5281/zenodo.24866749) (v1.1.0)

This repository holds two manuscripts and the exact computations behind them:

1. **Main manuscript (`paper.tex`):** *The Weight-Two Erasure Sector of the Four-Qubit Depolarizing Majorization Conjecture*.
2. **Companion note (`hi3_companion/paper.tex`):** *A Sharp Exact-Majorization Dichotomy for Unital Qubit Channels, Two-Copy Depolarizing Extensions, and Spin-Flip Spectral Identities*.

---

## Main manuscript: what is proved and what is open

For $q \in [0,1]$, the four-qubit output $\mathcal{D}_{q,2}^{\otimes 4}(\rho)$ is a nonnegative combination of the erasure operators $T_m(\rho) = \sum_{|S|=m} (\operatorname{Tr}_S \rho) \otimes I_S$, $m = 0,\dots,4$. The majorization conjecture of Song, Wang, Tomamichel and Fang (`arXiv:2609.37240`, stated there for $q \in [-1/3, 1]$ at $d = 2$, i.e. their $0 \le p \le 4/3$) would follow for $q \in [0,1]$ from the five sector statements $T_m(\rho) \prec T_m(|0000\rangle\langle 0000|)$.

| Sector | Status |
|---|---|
| $m = 0$, $m = 4$ | trivial ($T_0(\rho) = \rho$, $T_4(\rho) = I_{16}$) |
| $m = 3$ | short mixed-unitary argument (Corollary 3.2(3)) |
| **$m = 2$** | **new result (Theorem 3.1):** $T_2(\rho) \prec \operatorname{diag}(6, 3^4, 1^6, 0^5)$ for every four-qubit $\rho$ |
| $m = 1$ | **open**; equivalent to $\operatorname{Tr}((T_1(\rho) - I_{16})_+) \le 3$ (Conjecture 3.3) |

So the four-qubit conjecture is **not** claimed; it is reduced to the single scalar inequality for $T_1$. A spin-flip identity transfers every statement from $q \in [0,1]$ to $q \in [-1/3, 0)$, so the reduction covers the whole range in which the conjecture is stated.

Other content of the main manuscript:
- **Marginal operator inequalities (all $n$):** $T_1(\rho) \succeq \frac{n}{2}\rho$ (standard) and $(n-1)\operatorname{Tr}(\rho) I - T_{n-1}(\rho) + \rho \succeq 0$, plus three four-qubit spin-flip identities.
- **Decomposability threshold (conditional interpretation):** the Choi matrix of $\Phi = T_2 - T_1$ satisfies $t^* = 3/7$, with explicit primal operators and a PPT state $\sigma_{\mathrm{PPT}}$ attaining it. Whether $\Phi$ is a positive map is **open** (Conjecture 4.1). Only if it is positive is $\Phi$ an indecomposable positive map and $\sigma_{\mathrm{PPT}}$ bound entangled. Unconditionally: either $\Phi$ is not positive or $\sigma_{\mathrm{PPT}}$ is entangled.
- **Appendix A (supplementary):** the Fock-state case of Gagatsos's Wigner-negativity conjecture (`arXiv:2611.30969`), $\|W_{|n\rangle}\|_{L^1} < \mathcal{A}_{1/2}(|n\rangle)$ for all $n \ge 1$. This is an incremental complement to that paper, independent of the rest.

## Companion note: summary

- Exact majorization for $\Lambda^{\otimes n}$, $n \in \{2,3\}$, for unital qubit channels holds iff $s_2 = s_3$. It fails at $k = 2$ for every non-axisymmetric channel, including the entanglement-breaking $\Lambda_{(2/5,2/5,0)}$.
- Refutation of single-channel inductive majorization, including the opposite-sign pairs $\mathcal{D}_{q,2} \otimes \mathcal{D}_{-q,2}$; two-copy majorization for all same-sign pairs $\mathcal{D}_{q_1,d_1} \otimes \mathcal{D}_{q_2,d_2}$ ($q_1 q_2 \ge 0$).
- **Three qubits:** exact majorization for $\mathcal{D}_{q,2}^{\otimes 3}$, $q \in [0,1]$, follows from Song–Chen, *J. Math. Phys.* **67**, 112202 (2026), [doi:10.1063/5.0347174](https://doi.org/10.1063/5.0347174), Proposition 3 with uniform weights, combined with the $T_m$ reduction. Song–Chen do not state this consequence, and SWTF v2 still lists the case as open. The note records it as an explicit corollary, gives a short self-contained spin-flip proof, and extends it to $q \in [-1/3, 0)$. It also proves two five-qubit spin-flip identities.

---

## Verification

### Python (exact arithmetic)
```bash
pip install -r requirements.txt
python -I -B -W error certify_main.py
python -I -B -W error hi3_companion/certify_all_theorems.py
python -I -B -W error hi3_companion/certify_supplementary.py
```
- `certify_main.py` covers the main manuscript, using integers, `fractions.Fraction`, SymPy and 80-digit `mpmath.iv` intervals. It includes the vertex check for Case 2 of Theorem 3.1. Each part states in its docstring what it does and does not establish.
- `hi3_companion/certify_all_theorems.py` first runs exact certificates (SymPy and 60-digit intervals). After that it prints a separate block, **NUMERICAL SANITY CHECKS**: `float64` randomized tests that are not certificates and are not used in any proof.
- `hi3_companion/certify_supplementary.py` holds supplementary exact checks for the companion note. Its internal theorem labels are mapped to the paper in its docstring.

### Lean 4.36.0 (core library only, no Mathlib)
```bash
lean GC2_FourQubitMajorization.lean
lean hi3_companion/HI3_QuantumMajorization.lean
lean hi3_companion/HI3_DepolarizingMajorization.lean
```
The files contain no `sorry` and no `native_decide`. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

**Scope.** Lean checks the arithmetic side conditions listed in Table 1 of `paper.tex`, and nothing more. In detail:
- `GC2_FourQubitMajorization.lean` checks:
  - the three spin-flip identities for all $X \in M_{16}(\mathbb{Z}[i])$, with $T_1, T_2, T_3$ defined in the file;
  - the integer counting inequality of Case 1 of Theorem 3.1. Case 2 is not formalized;
  - the Bell-diagonal arithmetic for $t^* = 3/7$. The Choi eigenvalues (`jBell4`) and the single-pair partial-transpose table (`h1Bell`) are hard-coded inputs; their derivation from $T_1, T_2$ is done in `certify_main.py` only;
  - a one-line polynomial identity used in Appendix A.
- `hi3_companion/*.lean` check one linear operator identity (the three-qubit spin-flip identity on $M_8(\mathbb{Z}[i])$) and integer arithmetic for explicit witnesses.
- All spectral-theoretic steps are proved on paper and are not formalized. These include Weyl and Ky Fan inequalities, Schmidt decompositions, the Higuchi–Sudbery polygon inequality, concavity over the marginal polytope, and the marginal operator inequalities.

---

## Contents

- `paper.tex`: main manuscript.
- `certify_main.py`: exact certification script for the main manuscript.
- `GC2_FourQubitMajorization.lean`: Lean 4.36.0 checks of the side conditions in Table 1.
- `colab_4qubit_and_wigner_gpu.ipynb`: numerical (floating-point) evidence for the two open conjectures; not part of any proof.
- `hi3_companion/`: companion note (`paper.tex`), Lean files (`HI3_QuantumMajorization.lean`, `HI3_DepolarizingMajorization.lean`), Python checks (`certify_all_theorems.py`, `certify_supplementary.py`), and a numerical notebook (`depolarizing_majorization_colab.ipynb`).
- `.github/workflows/verify.yml`: CI that runs the Python checks and the Lean files with an axiom audit.
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `requirements.txt`, `.gitignore`: metadata.
