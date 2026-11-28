# Li–Liu spectral Hypothesis S

**The full norm limit remains open.** The manuscript uses Dirichlet GRH and asks whether $\|T_N\|/\mathfrak S(N)\to0$ through all even $N$, uniformly over unit tests whose supports may depend on $N$. The rate in Li and Liu's original formulation is discussed after equation (1.1).

[Read the paper](output/pdf/hypothesis_s_paper.pdf) · [中文证明审查](docs/PROOF-AUDIT.zh.md) · [Detailed results and checkpoints](docs/RESULTS.md)

## Where the proof stands

| Question | What the manuscript establishes | What is still needed |
| --- | --- | --- |
| Unrestricted operator, every even modulus | Theorem 12.2 gives an equivalence with two limits. One is the ordinary-prime form norm $P_N(A)$ above $A=(\log N)^2(\log\log N)^4$. The other is $j_k$, the square root of the largest eigenvalue of a matrix of signed progression sums. | Both quantities must tend to zero through all even moduli. The prime inputs can extend arbitrarily far above $A$. |
| Fixed window, every even modulus | Theorem 3.2 isolates the sum and difference lines. Theorems 12.23 and 12.28 reduce the long-divisor contribution. Theorem 12.45 identifies a positive prime-pair count and its reference integral. Corollary 12.47 gives a bounded-factor version at fixed precision. | Bound the centered count on the remaining moduli. The existence of a Goldbach pair controls only one aspect of the reflection line. |
| Growing windows, averaged over moduli | Theorem 11.6 bounds the sum of squared window norms for even moduli in a dyadic interval. Theorem 12.46 gives a pointwise comparison to a restricted count for logarithmically growing windows in its stated range. | The mean-square bound allows exceptions. The comparison still requires a bound for the count, and the unrestricted criterion also includes larger supports. |

A concrete consequence of S is equation (3.6) of Theorem 3.2. For each fixed $0<a<b$, the count of prime pairs $(p,p+N)$ with $aN<p<bN$ must be asymptotic to $(b-a)N\mathfrak S(N)/(\log N)^2$ through **all** even $N$.

## Checking the evidence

- To read the proof in source order, open the [LaTeX entry point](output/pdf/hypothesis_s_paper.tex). Section 12 is split into the [full-norm criterion](output/pdf/sections/12-full-norm-criterion.tex), [long-divisor reductions](output/pdf/sections/12-divisor-reductions.tex) and [cofactor counts](output/pdf/sections/12-cofactor-counts.tex). Build the full checkout from the repository root with `latexmk -pdf -cd output/pdf/hypothesis_s_paper.tex`.
- The [Lean index](formalization/README.md) maps the standalone modules to the manuscript and explains their hypotheses. With Elan and Python 3 installed, run `python formalization/check.py`. The local development checks finite identities and inequalities. The analytic norm estimates are in the paper.
- Sections 4–6 give numerical certificates. To replay the rational witness at $N=32762$, run `python hypothesis_s_witness.py --weight-file hypothesis_s_witness_32762.json` from the repository root. The lower bound is $0.2485744893$ in the original normalization. The paper's reproducibility section lists the other certificate commands.
- Global Dirichlet GRH is an external input. Its independent verification record is separate from the files in this repository. [GRH verification](https://math.mit.edu/~drew/grh/)

| Reproduction task | Entry points |
| --- | --- |
| Interval certificates for restricted norms | [Balanced window](hypothesis_s_balanced_certificate.py) · [Separated windows](hypothesis_s_critical_certificate.py) |
| Rational lower bound for the full norm | [Witness evaluator](hypothesis_s_witness.py) · [Fixed rational data](hypothesis_s_witness_32762.json) |
| Finite identities used in the arithmetic reductions | [Fixed-test checks](hypothesis_s_single_test_check.py) · [Moving-root checks](hypothesis_s_moving_root_check.py) |
| Numerical exploration | [Compression](hypothesis_s_compression.py) · [Boundary](hypothesis_s_boundary.py) · [Critical windows](hypothesis_s_critical.py) · [Low and high inputs](hypothesis_s_low_high.py) |
