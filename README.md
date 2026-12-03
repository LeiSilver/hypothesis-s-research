# Li–Liu spectral Hypothesis S

**The full norm limit remains open.** The manuscript uses Dirichlet GRH and asks whether $\|T_N\|/\mathfrak S(N)\to0$ through all even $N$, uniformly over unit tests whose supports may depend on $N$. The rate in Li and Liu's original formulation is discussed after equation (1.1).

[Read the paper](output/pdf/hypothesis_s_paper.pdf) · [中文证明审查](docs/PROOF-AUDIT.zh.md)

## Where the proof stands

| Question | What the manuscript establishes | What is still needed |
| --- | --- | --- |
| Unrestricted operator, every even modulus | Theorem 12.2 reduces the limit to the ordinary-prime form norm $P_N(A)$ and the mixed norm $j_k$, where $A=(\log N)^2(\log\log N)^4$. Theorem 12.50 expresses the mixed test through differences of counts of composites with one large prime. | Prove both limits through all even moduli, allowing prime inputs arbitrarily far above $A$. |
| Fixed window, every even modulus | Theorem 3.2 isolates the sum and difference lines. Theorems 12.23 and 12.28 reduce the long-divisor contribution. Theorem 12.45 and Corollaries 12.46–12.47 give a centered positive count. Theorem 12.48 cancels the short prime marks and leaves a signed sum with both factors above $N^{1/4-o(1)}$. | Bound the remaining signed sum, or the centered positive count, through every even modulus. The existence of a Goldbach pair controls only one aspect of the reflection line. |
| Growing windows, averaged over moduli | Theorem 11.6 bounds the sum of squared window norms for even moduli in a dyadic interval. Corollary 12.46 gives a pointwise comparison to a restricted count for logarithmically growing windows in its stated range. | The mean-square bound allows exceptions. The comparison still requires a bound for the count, and the unrestricted criterion also includes larger supports. |

For $N^{1.999}\le W\le N^{2.001}$, Propositions 12.72–12.73 replace the critical packet norms by variances of one table of products $pt$, screened up to $Y=\lfloor2A\rfloor$ and weighted by $\log p$. For all admissible Möbius cutoffs and coefficients $|c_{j,n}|\le1$, the sum of the norm errors is at most $C N^{-0.00011}+352/(\log N)^4$. [Screened table and proof](output/pdf/hypothesis_s_paper.pdf#page=208)

Propositions 12.75–12.78 reduce the signed critical form to coprime cofactor pairs and bound the absolute mass of the growing band $|t-s|\le\lfloor N^{1/12500}\rfloor$. With the height-dependent cutoff $T(W)$, each surviving right prime is below $2N^2/r^{32}$, where $r=N^{1/100000}$. [Cofactor reductions](output/pdf/hypothesis_s_paper.pdf#page=211)

Proposition 12.79 twists each prime mark by $e_N(\ell b p)$. At every sufficiently large even modulus, the sum of critical packet norms has mean square $O(r^{-24})$ over $\ell\bmod N$, with the energy supremum taken separately at each twist. At $\ell=0$ the summed error relative to the original critical norms is $O(r^{-14})$. Controlling this particular twist at every modulus is open. [Paper, pp. 215–216](output/pdf/hypothesis_s_paper.pdf#page=215) · [Lean proof](formalization/analysis/AdditiveTwistPacket.lean)

A concrete consequence of S is equation (3.6) of Theorem 3.2. For each fixed $0<a<b$, the count of prime pairs $(p,p+N)$ with $aN<p<bN$ must be asymptotic to $(b-a)N\mathfrak S(N)/(\log N)^2$ through **all** even $N$.

## Checking the evidence

- To read the proof in source order, open the [LaTeX entry point](output/pdf/hypothesis_s_paper.tex). Section 12 is split into the [full-norm criterion](output/pdf/sections/12-full-norm-criterion.tex), [long-divisor reductions](output/pdf/sections/12-divisor-reductions.tex) and [cofactor counts](output/pdf/sections/12-cofactor-counts.tex). Build the full checkout from the repository root with `latexmk -pdf -cd output/pdf/hypothesis_s_paper.tex`.
- The [Lean index](formalization/README.md) maps the formalized statements to their proofs and gives the check command. The [external Dirichlet GRH verification](https://math.mit.edu/~drew/grh/) has a separate record.
- The paper's reproducibility section lists the commands for the numerical certificates in Sections 4–6.

| Reproduction task | Entry points |
| --- | --- |
| Interval certificates for restricted norms | [Balanced window](hypothesis_s_balanced_certificate.py) · [Separated windows](hypothesis_s_critical_certificate.py) |
| Rational lower bound for the full norm | [Witness evaluator](hypothesis_s_witness.py) · [Fixed rational data](hypothesis_s_witness_32762.json) |
| Finite identities used in the arithmetic reductions | [Fixed-test checks](hypothesis_s_single_test_check.py) · [Moving-root checks](hypothesis_s_moving_root_check.py) |
| Numerical exploration | [Compression](hypothesis_s_compression.py) · [Boundary](hypothesis_s_boundary.py) · [Critical windows](hypothesis_s_critical.py) · [Low and high inputs](hypothesis_s_low_high.py) |
