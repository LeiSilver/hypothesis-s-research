# Li–Liu spectral Hypothesis S

**The full norm limit remains open.** The manuscript uses Dirichlet GRH and asks whether $\|T_N\|/\mathfrak S(N)\to0$ through all even $N$, uniformly over unit tests whose supports may depend on $N$. The rate in Li and Liu's original formulation is discussed after equation (1.1).

[Read the paper](output/pdf/hypothesis_s_paper.pdf) · [中文证明审查](docs/PROOF-AUDIT.zh.md)

## Where the proof stands

| Question | What the manuscript establishes | What is still needed |
| --- | --- | --- |
| Unrestricted operator, every even modulus | Theorem 12.2 reduces the limit to the ordinary-prime form norm $P_N(A)$ and the mixed norm $j_k$, where $A=(\log N)^2(\log\log N)^4$. Theorem 12.50 expresses the mixed test through differences of counts of composites with one large prime. | Prove both limits through all even moduli, allowing prime inputs arbitrarily far above $A$. |
| Fixed window, every even modulus | Theorem 3.2 isolates the sum and difference lines. Theorems 12.23 and 12.28 reduce the long-divisor contribution. Theorem 12.45 and Corollaries 12.46–12.47 give a centered positive count. Theorem 12.48 cancels the short prime marks and leaves a signed sum with both factors above $N^{1/4-o(1)}$. | Bound the remaining signed sum, or the centered positive count, through every even modulus. The existence of a Goldbach pair controls only one aspect of the reflection line. |
| Growing windows, averaged over moduli | Theorem 11.6 bounds the sum of squared window norms for even moduli in a dyadic interval. Corollary 12.46 gives a pointwise comparison to a restricted count for logarithmically growing windows in its stated range. | The mean-square bound allows exceptions. The comparison still requires a bound for the count, and the unrestricted criterion also includes larger supports. |

In the critical window $N^{1.999}\le W\le N^{2.001}$, Proposition 12.80 replaces the ordinary prime mark by a Vaughan sum over $m=vb$ with cofactor $t$. Proposition 12.81 discards products $tvb$ divisible by a proper prime power above $r^{118}$, where $r=N^{1/100000}$. On every remaining nonzero term, $b>r^{118}$ is prime and coprime to $tv$. The total error relative to the original norms is $O(r^{-3})$ over all critical heights at each sufficiently large even modulus. Cancellation in this signed sum remains open. [Proof, pp. 216–217](output/pdf/hypothesis_s_paper.pdf#page=216) · [Lean proof](formalization/analysis/LongProductPowers.lean)

Propositions 12.82–12.85 prove cancellation at zero twist on $2N^{1.002}<p\le 2N^{1.064}$. Moving the lower prime cutoff anywhere in this interval costs $O(N^{-0.00046})$ in total norm error over the critical heights. Proposition 12.85 treats part of the short Vaughan convolution as a bilinear sum. Beyond $2N^{1.064}$ every remaining cofactor is below $N^{0.937}$. Corollary 12.86 gives an exact criterion for two dilated prime frequencies to coincide in this tail. Cancellation of the tail at zero twist remains open. [Proof, pp. 220–221](output/pdf/hypothesis_s_paper.pdf#page=220) · [Inverse sums](formalization/analysis/PrimeInverse.lean) · [Norm comparison and frequencies](formalization/analysis/WidePrimeBand.lean)

Proposition 12.87 lets us change both the prime cutoff and the Möbius weight at the same total cost $O(N^{-0.00046})$. Taking the prime cutoff $2N^{1.046}$ and the cofactor cutoff $N^{0.004}$ leaves only $2N^{1.046}<p<2N^{1.997}$ and $N^{0.004}<t<N^{0.955}$. The new weight is $U_{N^{0.004}}(t)$ throughout this range. The larger prime cutoff in Proposition 12.85 applies with the smaller cofactor cutoff. [Proof, pp. 221–223](output/pdf/hypothesis_s_paper.pdf#page=221) · [Divisor estimates](formalization/analysis/SharedMarkCancellation.lean) · [Both cutoffs](formalization/analysis/WidePrimeBand.lean)

Proposition 12.88 and Corollary 12.89 remove frequency coincidences from the ordered pair sum at zero twist. For $X=N^{1/1000}$, all pairs with $dp\equiv eq\bmod N$ for some $1\le d,e\le X$ can be excluded at once. The total norm error over the critical heights is $O(N^{-0.00045})$. One can also exclude offsets up to $K$ for dilations up to $L$ when $L^2(2K+1)\le X^2$. Cancellation among the surviving pairs remains open. [Proof, pp. 223–224](output/pdf/hypothesis_s_paper.pdf#page=223) · [Lean proof](formalization/analysis/FrequencyExclusion.lean)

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
