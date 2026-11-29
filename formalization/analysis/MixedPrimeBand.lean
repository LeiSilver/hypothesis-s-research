module

public import PrimeSpacing
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! First-derivative estimates for two shifted cofactor grids. -/

public section

open Finset MeasureTheory Set
open scoped Interval
namespace HypothesisS
private lemma increment_sq (v : ℝ → ℂ) (hv : MemLp v 2 volume) {a b : ℝ} (h : a≤b) :
    ‖∫ x in a..b, v x‖^2 ≤ (b-a) * ∫ x in a..b, ‖v x‖^2 := by
  rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
  let μ := volume.restrict (Ioc a b)
  have h1 : MemLp (fun _ : ℝ => (1:ℂ)) (ENNReal.ofReal 2) μ := memLp_const _
  have h2 : MemLp v (ENNReal.ofReal 2) μ := by simpa [μ] using hv.restrict (s:=Ioc a b)
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1 h2
  have aux : ‖∫ x, v x ∂μ‖ ≤ Real.sqrt (b-a) * Real.sqrt (∫ x, ‖v x‖^2 ∂μ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa [μ, Real.sqrt_eq_rpow, Real.volume_real_Ioc_of_le h, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h)] using hc
  calc
    _ ≤ (Real.sqrt (b-a) * Real.sqrt (∫ x, ‖v x‖^2 ∂μ))^2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr h), Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

/-- Sampling a one-dimensional energy test costs one grid spacing in the sum of squared increments. -/
theorem sampled_shift_energy (g v : ℝ → ℂ) (hv : MemLp v 2 volume)
    (hg : ∀ a b, a ≤ b → g b - g a = ∫ x in a..b, v x)
    (T : ℕ) (o s z : ℝ) (hz : 0≤z) (hzs : z≤s) :
    (∑ j ∈ range T, ‖g (o+j*s+z)-g (o+j*s)‖^2) ≤ s*(∫ x, ‖v x‖^2) := by
  have hs := hz.trans hzs
  let x (j : ℕ) := o+j*s
  have dx (j) : x (j+1)-x j = s := by dsimp [x]; push_cast; ring
  have inc (j) : x j ≤ x (j+1) := by linarith [dx j]
  have intg : Integrable (fun t => ‖v t‖^2) := hv.integrable_norm_pow (p:=2) (by decide)
  change (∑ j ∈ range T, ‖g (x j + z)-g (x j)‖^2) ≤ _
  calc
    _ ≤ ∑ j ∈ range T, s * ∫ t in x j..x (j+1), ‖v t‖^2 := by
      apply sum_le_sum; intro j _
      have hleft : x j ≤ x j+z := by linarith
      have hright : x j+z ≤ x (j+1) := by linarith [dx j]
      rw [hg _ _ hleft]
      refine (increment_sq v hv hleft).trans ?_
      rw [add_sub_cancel_left, intervalIntegral.integral_of_le hleft, intervalIntegral.integral_of_le (inc j)]
      apply mul_le_mul hzs _ (integral_nonneg fun _ => sq_nonneg _) hs
      exact setIntegral_mono_set intg.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hh => ⟨hh.1, hh.2.trans hright⟩)
    _ = s*(∫ t in x 0..x T, ‖v t‖^2) := by
      rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals]
      intro j _; exact intg.intervalIntegrable
    _ ≤ _ := by
      have h0 : x 0 ≤ x T := by dsimp [x]; simp; positivity
      rw [intervalIntegral.integral_of_le h0]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral intg (.of_forall fun _ => sq_nonneg _)) hs

#print axioms sampled_shift_energy
/-- The uncentered count on one shifted grid. Each prime selects one residue of the grid index. -/
noncomputable def markedPrimeRow (g : ℝ → ℂ) (P : Finset Nat.Primes) (w : Nat.Primes → ℂ)
    (r : (p : Nat.Primes) → ZMod p.val) (T : ℕ) (o s : ℝ) : ℂ :=
  ∑ j ∈ range T, g (o+j*s) * ∑ p ∈ P, w p * (if j%p.val=(r p).val then 1 else 0)

private noncomputable def rowMean (P : Finset Nat.Primes) (w : Nat.Primes → ℂ) : ℂ :=
  ∑ p ∈ P, w p * (p.val:ℂ)⁻¹

private lemma one_grid_error (g v : ℝ → ℂ) (hv : MemLp v 2 volume)
    (hg : ∀ a b, a ≤ b → g b-g a=∫ x in a..b, v x) (unit : (∫ x, ‖v x‖^2) ≤ 1)
    (P : Finset Nat.Primes) (w : Nat.Primes → ℂ) (r : (p : Nat.Primes) → ZMod p.val)
    (T Q : ℕ) (hQ : 0<Q) (hp : ∀ p ∈ P, p.val ≤ Q) (o s : ℝ) (hs : 0≤s)
    (ho : g o=0) (ht : g (o+T*s)=0) :
    ‖markedPrimeRow g P w r T o s - (∑ j ∈ range T, g (o+j*s))*rowMean P w‖ ≤
      Real.sqrt (s*(4*((max (6*T) (Q^2):ℕ):ℝ) * ∑ p ∈ P, ‖w p‖^2)) := by
  classical
  have hrow := prime_row_energy (fun j => g (o+j*s)) P w r T Q hQ hp (by simpa using ho) ht
  have hd := sampled_shift_energy g v hv hg T o s s hs le_rfl
  have delta : (∑ j ∈ range T, ‖g (o+((j+1:ℕ):ℝ)*s)-g (o+j*s)‖^2) ≤ s := by
    have id (j : ℕ) : o+((j+1:ℕ):ℝ)*s=o+j*s+s := by push_cast; ring
    simp_rw [id]
    exact hd.trans ((mul_le_mul_of_nonneg_left unit hs).trans_eq (mul_one _))
  apply Real.le_sqrt_of_sq_le
  have calcRow : markedPrimeRow g P w r T o s - (∑ j ∈ range T, g (o+j*s))*rowMean P w =
      ∑ j ∈ range T, g (o+j*s) * ∑ p ∈ P, w p *
        ((if j%p.val=(r p).val then 1 else 0)-(p.val:ℂ)⁻¹) := by
    unfold markedPrimeRow rowMean
    rw [Finset.sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro p _
    ring
  rw [calcRow]
  exact hrow.trans (mul_le_mul_of_nonneg_right delta (by positivity))

/-- An H¹ estimate for actual uncentered class counts with two different grid offsets. -/
theorem two_grid_prime_rows (g v : ℝ → ℂ) (hv : MemLp v 2 volume)
    (hg : ∀ a b, a ≤ b → g b-g a=∫ x in a..b, v x) (unit : (∫ x, ‖v x‖^2) ≤ 1)
    (P : Finset Nat.Primes) (w : Nat.Primes → ℂ)
    (r t : (p : Nat.Primes) → ZMod p.val) (T Q : ℕ) (hQ : 0<Q)
    (hp : ∀ p ∈ P, p.val ≤ Q) (o s z : ℝ) (hz : 0≤z) (hzs : z≤s)
    (ho : g o=0) (ho' : g (o+z)=0) (ht : g (o+T*s)=0) (ht' : g (o+z+T*s)=0) :
    ‖markedPrimeRow g P w r T (o+z) s - markedPrimeRow g P w t T o s‖ ≤
      2 * Real.sqrt (s*(4*((max (6*T) (Q^2):ℕ):ℝ) * ∑ p ∈ P, ‖w p‖^2)) +
        Real.sqrt (T*s) * ‖∑ p ∈ P, w p * (p.val:ℂ)⁻¹‖ := by
  classical
  have hs := hz.trans hzs
  have left := one_grid_error g v hv hg unit P w r T Q hQ hp (o+z) s hs ho' ht'
  have right := one_grid_error g v hv hg unit P w t T Q hQ hp o s hs ho ht
  let d j := g (o+z+(j:ℕ)*s) - g (o+j*s)
  have mass : ‖∑ j ∈ range T, d j‖ ≤ Real.sqrt (T*s) := by
    apply Real.le_sqrt_of_sq_le
    have hd := sampled_shift_energy g v hv hg T o s z hz hzs
    have normsum : (∑ j ∈ range T, ‖d j‖^2) ≤ s := by
      have eqn (j : ℕ) : o+z+j*s=o+j*s+z := by ring
      simp only [d, eqn]
      exact hd.trans ((mul_le_mul_of_nonneg_left unit hs).trans_eq (mul_one _))
    calc
      _ ≤ (∑ j ∈ range T, ‖d j‖)^2 := by gcongr; exact norm_sum_le _ _
      _ ≤ _ := (sq_sum_le_card_mul_sum_sq (s:=range T) (f:=fun j => ‖d j‖)).trans
        (by simpa only [card_range] using mul_le_mul_of_nonneg_left normsum (Nat.cast_nonneg (α:=ℝ) T))
  let m := rowMean P w
  let A := markedPrimeRow g P w r T (o+z) s
  let B := markedPrimeRow g P w t T o s
  let U := ∑ j ∈ range T, g (o+z+j*s)
  let V := ∑ j ∈ range T, g (o+j*s)
  have mid : ‖(U-V)*m‖ ≤ Real.sqrt (T*s)*‖m‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [U,V,d, sum_sub_distrib] using mass
  have sumid : A-B=(A-U*m)+(V*m-B)+(U-V)*m := by ring
  change ‖A-B‖ ≤ _
  rw [sumid]
  calc
    _ ≤ (‖A-U*m‖+‖V*m-B‖)+‖(U-V)*m‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [norm_sub_rev (V*m) B, two_mul]
      exact add_le_add (add_le_add left right) mid

#print axioms two_grid_prime_rows

/-- At W = N²X the squared frequency contribution is controlled by
max (6TsQ) (sQ³); only the second term grows with the sieve divisor. -/
private lemma variable_band_cost {n x z s t q c v m b : ℝ}
    (hn : 1 ≤ n) (hx : 1 ≤ x) (hz : 1 ≤ z) (hs : 0 ≤ s) (ht : t*s ≤ 3)
    (hsn : s ≤ z/(n*x)) (hq : 0 ≤ q) (hb : 1/2 ≤ b) (hqn : q ≤ n*x^b)
    (hc : 0 ≤ c) (hv : v ≤ q*c^2) (hm0 : 0 ≤ m) (hm : m ≤ q*c/Real.sqrt x) :
    2*Real.sqrt (s*(4*max (6*t) (q^2)*v)) + Real.sqrt (t*s)*m ≤
      20*c*n*Real.sqrt z*x^((3*b-1)/2) := by
  have np : 0 < n := by linarith
  have xp : 0 < x := by linarith
  have zp : 0 < z := by linarith
  have z1 : 1 ≤ Real.sqrt z := Real.one_le_sqrt.mpr hz
  have pwr : x^b ≤ x^(3*b-1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have sq : (x^((3*b-1)/2))^2 = x^(3*b-1) := by
    rw [← Real.rpow_mul_natCast xp.le]; congr 1; push_cast; ring
  have cube : (x^b)^3/x = x^(3*b-1) := by
    rw [← Real.rpow_mul_natCast xp.le, show x^(3*b-1) = x^(b*3-1) by ring_nf,
      Real.rpow_sub xp, Real.rpow_one]
    norm_num
  have small : s*(6*t)*q ≤ 18*(z*n^2*x^(3*b-1)) := calc
    _ = 6*(t*s)*q := by ring
    _ ≤ 6*3*(n*x^b) := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hq).trans
        (mul_le_mul_of_nonneg_left hqn (by norm_num))
    _ ≤ _ := by
      have n2 : n ≤ z*n^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg n), mul_nonneg (sub_nonneg.mpr hn) np.le]
      norm_num only [show (6:ℝ)*3=18 by norm_num]
      exact mul_le_mul_of_nonneg_left (mul_le_mul n2 pwr (by positivity) (by positivity)) (by norm_num)
  have large : s*q^2*q ≤ z*n^2*x^(3*b-1) := calc
    _ = s*q^3 := by ring
    _ ≤ (z/(n*x))*(n*x^b)^3 := by gcongr
    _ = z*n^2*((x^b)^3/x) := by field_simp
    _ = _ := by rw [cube]
  have maxbound : s*max (6*t) (q^2)*q ≤ 18*(z*n^2*x^(3*b-1)) := by
    rcases le_total (6*t) (q^2) with h | h
    · rw [max_eq_right h]
      linarith [show 0 ≤ z*n^2*x^(3*b-1) by positivity]
    · simpa only [max_eq_left h] using small
  have root : Real.sqrt (s*(4*max (6*t) (q^2)*v)) ≤ 9*c*n*Real.sqrt z*x^((3*b-1)/2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ s*(4*max (6*t) (q^2)*(q*c^2)) := by
        have hpos := (sq_nonneg q).trans (le_max_right (6*t) (q^2))
        gcongr
      _ = 4*c^2*(s*max (6*t) (q^2)*q) := by ring
      _ ≤ 4*c^2*(18*(z*n^2*x^(3*b-1))) := by gcongr
      _ ≤ _ := by
        simp only [mul_pow, sq, Real.sq_sqrt zp.le]
        nlinarith [show 0 ≤ c^2*n^2*z*x^(3*b-1) by positivity]
  have drift : q/Real.sqrt x ≤ n*Real.sqrt z*x^((3*b-1)/2) := calc
    _ ≤ (n*x^b)/Real.sqrt x := by gcongr
    _ = n*x^(b-1/2) := by rw [Real.sqrt_eq_rpow, Real.rpow_sub xp]; ring
    _ ≤ _ := by
      have hscale : n ≤ n*Real.sqrt z := by nlinarith [mul_nonneg np.le (sub_nonneg.mpr z1)]
      exact mul_le_mul hscale (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
        (by positivity) (by positivity)
  have root' : Real.sqrt (t*s) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have m' : m ≤ c*n*Real.sqrt z*x^((3*b-1)/2) := calc
    _ ≤ _ := hm
    _ = c*(q/Real.sqrt x) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left drift hc).trans_eq (by ring)
  linarith [mul_le_mul root' m' hm0 (by norm_num : (0:ℝ)≤2)]

@[expose] noncomputable def packetStride (N e : ℕ) (X : ℝ) : ℝ := (e:ℝ)/(N*X)
@[expose] noncomputable def packetSteps (N e : ℕ) (X : ℝ) : ℕ := ⌈2 / packetStride N e X⌉₊

/-- The grid estimate with its prime cutoff and individual divisor costs retained. -/
theorem weighted_grid_energy_band (N Q Z : ℕ) (X : ℝ) (hx : 1≤X) (hN : 2≤N) (hQ : 0<Q)
    (b : ℝ) (hb : 1/2≤b) (hq : (Q:ℝ)≤N*X^b) (hz : (Z:ℝ)≤N*X)
    (P : Finset Nat.Primes) (E : Finset ℕ) (hp : ∀ p ∈ P, Real.sqrt X≤p.val ∧ p.val≤Q)
    (he : ∀ e ∈ E, 0<e ∧ e≤Z)
    (g v : ℝ → ℂ) (hv : MemLp v 2 volume)
    (hg : ∀ a b, a≤b → g b-g a=∫ x in a..b, v x) (unit : (∫ x, ‖v x‖^2) ≤ 1)
    (gs : ∀ x, x≤1 ∨ 2≤x → g x=0)
    (w : ℕ → Nat.Primes → ℂ) (C : ℝ) (hC : 0≤C)
    (hw : ∀ e ∈ E, ∀ p ∈ P, ‖w e p‖ ≤ C)
    (r t : ℕ → (p : Nat.Primes) → ZMod p.val) (o z : ℕ → ℝ)
    (ho : ∀ e ∈ E, 0≤o e ∧ o e≤packetStride N e X ∧ 0≤z e ∧ z e≤packetStride N e X) :
    (∑ e ∈ E, ‖markedPrimeRow g P (w e) (r e) (packetSteps N e X) (z e) (packetStride N e X)
      - markedPrimeRow g P (w e) (t e) (packetSteps N e X) (o e) (packetStride N e X)‖) / ((N:ℝ)*Real.sqrt X)
      ≤ 20*C*(∑ e ∈ E, Real.sqrt e)*X^((3*b-2)/2) := by
  classical
  have n1 : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  have npos : (0:ℝ)<N := by linarith
  have xp : 0<X := by linarith
  have cardP : P.card ≤ Q := by
    have h := card_le_card_of_injOn (s:=P) (t:=Finset.Icc 1 Q) (fun p : Nat.Primes => p.val)
      (fun p h => mem_Icc.mpr ⟨p.property.pos,(hp p h).2⟩) (fun _ _ _ _ h => Subtype.ext h)
    simpa using h
  have single (e : ℕ) (ee : e∈E) :
      ‖markedPrimeRow g P (w e) (r e) (packetSteps N e X) (z e) (packetStride N e X) -
       markedPrimeRow g P (w e) (t e) (packetSteps N e X) (o e) (packetStride N e X)‖ ≤
       20*C*N*Real.sqrt e*X^((3*b-1)/2) := by
    let s := packetStride N e X
    let T := packetSteps N e X
    have e1 : (1:ℝ)≤e := by exact_mod_cast (he e ee).1
    have eb : (e:ℝ) ≤ Z := by exact_mod_cast (he e ee).2
    have sdef : s=(e:ℝ)/(N*X) := rfl
    have sp : 0<s := by rw [sdef]; positivity
    have s1 : s≤1 := (div_le_one (mul_pos npos xp)).mpr (eb.trans hz)
    have lo : 2≤(T:ℝ)*s := (div_le_iff₀ sp).mp (Nat.le_ceil (2/s))
    have T' : (T:ℝ)≤2/s+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hi : (T:ℝ)*s≤3 := by
      calc
        _ ≤ (2/s+1)*s := by gcongr
        _ = 2+s := by field_simp
        _ ≤ _ := by linarith
    have os : 0≤o e ∧ o e≤s ∧ 0≤z e ∧ z e≤s := ho e ee
    have ordered (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤s)
        (i k : (p : Nat.Primes) → ZMod p.val) :
        ‖markedPrimeRow g P (w e) i T b s - markedPrimeRow g P (w e) k T a s‖ ≤
        2*Real.sqrt (s*(4*((max (6*T) (Q^2):ℕ):ℝ)*∑ p ∈ P, ‖w e p‖^2)) +
          Real.sqrt (T*s)*‖∑ p ∈ P, w e p*(p.val:ℂ)⁻¹‖ := by
      have id : a+(b-a)=b := by ring
      simpa only [id] using two_grid_prime_rows g v hv hg unit P (w e) i k T Q hQ
        (fun p h => (hp p h).2) a s (b-a) (by linarith) (by linarith)
        (gs _ (.inl (by linarith))) (gs _ (.inl (by linarith)))
        (gs _ (.inr (by linarith))) (gs _ (.inr (by linarith)))
    have rows : ‖markedPrimeRow g P (w e) (r e) T (z e) s - markedPrimeRow g P (w e) (t e) T (o e) s‖ ≤
        2*Real.sqrt (s*(4*((max (6*T) (Q^2):ℕ):ℝ)*∑ p ∈ P, ‖w e p‖^2)) +
          Real.sqrt (T*s)*‖∑ p ∈ P, w e p*(p.val:ℂ)⁻¹‖ := by
      rcases le_total (o e) (z e) with h | h
      · exact ordered _ _ os.1 h os.2.2.2 _ _
      · rw [norm_sub_rev]
        exact ordered _ _ os.2.2.1 h os.2.1 _ _
    have ens : (∑ p ∈ P, ‖w e p‖^2) ≤ (Q:ℝ)*C^2 := by
      calc
        _ ≤ ∑ _p ∈ P, C^2 := by apply sum_le_sum; intro p hp; gcongr; exact hw e ee p hp
        _ = (P.card:ℝ)*C^2 := by simp
        _ ≤ _ := by gcongr
    have ms : ‖∑ p ∈ P, w e p * (p.val:ℂ)⁻¹‖ ≤ (Q:ℝ)*C/Real.sqrt X := by
      calc
        _ ≤ ∑ p ∈ P, ‖w e p * (p.val:ℂ)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ P, C/Real.sqrt X := by
          apply sum_le_sum; intro p h
          rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
          exact div_le_div₀ hC (hw e ee p h) (Real.sqrt_pos.mpr xp) (hp p h).1
        _ = (P.card:ℝ)*(C/Real.sqrt X) := by simp
        _ ≤ (Q:ℝ)*(C/Real.sqrt X) := by gcongr
        _ = _ := by ring
    have cst := variable_band_cost n1 hx e1 sp.le hi
      sdef.le (Nat.cast_nonneg (α:=ℝ) Q)
      hb hq hC ens (norm_nonneg _) ms
    push_cast at rows
    exact rows.trans cst
  have total := sum_le_sum single
  refine (div_le_div_of_nonneg_right total (by positivity)).trans_eq ?_
  have powers : X^((3*b-1)/2)/Real.sqrt X=X^((3*b-2)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub xp]; congr 1; ring
  rw [← powers]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  field_simp

#print axioms weighted_grid_energy_band

/-- The mixed prime band at height W=N²X. -/
theorem variable_height_energy_band (N Q Z : ℕ) (X : ℝ) (hx : 1≤X) (hN : 2≤N) (hQ : 0<Q)
    (hq : (Q:ℝ)≤N*X^((13:ℝ)/20)) (hz : (Z:ℝ)≤N*X)
    (P : Finset Nat.Primes) (E : Finset ℕ) (hp : ∀ p ∈ P, Real.sqrt X≤p.val ∧ p.val≤Q)
    (he : ∀ e ∈ E, 0<e ∧ e≤Z)
    (g v : ℝ → ℂ) (hv : MemLp v 2 volume)
    (hg : ∀ a b, a≤b → g b-g a=∫ x in a..b, v x) (unit : (∫ x, ‖v x‖^2) ≤ 1)
    (gs : ∀ x, x≤1 ∨ 2≤x → g x=0)
    (w : ℕ → Nat.Primes → ℂ) (C : ℝ) (hC : 0≤C)
    (hw : ∀ e ∈ E, ∀ p ∈ P, ‖w e p‖ ≤ C)
    (r t : ℕ → (p : Nat.Primes) → ZMod p.val) (o z : ℕ → ℝ)
    (ho : ∀ e ∈ E, 0≤o e ∧ o e≤packetStride N e X ∧ 0≤z e ∧ z e≤packetStride N e X) :
    (∑ e ∈ E, ‖markedPrimeRow g P (w e) (r e) (packetSteps N e X) (z e) (packetStride N e X)
      - markedPrimeRow g P (w e) (t e) (packetSteps N e X) (o e) (packetStride N e X)‖) / ((N:ℝ)*Real.sqrt X)
      ≤ 20*C*(Z:ℝ)*Real.sqrt Z*X^((-1:ℝ)/40) := by
  have bound := weighted_grid_energy_band N Q Z X hx hN hQ (13/20) (by norm_num) hq hz
    P E hp he g v hv hg unit gs w C hC hw r t o z ho
  have cardE : E.card ≤ Z := by
    simpa using Finset.card_le_card (show E ⊆ Finset.Icc 1 Z from fun e h => mem_Icc.mpr (he e h))
  have weight : (∑ e ∈ E, Real.sqrt e) ≤ (Z:ℝ)*Real.sqrt Z := calc
    _ ≤ ∑ _e ∈ E, Real.sqrt Z := by
      apply sum_le_sum; intro e h
      exact Real.sqrt_le_sqrt (by exact_mod_cast (he e h).2)
    _ = (E.card:ℝ)*Real.sqrt Z := by simp
    _ ≤ _ := by gcongr
  rw [show ((3*(13/20:ℝ)-2)/2)=(-1:ℝ)/40 by norm_num] at bound
  refine bound.trans ?_
  calc
    _ ≤ 20*C*((Z:ℝ)*Real.sqrt Z)*X^((-1:ℝ)/40) := by gcongr
    _ = _ := by ring

#print axioms variable_height_energy_band

noncomputable def fourthStride (N e : ℕ) : ℝ := (e:ℝ)/(N:ℝ)^3
noncomputable def fourthSteps (N e : ℕ) : ℕ := ⌈2 / fourthStride N e⌉₊

/-- The fourth-power packet bound for all first-derivative energy tests.
Each sieve index can use a different pair of shifted grids. -/
theorem fourth_power_energy_band (N Q Z : ℕ) (hN : 2≤N) (hQ : 0<Q)
    (hq : (Q:ℝ)≤(N:ℝ)^((23:ℝ)/10)) (hz : (Z:ℝ)≤(N:ℝ)^((1:ℝ)/100))
    (P : Finset Nat.Primes) (E : Finset ℕ) (hp : ∀ p ∈ P, N≤p.val ∧ p.val≤Q)
    (he : ∀ e ∈ E, 0<e ∧ e≤Z)
    (g v : ℝ → ℂ) (hv : MemLp v 2 volume)
    (hg : ∀ a b, a≤b → g b-g a=∫ x in a..b, v x) (unit : (∫ x, ‖v x‖^2) ≤ 1)
    (gs : ∀ x, x≤1 ∨ 2≤x → g x=0)
    (w : ℕ → Nat.Primes → ℂ) (C : ℝ) (hC : 0≤C)
    (hw : ∀ e ∈ E, ∀ p ∈ P, ‖w e p‖ ≤ C)
    (r t : ℕ → (p : Nat.Primes) → ZMod p.val) (o z : ℕ → ℝ)
    (ho : ∀ e ∈ E, 0≤o e ∧ 0≤z e ∧ o e+z e≤fourthStride N e) :
    ‖∑ e ∈ E, (markedPrimeRow g P (w e) (r e) (fourthSteps N e) (o e+z e) (fourthStride N e)
      - markedPrimeRow g P (w e) (t e) (fourthSteps N e) (o e) (fourthStride N e))‖ / (N:ℝ)^2
      ≤ 20*C*(N:ℝ)^((-7:ℝ)/200) := by
  have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have n1 : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  let X := (N:ℝ)^2
  have x1 : 1≤X := by dsimp [X]; nlinarith [sq_nonneg ((N:ℝ)-1)]
  have sx : Real.sqrt X=(N:ℝ) := Real.sqrt_sq np.le
  have span : (N:ℝ)*X = (N:ℝ)^3 := by dsimp [X]; ring
  have stride (e) : packetStride N e X = fourthStride N e := by
    simp only [packetStride, fourthStride, span]
  have steps (e) : packetSteps N e X = fourthSteps N e := by simp only [packetSteps, fourthSteps, stride]
  have ex (k : ℝ) : X^k=(N:ℝ)^((2:ℝ)*k) := by
    dsimp [X]; rw [← Real.rpow_natCast (N:ℝ) 2, ← Real.rpow_mul np.le]; norm_num
  have qbound : (Q:ℝ) ≤ N*X^((13:ℝ)/20) := by
    refine hq.trans_eq ?_
    rw [ex, show (N:ℝ)^((23:ℝ)/10) = (N:ℝ)^(1+2*((13:ℝ)/20)) by norm_num,
      Real.rpow_add np, Real.rpow_one]
  have zbound : (Z:ℝ) ≤ N*X := by
    rw [span, ← Real.rpow_natCast (N:ℝ) 3]
    exact hz.trans (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num))
  have res := variable_height_energy_band N Q Z X x1 hN hQ qbound zbound P E
    (fun p h => ⟨by rw [sx]; exact_mod_cast (hp p h).1, (hp p h).2⟩)
    he g v hv hg unit gs w C hC hw r t o (fun e => o e+z e) (by
      intro e h
      rw [stride]
      obtain ⟨h₁,h₂,h₃⟩ := ho e h
      exact ⟨h₁, by linarith, by linarith, h₃⟩)
  simp only [steps,stride,sx, ← sq] at res
  refine (div_le_div_of_nonneg_right (norm_sum_le E _) (by positivity)).trans (res.trans ?_)
  have hpow : (N:ℝ)^((1:ℝ)/100)*Real.sqrt ((N:ℝ)^((1:ℝ)/100))*X^((-1:ℝ)/40)
      = (N:ℝ)^((-7:ℝ)/200) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul np.le, ex, ← Real.rpow_add np, ← Real.rpow_add np]
    norm_num
  calc
    _ ≤ 20*C*(N:ℝ)^((1:ℝ)/100)*Real.sqrt ((N:ℝ)^((1:ℝ)/100))*X^((-1:ℝ)/40) := by gcongr
    _ = _ := by rw [← hpow]; ring

#print axioms fourth_power_energy_band

private lemma grid_mark_iff (p : Nat.Primes) (e N b j : ℕ)
    (he : ¬p.val ∣ e) (hn : ¬p.val ∣ N) :
    p.val ∣ e*(b+j*N) ↔ j%p.val = (-(b:ZMod p.val)*(N:ZMod p.val)⁻¹).val := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hN : (N:ZMod p.val) ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [p.property.dvd_mul, or_iff_right he, ← ZMod.natCast_eq_zero_iff,
    ← ZMod.val_natCast p.val j, (ZMod.val_injective p.val).eq_iff, ← div_eq_mul_inv,
    eq_div_iff hN]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- In a physical sieve row m=e(b+jN), the prime mark becomes one grid residue. -/
theorem packet_sieve_grid_identity (g : ℝ → ℂ) (P : Finset Nat.Primes) (w : Nat.Primes → ℂ)
    (N e b T : ℕ) (X : ℝ) (hN : 0<N) (hX : 0<X) (hp : ∀ p ∈ P, ¬p.val ∣ e ∧ ¬p.val ∣ N) :
    (∑ j ∈ range T, g ((e*(b+j*N):ℕ)/((N:ℝ)^2*X)) *
        ∑ p ∈ P, w p * (if p.val ∣ e*(b+j*N) then 1 else 0)) =
      markedPrimeRow g P w (fun p => -(b:ZMod p.val)*(N:ZMod p.val)⁻¹) T
        ((e*b:ℕ)/((N:ℝ)^2*X)) (packetStride N e X) := by
  unfold markedPrimeRow
  apply sum_congr rfl
  intro j _
  have n : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  have sample : ((e*(b+j*N):ℕ):ℝ)/((N:ℝ)^2*X) = ((e*b:ℕ):ℝ)/((N:ℝ)^2*X)+j*packetStride N e X := by
    unfold packetStride
    push_cast
    field_simp
  rw [sample]
  congr 1
  apply sum_congr rfl
  intro p h
  simp only [grid_mark_iff _ _ _ _ _ (hp p h).1 (hp p h).2]

#print axioms packet_sieve_grid_identity

theorem sieve_grid_identity (g : ℝ → ℂ) (P : Finset Nat.Primes) (w : Nat.Primes → ℂ)
    (N e b T : ℕ) (hN : 0<N) (hp : ∀ p ∈ P, ¬p.val ∣ e ∧ ¬p.val ∣ N) :
    (∑ j ∈ range T, g ((e*(b+j*N):ℕ)/(N:ℝ)^4) *
        ∑ p ∈ P, w p * (if p.val ∣ e*(b+j*N) then 1 else 0)) =
      markedPrimeRow g P w (fun p => -(b:ZMod p.val)*(N:ZMod p.val)⁻¹) T
        ((e*b:ℕ)/(N:ℝ)^4) (fourthStride N e) := by
  have n : 0<(N:ℝ) := by exact_mod_cast hN
  have res := packet_sieve_grid_identity g P w N e b T ((N:ℝ)^2) hN (by positivity) hp
  simpa only [packetStride, fourthStride, show (N:ℝ)^2*N^2=(N:ℝ)^4 by ring,
    show (N:ℝ)*N^2=(N:ℝ)^3 by ring] using res

#print axioms sieve_grid_identity

end HypothesisS
