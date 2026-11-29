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

private lemma band_cost {n s t q c v m : ℝ} (hn : 1≤n) (hs : 0≤s)
    (ht : t*s≤3) (hsn : s ≤ n^((1:ℝ)/100)/n^3) (htn : t≤3*n^3)
    (hq : 0≤q) (hqn : q≤n^((23:ℝ)/10)) (hc : 0≤c)
    (hv : v≤q*c^2) (hm0 : 0≤m) (hm : m≤q*c/n) :
    2*Real.sqrt (s*(4*max (6*t) (q^2)*v)) + Real.sqrt (t*s)*m ≤
      20*c*n^((391:ℝ)/200) := by
  have hn0 : 0<n := by linarith
  have n3 : n^3 ≤ n^((23:ℝ)/5) := by
    rw [← Real.rpow_natCast n 3]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have qq : q^2≤n^((23:ℝ)/5) := calc
    _ ≤ (n^((23:ℝ)/10))^2 := by gcongr
    _ = _ := by rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  have mx : max (6*t) (q^2) ≤ 18*n^((23:ℝ)/5) := by
    apply max_le
    · linarith
    · linarith [Real.rpow_nonneg hn0.le ((23:ℝ)/5)]
  have exponent : (n^((1:ℝ)/100)/n^3) * n^((23:ℝ)/5) * n^((23:ℝ)/10) =
      (n^((391:ℝ)/200))^2 := by
    rw [← Real.rpow_natCast n 3, ← Real.rpow_sub hn0, ← Real.rpow_add hn0,
      ← Real.rpow_add hn0, ← Real.rpow_mul_natCast hn0.le]
    norm_num
  have root : Real.sqrt (s*(4*max (6*t) (q^2)*v)) ≤ 9*c*n^((391:ℝ)/200) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (n^((1:ℝ)/100)/n^3)*(4*(18*n^((23:ℝ)/5))*(n^((23:ℝ)/10)*c^2)) := by
        have mpos : 0 ≤ max (6*t) (q^2) := (sq_nonneg q).trans (le_max_right _ _)
        calc
          _ ≤ s*(4*max (6*t) (q^2)*(q*c^2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) hs
          _ ≤ _ := by gcongr
      _ = 72*c^2*((n^((1:ℝ)/100)/n^3)*n^((23:ℝ)/5)*n^((23:ℝ)/10)) := by ring
      _ ≤ _ := by rw [exponent]; nlinarith [sq_nonneg (c*n^((391:ℝ)/200))]
  have root' : Real.sqrt (t*s) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr; constructor <;> linarith
  have div : q/n ≤ n^((391:ℝ)/200) := by
    calc
      _ ≤ n^((23:ℝ)/10)/n := by gcongr
      _ = n^((23:ℝ)/10-1) := by rw [Real.rpow_sub hn0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have m' : m ≤ c*n^((391:ℝ)/200) := by
    calc
      _ ≤ _ := hm
      _ = c*(q/n) := by ring
      _ ≤ _ := by gcongr
  linarith [mul_le_mul root' m' hm0 (by norm_num : (0:ℝ)≤2)]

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
  classical
  have n1 : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  have npos : (0:ℝ)<N := by linarith
  have cardP : P.card ≤ Q := by
    have h := card_le_card_of_injOn (s:=P) (t:=Finset.Icc 1 Q) (fun p : Nat.Primes => p.val)
      (fun p h => mem_Icc.mpr ⟨p.property.pos,(hp p h).2⟩) (fun _ _ _ _ h => Subtype.ext h)
    simpa using h
  have cardE : E.card ≤ Z := by
    simpa using Finset.card_le_card (show E ⊆ Finset.Icc 1 Z from fun e h => mem_Icc.mpr (he e h))
  have single (e : ℕ) (ee : e∈E) :
      ‖markedPrimeRow g P (w e) (r e) (fourthSteps N e) (o e+z e) (fourthStride N e) -
       markedPrimeRow g P (w e) (t e) (fourthSteps N e) (o e) (fourthStride N e)‖ ≤
       20*C*(N:ℝ)^((391:ℝ)/200) := by
    let s := fourthStride N e
    let T := fourthSteps N e
    have e1 : (1:ℝ)≤e := by exact_mod_cast (he e ee).1
    have eb : (e:ℝ) ≤ (N:ℝ)^((1:ℝ)/100) :=
      (by exact_mod_cast (he e ee).2 : (e:ℝ)≤Z).trans hz
    have sdef : s=(e:ℝ)/(N:ℝ)^3 := rfl
    have sp : 0<s := by rw [sdef]; positivity
    have s1 : s≤1 := by
      apply (div_le_one (by positivity : 0<(N:ℝ)^3)).mpr
      refine eb.trans ?_
      rw [← Real.rpow_natCast (N:ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
    have lo : 2≤(T:ℝ)*s := (div_le_iff₀ sp).mp (Nat.le_ceil (2/s))
    have T' : (T:ℝ)≤2/s+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hi : (T:ℝ)*s≤3 := by
      calc
        _ ≤ (2/s+1)*s := by gcongr
        _ = 2+s := by field_simp
        _ ≤ _ := by linarith
    have coarse : (T:ℝ)≤3*(N:ℝ)^3 := by
      have h := hi
      rw [sdef, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (sub_nonneg.mpr e1)]
    have os : 0≤o e ∧ 0≤z e ∧ o e+z e≤s := ho e ee
    have rows := two_grid_prime_rows g v hv hg unit P (w e) (r e) (t e) T Q hQ
      (fun p h => (hp p h).2) (o e) s (z e) os.2.1 (by linarith [os.1,os.2.2])
      (gs _ (.inl (by linarith [os.2.1,os.2.2]))) (gs _ (.inl (by linarith [os.2.2])))
      (gs _ (.inr (by linarith [os.1]))) (gs _ (.inr (by linarith [os.1,os.2.1])))
    have ens : (∑ p ∈ P, ‖w e p‖^2) ≤ (Q:ℝ)*C^2 := by
      calc
        _ ≤ ∑ _p ∈ P, C^2 := by apply sum_le_sum; intro p hp; gcongr; exact hw e ee p hp
        _ = (P.card:ℝ)*C^2 := by simp
        _ ≤ _ := by gcongr
    have ms : ‖∑ p ∈ P, w e p * (p.val:ℂ)⁻¹‖ ≤ (Q:ℝ)*C/N := by
      calc
        _ ≤ ∑ p ∈ P, ‖w e p * (p.val:ℂ)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ P, C/(N:ℝ) := by
          apply sum_le_sum; intro p h
          rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
          exact div_le_div₀ hC (hw e ee p h) npos (by exact_mod_cast (hp p h).1)
        _ = (P.card:ℝ)*(C/N) := by simp
        _ ≤ (Q:ℝ)*(C/N) := by gcongr
        _ = _ := by ring
    have cst := band_cost n1 sp.le hi (show s≤_ from div_le_div_of_nonneg_right eb (by positivity)) coarse
      (Nat.cast_nonneg (α:=ℝ) Q) hq hC ens (norm_nonneg _) ms
    push_cast at rows
    exact rows.trans cst
  have total : _ := (norm_sum_le E _).trans (sum_le_sum single)
  simp only [sum_const, nsmul_eq_mul] at total
  have econ : (E.card:ℝ)≤(N:ℝ)^((1:ℝ)/100) :=
    (by exact_mod_cast cardE : (E.card:ℝ)≤Z).trans hz
  refine (div_le_div_of_nonneg_right total (by positivity)).trans ?_
  calc
    _ ≤ (N:ℝ)^((1:ℝ)/100)*(20*C*(N:ℝ)^((391:ℝ)/200))/(N:ℝ)^2 := by gcongr
    _ = 20*C*((N:ℝ)^((1:ℝ)/100)*(N:ℝ)^((391:ℝ)/200)/(N:ℝ)^2) := by ring
    _ = _ := by
      rw [← Real.rpow_add npos, ← Real.rpow_natCast (N:ℝ) 2, ← Real.rpow_sub npos]
      norm_num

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
theorem sieve_grid_identity (g : ℝ → ℂ) (P : Finset Nat.Primes) (w : Nat.Primes → ℂ)
    (N e b T : ℕ) (hN : 0<N) (hp : ∀ p ∈ P, ¬p.val ∣ e ∧ ¬p.val ∣ N) :
    (∑ j ∈ range T, g ((e*(b+j*N):ℕ)/(N:ℝ)^4) *
        ∑ p ∈ P, w p * (if p.val ∣ e*(b+j*N) then 1 else 0)) =
      markedPrimeRow g P w (fun p => -(b:ZMod p.val)*(N:ZMod p.val)⁻¹) T
        ((e*b:ℕ)/(N:ℝ)^4) (fourthStride N e) := by
  unfold markedPrimeRow
  apply sum_congr rfl
  intro j _
  have n : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  have sample : ((e*(b+j*N):ℕ):ℝ)/(N:ℝ)^4 = ((e*b:ℕ):ℝ)/(N:ℝ)^4+j*fourthStride N e := by
    unfold fourthStride
    push_cast
    field_simp
  rw [sample]
  congr 1
  apply sum_congr rfl
  intro p h
  simp only [grid_mark_iff _ _ _ _ _ (hp p h).1 (hp p h).2]

#print axioms sieve_grid_identity

end HypothesisS
