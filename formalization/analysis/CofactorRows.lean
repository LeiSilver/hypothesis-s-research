module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Bounds for differences of scaled cofactor sums in two residue classes. -/

public section

open Finset

namespace HypothesisS

private def diff (f : ℕ → ℂ) (r : ℕ) : ℂ := f (r + 1) - f r

private lemma telescope (f : ℕ → ℂ) (r n : ℕ) :
    ∑ j ∈ range n, diff f (r + j) = f (r + n) - f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [diff, Nat.add_succ]
    abel

private lemma walk (f : ℕ → ℂ) {M : ℝ} (hf : ∀ x, ‖diff f x‖ ≤ M) (x h : ℕ) :
    ‖f (x + h) - f x‖ ≤ h * M := by
  rw [← telescope]
  calc
    _ ≤ ∑ j ∈ range h, ‖diff f (x + j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range h, M := sum_le_sum fun i _ => hf (x+i)
    _ = _ := by simp

private lemma span (s : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ x, ‖diff s x‖ ≤ M) {N x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) :
    ‖s x - s y‖ ≤ N*M := by
  rcases le_total x y with h | h
  · rw [norm_sub_rev]
    have h' := walk s bound x (y-x)
    rw [Nat.add_sub_of_le h] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le y x).trans hy) hM)
  · have h' := walk s bound y (x-y)
    rw [Nat.add_sub_of_le h] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le x y).trans hx) hM)

private lemma closed_walk (s : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hs : s N = s 0) {M : ℝ} (hM : 0 ≤ M) (h2 : ∀ r, ‖diff (diff s) r‖ ≤ M)
    (r h : ℕ) (hEnd : r+h ≤ N) :
    ‖s (r+h) - s r‖ ≤ h * (N*M) := by
  have hz := telescope s 0 N
  simp only [zero_add, hs, sub_self] at hz
  have one (x : ℕ) (hx : x ≤ N) : ‖diff s x‖ ≤ N*M := by
    have ident : (N : ℂ) * diff s x =
        ∑ j ∈ range N, (diff s x - diff s j) := by
      rw [sum_sub_distrib, hz]
      simp
    have bound : (N:ℝ) * ‖diff s x‖ ≤ (N:ℝ) * (N*M) := by
      calc
        _ = ‖(N:ℂ) * diff s x‖ := by simp
        _ = _ := congrArg norm ident
        _ ≤ ∑ j ∈ range N, ‖diff s x - diff s j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ range N, ((N:ℝ)*M) := by
          apply sum_le_sum
          intro j hj
          exact span (diff s) hM h2 hx (mem_range.mp hj).le
        _ = _ := by simp
    exact (mul_le_mul_iff_right₀ (by exact_mod_cast hN : (0:ℝ)<N)).mp bound
  rw [← telescope]
  calc
    _ ≤ ∑ j ∈ range h, ‖diff s (r+j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range h, ((N:ℝ)*M) := by
      apply sum_le_sum
      intro j hj
      exact one (r+j) (by have := mem_range.mp hj; omega)
    _ = _ := by simp

def cofactorRow (f : ℕ → ℂ) (N K r : ℕ) : ℂ :=
  ∑ j ∈ range K, f (r+j*N)

/-- A row sums a sampled weight in one residue class over K full periods.
The second difference is taken on the samples before they are grouped. -/
theorem cofactor_row_second_difference (f : ℕ → ℂ) (N K r h : ℕ) (hN : 0<N)
    (hEnd : r+h ≤ N) (ends : f (K*N) = f 0) (M : ℝ) (hM : 0 ≤ M)
    (h2 : ∀ x, ‖(f (x+2) - f (x+1)) - (f (x+1)-f x)‖ ≤ M) :
    ‖cofactorRow f N K (r+h) - cofactorRow f N K r‖ ≤ h * (N * (K*M)) := by
  apply closed_walk _ hN _ (by positivity : 0 ≤ (K:ℝ)*M) _ r h hEnd
  · have ht := telescope (fun j => f (j*N)) 0 K
    simp only [zero_add, zero_mul, ends, sub_self, diff, Nat.add_mul, one_mul] at ht
    apply sub_eq_zero.mp
    simpa only [cofactorRow, ← sum_sub_distrib, zero_add, Nat.add_comm N (_ * N)] using ht
  · intro x
    dsimp [diff, cofactorRow]
    simp only [← sum_sub_distrib]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range K, M := by
        apply sum_le_sum
        intro j _
        have a : x+1+j*N = (x+j*N)+1 := by omega
        have b : x+1+1+j*N = (x+j*N)+2 := by omega
        simpa only [a, b] using h2 (x+j*N)
      _ = _ := by simp

private lemma step_bound (g g' : ℝ → ℂ) (M : ℝ)
    (hg : ∀ y, HasDerivAt g (g' y) y) (hb : ∀ y, ‖g' y‖ ≤ M)
    (y t : ℝ) (ht : 0 ≤ t) : ‖g (y+t) - g y‖ ≤ M*t := by
  have H := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hg x).hasDerivWithinAt) (fun x _ => hb x)
    (Set.mem_univ y) (Set.mem_univ (y+t))
  simpa [Real.norm_eq_abs, abs_of_nonneg ht] using H

/-- Comparing two cofactor progressions for a scaled complex weight.
Matching endpoint values remove the boundary term. -/
theorem cofactor_row_curvature (g g' g'' : ℝ → ℂ) (M t : ℝ)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hg : ∀ y, HasDerivAt g (g' y) y)
    (hg' : ∀ y, HasDerivAt g' (g'' y) y) (hb : ∀ y, ‖g'' y‖ ≤ M)
    (N K r h : ℕ) (hN : 0 < N) (hEnd : r+h ≤ N)
    (ends : g ((K:ℝ)*N*t) = g 0) :
    ‖cofactorRow (fun a => g (a*t)) N K (r+h) -
        cofactorRow (fun a => g (a*t)) N K r‖ ≤ h*(N*(K*(M*t*t))) := by
  apply cofactor_row_second_difference _ N K r h hN hEnd (by simpa using ends)
    (M*t*t) (by positivity)
  intro x
  have hh (y : ℝ) :
      HasDerivAt (fun v => g (v+t) - g v) (g' (y+t) - g' y) y := by
    have shifted : HasDerivAt (fun v => g (v+t)) (g' (y+t)) y := by
      simpa [Function.comp_def] using (hg (y+t)).scomp y ((hasDerivAt_id y).add_const t)
    exact shifted.sub (hg y)
  have H := step_bound _ _ (M*t) hh (fun y => step_bound g' g'' M hg' hb y t ht)
    ((x:ℝ)*t) t ht
  have a : ((x+1:ℕ):ℝ)*t = (x:ℝ)*t+t := by push_cast; ring
  have b : ((x+2:ℕ):ℝ)*t = (x:ℝ)*t+t+t := by push_cast; ring
  simpa only [a, b] using H

#print axioms cofactor_row_curvature
#print axioms cofactor_row_second_difference

noncomputable def packetRow (g : ℝ → ℂ) (N : ℕ) (W : ℝ) (k r : ℕ) : ℂ :=
  cofactorRow (fun a => g (a * ((k:ℝ)/W))) N ⌈2 * W / (N*k)⌉₊ r

private lemma packet_bound (g g' g'' : ℝ → ℂ) {N k : ℕ} {M W : ℝ}
    (hN : 0 < N) (hk : 0 < k) (hW : 0 < W) (hsize : (N:ℝ)*k ≤ W)
    (hg₀ : g 0 = 0) (hg₂ : ∀ x ≥ (2:ℝ), g x = 0)
    (hM : 0 ≤ M) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x) (hb : ∀ x, ‖g'' x‖ ≤ M)
    {r s : ℕ} (hr : r < N) (hs : s < N) :
    ‖packetRow g N W k r - packetRow g N W k s‖ ≤ (3*N*M/W)*k := by
  let K : ℕ := ⌈2*W/((N:ℝ)*k)⌉₊
  have npos : (0:ℝ)<N := by exact_mod_cast hN
  have kpos : (0:ℝ)<k := by exact_mod_cast hk
  have prodpos := mul_pos npos kpos
  have lo : 2*W ≤ (K:ℝ)*((N:ℝ)*k) := by
    exact (div_le_iff₀ prodpos).mp (Nat.le_ceil _)
  have hi : (K:ℝ)*((N:ℝ)*k) ≤ 3*W := by
    have aux : (K:ℝ) ≤ (2*W + (N:ℝ)*k) / ((N:ℝ)*k) := by
      calc
        _ ≤ 2*W/((N:ℝ)*k)+1 := (Nat.ceil_lt_add_one (by positivity)).le
        _ = _ := by field_simp
    linarith [(le_div_iff₀ prodpos).mp aux]
  have ends : g ((K:ℝ)*N*((k:ℝ)/W)) = g 0 := by
    rw [hg₀, hg₂]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hW).mpr (by linarith only [lo, mul_assoc (K:ℝ) N (k:ℝ)])
  have ordered (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
      ‖packetRow g N W k j - packetRow g N W k i‖ ≤ (3*N*M/W)*k := by
    have h := cofactor_row_curvature g g' g'' M ((k:ℝ)/W) hM (by positivity)
      hg hg' hb N K i (j-i) hN (by omega) ends
    rw [Nat.add_sub_of_le hij] at h
    refine h.trans ?_
    have hj' : ((j-i:ℕ):ℝ) ≤ N := by exact_mod_cast (Nat.sub_le j i).trans hj
    calc
      _ ≤ (N:ℝ)*(N*(K*(M*((k:ℝ)/W)*((k:ℝ)/W)))) := by gcongr
      _ = ((K:ℝ)*((N:ℝ)*k))*((N:ℝ)*M*k/W^2) := by ring
      _ ≤ (3*W)*((N:ℝ)*M*k/W^2) := by gcongr
      _ = _ := by field_simp
  rcases le_total r s with h | h
  · rw [norm_sub_rev]
    exact ordered r s h hs.le
  · exact ordered s r h hr.le

/-- The inverse residue classes may differ for every prime and sieve divisor. -/
theorem packet_mark_discrepancy (g g' g'' : ℝ → ℂ) {N : ℕ} (hN : 0 < N)
    {M W : ℝ} (hW : 0 < W) (hM : 0 ≤ M) (hg₀ : g 0 = 0)
    (hg₂ : ∀ x ≥ (2:ℝ), g x = 0)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hb : ∀ x, ‖g'' x‖ ≤ M) (P E : Finset ℕ) (c : ℕ → ℕ → ℂ)
    (r s : ℕ → ℕ → ℕ)
    (hp : ∀ p ∈ P, 0 < p) (he : ∀ e ∈ E, 0 < e)
    (hsize : ∀ p ∈ P, ∀ e ∈ E, (N:ℝ)*(p*e:ℕ) ≤ W)
    (hr : ∀ p ∈ P, ∀ e ∈ E, r p e < N) (hs : ∀ p ∈ P, ∀ e ∈ E, s p e < N) :
    ‖∑ p ∈ P, ∑ e ∈ E, c p e *
        (packetRow g N W (p*e) (r p e) - packetRow g N W (p*e) (s p e))‖
      ≤ (3*N*M/W) * ∑ p ∈ P, ∑ e ∈ E, ‖c p e‖ * (p*e:ℕ) := by
  calc
    _ ≤ ∑ p ∈ P, ∑ e ∈ E, ‖c p e * (_ - _)‖ := by
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ p ∈ P, ∑ e ∈ E, (3*N*M/W)*(‖c p e‖*(p*e:ℕ)) := by
      apply sum_le_sum
      intro p pP
      apply sum_le_sum
      intro e eE
      rw [norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (packet_bound g g' g'' hN
        (Nat.mul_pos (hp p pP) (he e eE)) hW (hsize p pP e eE) hg₀ hg₂ hM hg hg' hb
        (hr p pP e eE) (hs p pP e eE)) (norm_nonneg _)
    _ = _ := by simp only [Finset.mul_sum]

#print axioms packet_mark_discrepancy

private lemma sum_indices_le_sq (S : Finset ℕ) (R : ℕ) (hp : ∀ p ∈ S, 0 < p)
    (hm : ∀ p ∈ S, p ≤ R) : (∑ p ∈ S, (p:ℝ)) ≤ (R:ℝ)^2 := by
  have hs : S ⊆ Finset.Icc 1 R := fun p h => Finset.mem_Icc.mpr ⟨hp p h, hm p h⟩
  have hc : S.card ≤ R := by simpa using Finset.card_le_card hs
  calc
    _ ≤ ∑ _p ∈ S, (R:ℝ) := sum_le_sum fun p h => by exact_mod_cast hm p h
    _ = (S.card:ℝ)*R := by simp
    _ ≤ (R:ℝ)*R := by gcongr
    _ = _ := by ring

/-- Explicit saving at the packet W=N^4. All finite band and sieve selections
and both residue choices may depend on the modulus. -/
theorem fourth_power_mark_band (g g' g'' : ℝ → ℂ) (N R Z : ℕ) (hN : 2 ≤ N)
    (hR : 0 < R) (hZ : 0 < Z) (P E : Finset ℕ) (c : ℕ → ℕ → ℂ)
    (r s : ℕ → ℕ → ℕ) (M : ℝ) (hM : 0 ≤ M) (hg₀ : g 0 = 0)
    (hg₂ : ∀ x ≥ (2:ℝ), g x = 0) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x) (hb : ∀ x, ‖g'' x‖ ≤ M)
    (hband : (R:ℝ) ≤ (N:ℝ)^((7:ℝ)/3)) (hsieve : (Z:ℝ) ≤ (N:ℝ)^((1:ℝ)/40))
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ R) (he : ∀ e ∈ E, 0 < e ∧ e ≤ Z)
    (hc : ∀ p ∈ P, ∀ e ∈ E, ‖c p e‖ ≤ Real.log (2*R))
    (hr : ∀ p ∈ P, ∀ e ∈ E, r p e < N) (hs : ∀ p ∈ P, ∀ e ∈ E, s p e < N) :
    ‖∑ p ∈ P, ∑ e ∈ E, c p e *
        (packetRow g N ((N:ℝ)^4) (p*e) (r p e) -
         packetRow g N ((N:ℝ)^4) (p*e) (s p e))‖ / (N:ℝ)^2
      ≤ 3*M*Real.log (2*R)*(N:ℝ)^((-17:ℝ)/60) := by
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have n0 : (0:ℝ) < N := by linarith
  have l0 : 0 ≤ Real.log (2*R) := by
    apply Real.log_nonneg
    have r1 : (1:ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have size (p) (pP : p ∈ P) (e) (eE : e ∈ E) : (N:ℝ)*(p*e:ℕ) ≤ (N:ℝ)^4 := by
    push_cast
    calc
      _ ≤ (N:ℝ)*((N:ℝ)^((7:ℝ)/3) * (N:ℝ)^((1:ℝ)/40)) := by
        gcongr
        · exact (by exact_mod_cast (hp p pP).2 : (p:ℝ) ≤ R).trans hband
        · exact (by exact_mod_cast (he e eE).2 : (e:ℝ) ≤ Z).trans hsieve
      _ = (N:ℝ)^(1+(7:ℝ)/3+1/40) := by rw [Real.rpow_add n0, Real.rpow_add n0, Real.rpow_one]; ring
      _ ≤ (N:ℝ)^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
      _ = _ := by norm_num
  have wt : (∑ p ∈ P, ∑ e ∈ E, ‖c p e‖ * (p*e:ℕ)) ≤ Real.log (2*R)*(R:ℝ)^2*(Z:ℝ)^2 := by
    calc
      _ ≤ ∑ p ∈ P, ∑ e ∈ E, (Real.log (2*R)*(p:ℝ))*(e:ℝ) := by
        apply sum_le_sum; intro p pP; apply sum_le_sum; intro e eE
        rw [Nat.cast_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc p pP e eE) (by positivity)
      _ = Real.log (2*R)*(∑ p ∈ P, (p:ℝ))*(∑ e ∈ E, (e:ℝ)) := by simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      _ ≤ _ := by
        gcongr
        · exact sum_indices_le_sq P R (fun p h => (hp p h).1) (fun p h => (hp p h).2)
        · exact sum_indices_le_sq E Z (fun e h => (he e h).1) (fun e h => (he e h).2)
  have H := packet_mark_discrepancy g g' g'' (N:=N) (by omega) (W:=(N:ℝ)^4)
    (by positivity) hM hg₀ hg₂ hg hg' hb P E c r s (fun p h => (hp p h).1)
    (fun e h => (he e h).1) size hr hs
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(N:ℝ)^2)).mpr
  refine H.trans ((mul_le_mul_of_nonneg_left wt (by positivity)).trans ?_)
  have ex : ((N:ℝ)^((7:ℝ)/3))^2 * ((N:ℝ)^((1:ℝ)/40))^2 =
      (N:ℝ)^((-17:ℝ)/60) * (N:ℝ)^5 := by
    rw [← Real.rpow_mul_natCast n0.le, ← Real.rpow_mul_natCast n0.le,
      ← Real.rpow_add n0, ← Real.rpow_natCast (x := (N:ℝ)) 5, ← Real.rpow_add n0]
    norm_num
  calc
    _ ≤ 3*N*M/(N:ℝ)^4 * (Real.log (2*R)*((N:ℝ)^((7:ℝ)/3))^2*((N:ℝ)^((1:ℝ)/40))^2) := by gcongr
    _ = (3*N*M/(N:ℝ)^4*Real.log (2*R)) *
          (((N:ℝ)^((7:ℝ)/3))^2*((N:ℝ)^((1:ℝ)/40))^2) := by ring
    _ = _ := by rw [ex]; field_simp

#print axioms fourth_power_mark_band

/-- Enumerating a residue class by full periods is exact, including residue zero. -/
theorem enumerate_cofactor_residue (f : ℕ → ℂ) (N K r : ℕ) (hr : r < N) :
    (∑ a ∈ (range (K*N)).filter (fun a => a % N = r), f a) = cofactorRow f N K r := by
  classical
  unfold cofactorRow
  symm
  apply sum_bij' (fun j _ => r+j*N) (fun a _ => a/N)
  · intro j hj
    rw [mem_filter, mem_range]
    have hj' := mem_range.mp hj
    constructor
    · calc
        r+j*N < N+j*N := Nat.add_lt_add_right hr _
        _ = (j+1)*N := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hj'
    · simp [Nat.mod_eq_of_lt hr]
  · intro a ha
    have ha' := mem_range.mp (mem_filter.mp ha).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr ha')
  · intro j _
    simp [Nat.add_mul_div_right, Nat.div_eq_of_lt hr, show 0 < N by omega]
  · intro a ha
    rw [← (mem_filter.mp ha).2]
    simpa [Nat.mul_comm] using Nat.mod_add_div a N
  · intro j _
    rfl

/-- The finite period cutoff discards only zero samples. -/
theorem outside_packet_row (g : ℝ → ℂ) (N k r j : ℕ) {W : ℝ}
    (hN : 0 < N) (hk : 0 < k) (hW : 0 < W)
    (hj : ⌈2*W/((N:ℝ)*k)⌉₊ ≤ j) (hg₂ : ∀ x ≥ (2:ℝ), g x = 0) :
    g ((r+j*N:ℕ)*((k:ℝ)/W)) = 0 := by
  apply hg₂
  have npos : (0:ℝ)<N := by exact_mod_cast hN
  have kpos : (0:ℝ)<k := by exact_mod_cast hk
  have jlo : 2*W ≤ (j:ℝ)*((N:ℝ)*k) :=
    (div_le_iff₀ (mul_pos npos kpos)).mp ((Nat.le_ceil _).trans (by exact_mod_cast hj))
  push_cast
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hW).mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) kpos.le]

#print axioms enumerate_cofactor_residue
#print axioms outside_packet_row

end HypothesisS
