module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A finite large sieve applied to the periodic primitives of prime residue indicators. -/

public section

open Finset Complex AddChar
open scoped ComplexConjugate
namespace HypothesisS
variable {L : ℕ} [NeZero L]

private lemma char_conj (x : ZMod L) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

private lemma char_sum (x : ZMod L) :
    ∑ j : ZMod L, ZMod.stdAddChar (x*j) = if x=0 then (L:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L h)

private noncomputable def modes {ι : Type*} (S : Finset ι) (b : ι → ℂ)
    (f : ι → ZMod L) (j : ZMod L) := ∑ x ∈ S, b x * ZMod.stdAddChar (f x*j)

private lemma parseval {ι : Type*} (S : Finset ι) (b : ι → ℂ)
    (f : ι → ZMod L) (hf : Set.InjOn f S) :
    ∑ j : ZMod L, ‖modes S b f j‖^2 = (L:ℝ)*∑ x ∈ S, ‖b x‖^2 := by
  classical
  have cross (x y : ι) :
      (∑ j : ZMod L, (b x * ZMod.stdAddChar (f x*j)) *
          conj (b y * ZMod.stdAddChar (f y*j))) =
      (b x * conj (b y)) * (if f x - f y = 0 then (L:ℂ) else 0) := by
    rw [← char_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul (starRingEnd ℂ), char_conj, sub_mul, sub_eq_add_neg, map_add_eq_mul]
    ring
  have hc : (∑ j : ZMod L, modes S b f j * conj (modes S b f j)) =
      (L:ℂ)*∑ x ∈ S, b x * conj (b x) := by
    simp only [modes, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    simp_rw [cross]
    rw [sum_eq_single x]
    · simp; ring
    · intro y hy hne
      simp [sub_ne_zero.mpr (fun h => hne (hf hy hx h))]
    · simp [hx]
  simpa only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_inj] using hc

/-- Parseval for the unnormalised additive Fourier transform on a residue ring. -/
theorem residue_parseval (b : ZMod L → ℂ) :
    ∑ j : ZMod L, ‖∑ z : ZMod L, b z * ZMod.stdAddChar (z*j)‖^2 =
      (L:ℝ) * ∑ z : ZMod L, ‖b z‖^2 :=
  parseval univ b id (fun _ _ _ _ h => h)

#print axioms residue_parseval

private lemma short_phase {a j : ℕ} (hs : 6*a*j ≤ L) :
    (1:ℝ)/2 ≤ (ZMod.stdAddChar ((a:ZMod L)*(j:ZMod L))).re := by
  have hL : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hh : 6*(a:ℝ)*j ≤ L := by exact_mod_cast hs
  let x : ℝ := 2*Real.pi*a*j/L
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxp : x ≤ Real.pi/3 := by
    apply (div_le_iff₀ hL).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) Real.pi_pos.le]
  have he : ZMod.stdAddChar ((a:ZMod L)*(j:ZMod L)) = Complex.exp ((x:ℂ)*I) := by
    rw [← Nat.cast_mul]
    have eqcast : ((a*j:ℕ):ZMod L) = (((a*j:ℕ):ℤ):ZMod L) := by simp
    rw [eqcast, ZMod.stdAddChar_coe]
    dsimp [x]
    push_cast
    ring_nf
  rw [he, Complex.exp_mul_I, Complex.add_re, Complex.mul_I_re]
  simp only [Complex.cos_ofReal_re, Complex.sin_ofReal_im,
    neg_zero, add_zero]
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos]) hxp

/-- A finite large sieve for a time interval of length T. Each frequency
occupies an H-point block on the cyclic grid, and the blocks are disjoint. -/
private theorem cyclic_spacing_energy {ι : Type*} (S : Finset ι) (b : ι → ℂ)
    (f : ι → ZMod L) (T H : ℕ) (hH : 0 < H) (hlen : 6*H*T ≤ L)
    (hsep : Set.InjOn (fun z : ι × Fin H => f z.1 + (z.2.val : ZMod L))
        (↑(S ×ˢ (univ : Finset (Fin H))) : Set (ι × Fin H))) :
    (∑ j ∈ (univ : Finset (ZMod L)).filter (fun j => j.val < T),
        ‖∑ x ∈ S, b x * ZMod.stdAddChar (f x*j)‖^2)
      ≤ 4*(L:ℝ)/H * ∑ x ∈ S, ‖b x‖^2 := by
  classical
  let D (j : ZMod L) := ∑ a : Fin H, ZMod.stdAddChar ((a.val:ZMod L)*j)
  let Ω := (univ : Finset (ZMod L)).filter (fun j => j.val < T)
  have lo (j) (hj : j ∈ Ω) : (H:ℝ)/2 ≤ ‖D j‖ := by
    have jt := (mem_filter.mp hj).2
    calc
      _ = ∑ _a : Fin H, (1:ℝ)/2 := by simp; ring
      _ ≤ (D j).re := by
        dsimp [D]
        rw [Complex.re_sum]
        apply sum_le_sum
        intro a _
        have bound := (Nat.mul_le_mul_right j.val (Nat.mul_le_mul_left 6 a.isLt.le)).trans
          ((Nat.mul_le_mul_left (6*H) jt.le).trans hlen)
        simpa using short_phase (L:=L) bound
      _ ≤ _ := Complex.re_le_norm _
  have factor (j : ZMod L) :
      modes (S ×ˢ (univ : Finset (Fin H))) (fun z => b z.1)
        (fun z => f z.1 + (z.2.val : ZMod L)) j = modes S b f j * D j := by
    simp only [modes, D, sum_product, add_mul, map_add_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [sum_comm]
  -- Orthogonality on the disjoint translated blocks controls the original modes.
  have hpar := parseval (S ×ˢ (univ : Finset (Fin H))) (fun z => b z.1)
      (fun z => f z.1 + (z.2.val : ZMod L)) hsep
  simp_rw [factor, norm_mul] at hpar
  have energy : (H:ℝ)^2/4 * (∑ j ∈ Ω, ‖modes S b f j‖^2) ≤
      (L:ℝ)*(H * ∑ x ∈ S, ‖b x‖^2) := by
    calc
      _ = ∑ j ∈ Ω, (‖modes S b f j‖*((H:ℝ)/2))^2 := by
        rw [Finset.mul_sum]; apply sum_congr rfl; intro j _; ring
      _ ≤ ∑ j ∈ Ω, (‖modes S b f j‖*‖D j‖)^2 := by
        apply sum_le_sum; intro j hj; gcongr; exact lo j hj
      _ ≤ ∑ j : ZMod L, (‖modes S b f j‖*‖D j‖)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := by
        rw [hpar]; simp [sum_product, Finset.mul_sum]
  change (∑ j ∈ Ω, ‖modes S b f j‖^2) ≤ _
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  apply (le_of_mul_le_mul_left (a := (H:ℝ)^2/4) _ (by positivity))
  calc
    _ ≤ _ := energy
    _ = _ := by field_simp


omit [NeZero L] in
private lemma rational_gap {x y d e Q H : ℕ} (hxy : x < y)
    (hd : 0 < d) (he : 0 < e) (hdQ : d ≤ Q) (heQ : e ≤ Q)
    (hsize : H*(Q*Q) ≤ L) (hx : L ∣ x*d) (hy : L ∣ y*e) :
    H ≤ y-x := by
  have left : L ∣ x*(d*e) := by simpa [mul_assoc] using dvd_mul_of_dvd_left hx e
  have right : L ∣ y*(d*e) := by simpa [mul_left_comm, mul_assoc, mul_comm] using dvd_mul_of_dvd_left hy d
  have divis : L ∣ (y-x)*(d*e) := by rw [Nat.sub_mul]; exact Nat.dvd_sub right left
  have gap := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<y-x) (Nat.mul_pos hd he)) divis
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hd he)
  exact (Nat.mul_le_mul_left H (Nat.mul_le_mul hdQ heQ)).trans (hsize.trans gap)

/-- Sampling on rational frequencies of bounded denominator. The interval
in the cyclic variable is determined by T, independently of its common grid L. -/
private theorem rational_spacing_energy {ι : Type*} (S : Finset ι) (b : ι → ℂ)
    (f d : ι → ℕ) (T H Q : ℕ) (hH : 0 < H) (hlen : 6*H*T ≤ L)
    (hsize : H*(Q*Q) ≤ L) (hf : Set.InjOn f S)
    (hn : ∀ x ∈ S, f x < L) (hd : ∀ x ∈ S, 0 < d x ∧ d x ≤ Q)
    (hgrid : ∀ x ∈ S, L ∣ f x*d x) :
    (∑ j ∈ (univ : Finset (ZMod L)).filter (fun j => j.val < T),
        ‖∑ x ∈ S, b x * ZMod.stdAddChar ((f x:ZMod L)*j)‖^2)
      ≤ 4*(L:ℝ)/H * ∑ x ∈ S, ‖b x‖^2 := by
  classical
  apply cyclic_spacing_energy S b _ T H hH hlen
  rintro ⟨x,a⟩ hx ⟨y,c⟩ hy heq
  have xs := (mem_product.mp hx).1
  have ys := (mem_product.mp hy).1
  have xb := hd x xs
  have yb := hd y ys
  have bound (i) (hi : i ∈ S) (v : Fin H) : f i + v.val < L := by
    have db := hd i hi
    have sep := rational_gap (L:=L) (d:=d i) (e:=1) (hn i hi) db.1 (by decide)
      db.2 (by omega) hsize (hgrid i hi) (by simp)
    have hv := v.isLt
    omega
  change (f x:ZMod L) + (a.val:ZMod L) = (f y:ZMod L) + (c.val:ZMod L) at heq
  rw [← Nat.cast_add, ← Nat.cast_add] at heq
  have eqn := congrArg ZMod.val heq
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (bound x xs a),
    Nat.mod_eq_of_lt (bound y ys c)] at eqn
  have ij : f x = f y := by
    rcases lt_trichotomy (f x) (f y) with lt | eq | gt
    · have sep := rational_gap lt xb.1 yb.1 xb.2 yb.2 hsize (hgrid x xs) (hgrid y ys)
      have := a.isLt
      omega
    · exact eq
    · have sep := rational_gap gt yb.1 xb.1 yb.2 xb.2 hsize (hgrid y ys) (hgrid x xs)
      have := c.isLt
      omega
  have xy : x = y := hf xs ys ij
  subst y
  have ac : a = c := Fin.ext (by omega)
  simp [ac]


private noncomputable def cyclicCoeff (u : ZMod L → ℂ) (a : ZMod L) : ℂ :=
  (L:ℂ)⁻¹ * modes univ u (fun x => -x) a

private lemma cyclic_recover (u : ZMod L → ℂ) (j : ZMod L) :
    (∑ a, cyclicCoeff u a * ZMod.stdAddChar (a*j)) = u j := by
  classical
  have nz : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have inner (x : ZMod L) : (∑ a : ZMod L, (u x * ZMod.stdAddChar (-x*a)) *
          ZMod.stdAddChar (a*j)) = u x * (if j-x=0 then (L:ℂ) else 0) := by
    rw [← char_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_assoc, ← map_add_eq_mul]
    congr 2
    ring
  calc
    _ = (L:ℂ)⁻¹ * ∑ x : ZMod L, ∑ a : ZMod L, (u x * ZMod.stdAddChar (-x*a)) *
          ZMod.stdAddChar (a*j) := by
        rw [Finset.sum_comm (f:=fun x a : ZMod L => _)]
        simp only [cyclicCoeff, modes, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp_rw [inner]
      simp [sub_eq_zero, Finset.sum_ite_eq, nz, mul_comm]

private lemma cyclic_power (u : ZMod L → ℂ) :
    (∑ a, ‖cyclicCoeff u a‖^2) = (L:ℝ)⁻¹ * ∑ x, ‖u x‖^2 := by
  have nz : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hp := parseval (univ : Finset (ZMod L)) u (fun x => -x)
    (fun _ _ _ _ h => neg_injective h)
  simp only [cyclicCoeff, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]
  rw [hp]
  field_simp

/-- The rational harmonic with numerator a and denominator d at an integer time j. -/
noncomputable def rationalMode (a d j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * I * (a*j:ℕ) / d)

private lemma mode_cast (f a d j : ℕ) (hd : 0 < d) (h : f*d = a*L) :
    ZMod.stdAddChar ((f:ZMod L)*(j:ZMod L)) = rationalMode a d j := by
  rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  unfold rationalMode
  congr 1
  have dz : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have lz : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h' : (f:ℂ)*d = (a:ℂ)*L := by exact_mod_cast h
  push_cast
  field_simp
  linear_combination (j:ℂ)*h'

private lemma sum_first_residues (T : ℕ) (ht : T ≤ L) (F : ZMod L → ℝ) :
    (∑ j ∈ range T, F (j:ZMod L)) =
      ∑ j ∈ (univ : Finset (ZMod L)).filter (fun j => j.val<T), F j := by
  classical
  apply sum_bij' (fun (j:ℕ) _ => (j:ZMod L)) (fun (z:ZMod L) _ => z.val)
  · intro j hj
    have hj' := mem_range.mp hj
    simp [ZMod.val_natCast_of_lt (hj'.trans_le ht), hj']
  · intro z hz
    exact mem_range.mpr (mem_filter.mp hz).2
  · intro j hj
    exact ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le ht)
  · intro z _
    exact ZMod.natCast_zmod_val z
  · intro _ _
    rfl

omit [NeZero L] in
/-- Squared energy of a sum of distinct rational harmonics on the first T integers. -/
theorem rational_interval_energy {ι : Type*} (S : Finset ι) (b : ι → ℂ)
    (a d : ι → ℕ) (T Q : ℕ) (hQ : 0<Q)
    (hd : ∀ x ∈ S, a x < d x ∧ d x ≤ Q)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, a x*d y = a y*d x → x=y) :
    (∑ j ∈ range T, ‖∑ x ∈ S, b x * rationalMode (a x) (d x) j‖^2)
      ≤ 4*((max (6*T) (Q^2):ℕ):ℝ) * ∑ x ∈ S, ‖b x‖^2 := by
  classical
  -- Dilation makes each rational frequency a grid point with room for H translates.
  let H := ∏ x ∈ S, d x
  let B := max (6*T) (Q^2)
  let M := H*B
  have hp : 0 < H := Finset.prod_pos (fun x hx => (Nat.zero_le _).trans_lt (hd x hx).1)
  have bp : 0 < B := (Nat.pow_pos hQ).trans_le (le_max_right _ _)
  have mp := Nat.mul_pos hp bp
  let _ : NeZero M := ⟨mp.ne'⟩
  let f x := (M/d x)*a x
  have prod_eq (x) (hx : x∈S) : f x*d x = a x*M := by
    have hdiv : d x ∣ H := Finset.dvd_prod_of_mem d hx
    have hm : d x ∣ M := dvd_mul_of_dvd_left hdiv _
    calc
      _ = a x*(M/d x*d x) := by dsimp [f]; ring
      _ = _ := by rw [Nat.div_mul_cancel hm]
  have ft (x) (hx : x∈S) : f x < M := by
    have h := Nat.mul_lt_mul_of_pos_right (hd x hx).1 mp
    rw [← prod_eq x hx, mul_comm (d x)] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have fi : Set.InjOn f S := by
    intro x hx y hy eq
    apply hinj x hx y hy
    apply Nat.eq_of_mul_eq_mul_right mp
    calc
      _ = (f x*d x)*d y := by rw [prod_eq x hx]; ring
      _ = (f y*d y)*d x := by rw [eq]; ring
      _ = _ := by rw [prod_eq y hy]; ring
  have len : 6*H*T ≤ M := by
    calc
      _ = H*(6*T) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (le_max_left _ _)
  have size : H*(Q*Q) ≤ M := by
    exact Nat.mul_le_mul_left _ (by dsimp only [B]; rw [pow_two]; exact le_max_right _ _)
  have bound := rational_spacing_energy (L:=M) S b f d T H Q hp len size fi ft
    (fun x hx => ⟨(Nat.zero_le _).trans_lt (hd x hx).1, (hd x hx).2⟩)
    (fun x hx => by rw [prod_eq x hx]; exact dvd_mul_left _ _)
  have tm : T ≤ M := (Nat.le_mul_of_pos_left T (by omega : 0<6*H)).trans len
  rw [← sum_first_residues T tm] at bound
  have eqsum (j : ℕ) : (∑ x ∈ S, b x * ZMod.stdAddChar ((f x:ZMod M)*(j:ZMod M))) =
      ∑ x ∈ S, b x * rationalMode (a x) (d x) j := by
    apply sum_congr rfl
    intro x hx
    rw [mode_cast _ _ _ _ ((Nat.zero_le _).trans_lt (hd x hx).1) (prod_eq x hx)]
  simp_rw [eqsum] at bound
  have fact : 4*(M:ℝ)/H = 4*(B:ℝ) := by
    dsimp [M]
    push_cast
    field_simp
  simpa only [fact] using bound

#print axioms rational_interval_energy

private instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

private def nonzeroHarmonics (p : Nat.Primes) : Finset (ZMod p.val) := univ.erase 0

omit [NeZero L] in
/-- Energy of centered bounded prime-periodic rows on an initial interval. -/
private theorem prime_period_energy (P : Finset Nat.Primes) (w : Nat.Primes → ℂ)
    (u : (p : Nat.Primes) → ZMod p.val → ℂ) (T Q : ℕ) (hQ : 0<Q)
    (hp : ∀ p ∈ P, p.val ≤ Q) (hu : ∀ p ∈ P, ∀ x, ‖u p x‖ ≤ 1) :
    (∑ j ∈ range T, ‖∑ p ∈ P, w p *
        (u p (j:ZMod p.val) - ((p.val:ℂ)⁻¹ * ∑ x, u p x))‖^2)
      ≤ 4*((max (6*T) (Q^2):ℕ):ℝ) * ∑ p ∈ P, ‖w p‖^2 := by
  classical
  let S := P.sigma nonzeroHarmonics
  let a (z : (p : Nat.Primes) × ZMod p.val) := z.2.val
  let d (z : (p : Nat.Primes) × ZMod p.val) := z.1.val
  let b (z : (p : Nat.Primes) × ZMod p.val) := w z.1 * cyclicCoeff (u z.1) z.2
  have hs (z) (hz : z ∈ S) := mem_sigma.mp hz
  -- A nonzero numerator below a prime denominator is already reduced.
  have unique : ∀ x ∈ S, ∀ y ∈ S, a x*d y=a y*d x → x=y := by
    rintro ⟨p,k⟩ hx ⟨q,h⟩ hy eqn
    change k.val*q.val = h.val*p.val at eqn
    have kn : k ≠ 0 := (mem_erase.mp (hs _ hx).2).1
    have kd : ¬p.val ∣ k.val := fun hv =>
      (Nat.not_le_of_gt (ZMod.val_lt k)) (Nat.le_of_dvd (by
        by_contra! hn
        exact kn (ZMod.val_injective _ (by simpa using (by omega : k.val=0)))) hv)
    have dvd : p.val ∣ k.val*q.val := by rw [eqn]; exact dvd_mul_left _ _
    have pq := (Nat.prime_dvd_prime_iff_eq p.property q.property).mp
      ((p.property.dvd_mul.mp dvd).resolve_left kd)
    have peq : p=q := Subtype.ext pq
    subst q
    have kh : k=h := ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right p.property.pos eqn)
    subst h
    rfl
  have bound := rational_interval_energy S b a d T Q hQ
    (fun z hz => ⟨ZMod.val_lt _, hp z.1 (hs _ hz).1⟩) unique
  have value (p : Nat.Primes) (j : ℕ) :
      (∑ h ∈ nonzeroHarmonics p, cyclicCoeff (u p) h * rationalMode h.val p.val j) =
      u p (j:ZMod p.val) - ((p.val:ℂ)⁻¹ * ∑ x, u p x) := by
    have mode (h : ZMod p.val) : rationalMode h.val p.val j =
        ZMod.stdAddChar (h*(j:ZMod p.val)) := by
      simpa only [ZMod.natCast_zmod_val] using
        (mode_cast (L:=p.val) h.val h.val p.val j p.property.pos rfl).symm
    simp_rw [mode]
    have hrec := cyclic_recover (u p) (j:ZMod p.val)
    rw [← sum_erase_add _ _ (mem_univ (0:ZMod p.val))] at hrec
    simp only [zero_mul, map_zero_eq_one, mul_one, cyclicCoeff, modes, mul_zero] at hrec
    unfold nonzeroHarmonics cyclicCoeff modes
    linear_combination hrec
  have energy (p : Nat.Primes) (pP : p∈P) :
      (∑ h ∈ nonzeroHarmonics p, ‖cyclicCoeff (u p) h‖^2) ≤ 1 := by
    calc
      _ ≤ ∑ h : ZMod p.val, ‖cyclicCoeff (u p) h‖^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := cyclic_power (u p)
      _ ≤ (p.val:ℝ)⁻¹ * ∑ _x : ZMod p.val, (1:ℝ) := by
        gcongr with x
        exact (sq_le_one_iff_abs_le_one _).mpr (by simpa using hu p pP x)
      _ = _ := by simp [ZMod.card, p.property.ne_zero]
  have v (j : ℕ) : (∑ z ∈ S, b z * rationalMode (a z) (d z) j) =
      ∑ p ∈ P, w p * (u p j - ((p.val:ℂ)⁻¹ * ∑ x, u p x)) := by
    simp only [S, b, a, d, sum_sigma, mul_assoc, ← Finset.mul_sum, value]
  simp_rw [v] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [S, b, sum_sigma, norm_mul, mul_pow, ← Finset.mul_sum]
  apply sum_le_sum
  intro p pP
  exact (mul_le_mul_of_nonneg_left (energy p pP) (sq_nonneg _)).trans_eq (mul_one _)


private lemma product_parts (g a : ℕ → ℂ) (T : ℕ) (hg : g 0 = 0) (ht : g T = 0) :
    (∑ j ∈ range T, g j * (a (j+1)-a j)) =
      -(∑ j ∈ range T, (g (j+1)-g j)*a (j+1)) := by
  have id (n : ℕ) :
      (∑ j ∈ range n, (g j*(a (j+1)-a j) + (g (j+1)-g j)*a (j+1))) =
        g n*a n - g 0*a 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have h := id T
  rw [sum_add_distrib, hg, ht] at h
  linear_combination h

private lemma difference_energy (g : ℕ → ℂ) (P : Finset Nat.Primes)
    (w : Nat.Primes → ℂ) (u : (p : Nat.Primes) → ZMod p.val → ℂ)
    (T Q : ℕ) (hQ : 0<Q) (hp : ∀ p ∈ P, p.val ≤ Q)
    (hu : ∀ p ∈ P, ∀ x, ‖u p x‖ ≤ 1) (hg : g 0 = 0) (ht : g T = 0) :
    ‖∑ j ∈ range T, g j*(∑ p ∈ P, w p*(u p ((j+1:ℕ):ZMod p.val)-u p j))‖^2 ≤
      (∑ j ∈ range T, ‖g (j+1)-g j‖^2) *
        (4*((max (6*T) (Q^2):ℕ):ℝ) * ∑ p ∈ P, ‖w p‖^2) := by
  classical
  let v (p : Nat.Primes) (x : ZMod p.val) := u p (x+1)
  let c (p : Nat.Primes) := (p.val:ℂ)⁻¹ * ∑ x, v p x
  let a (j : ℕ) := ∑ p ∈ P, w p*(u p j-c p)
  have step (j : ℕ) : (∑ p ∈ P, w p*(u p ((j+1:ℕ):ZMod p.val)-u p j)) =
      a (j+1)-a j := by
    dsimp [a]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro p _; ring
  simp_rw [step]
  rw [product_parts g a T hg ht, norm_neg]
  have ep := prime_period_energy P w v T Q hQ hp (fun p h x => hu p h (x+1))
  have eu : (∑ j ∈ range T, ‖a (j+1)‖^2) ≤ 4*((max (6*T) (Q^2):ℕ):ℝ) * ∑ p ∈ P, ‖w p‖^2 := by
    simpa only [a, c, v, Nat.cast_add, Nat.cast_one] using ep
  calc
    _ ≤ (∑ j ∈ range T, ‖g (j+1)-g j‖*‖a (j+1)‖)^2 := by
      gcongr
      simpa only [norm_mul] using norm_sum_le (range T) (fun j => (g (j+1)-g j)*a (j+1))
    _ ≤ _ := (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left eu (by positivity))

/-- Forward primitive of a residue indicator after subtracting its density. -/
private noncomputable def residuePrimitive (p : Nat.Primes) (r : ZMod p.val) (x : ZMod p.val) : ℂ :=
  (if r.val < x.val then 1 else 0) - (x.val:ℂ)/p.val

private lemma primitive_norm (p : Nat.Primes) (r x : ZMod p.val) :
    ‖residuePrimitive p r x‖ ≤ 1 := by
  have hp : (0:ℝ)<p.val := by exact_mod_cast p.property.pos
  have frac : (x.val:ℝ)/p.val ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast (ZMod.val_lt x).le)
  have nn : 0 ≤ (x.val:ℝ)/p.val := by positivity
  unfold residuePrimitive
  split_ifs <;> norm_cast <;> simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_one, ← Complex.ofReal_zero, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le] <;> constructor <;> linarith

private lemma primitive_step (p : Nat.Primes) (r : ZMod p.val) (j : ℕ) :
    residuePrimitive p r ((j+1:ℕ):ZMod p.val) - residuePrimitive p r (j:ZMod p.val) =
      (if j%p.val = r.val then 1 else 0) - (p.val:ℂ)⁻¹ := by
  have hp : (p.val:ℂ)≠0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hr := ZMod.val_lt r
  have hm := Nat.mod_lt j p.property.pos
  have hn : (j+1)%p.val = if j%p.val+1=p.val then 0 else j%p.val+1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by exact p.property.one_lt : 1<p.val)]
    split_ifs with h
    · simp [h]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [residuePrimitive, ZMod.val_natCast, hn]
  by_cases wrap : j%p.val+1=p.val
  · have hcast : ((j%p.val:ℕ):ℂ)+1=p.val := by exact_mod_cast wrap
    rw [ite_eq_left wrap]
    split_ifs <;> first | omega | (push_cast; field_simp; linear_combination hcast)
  · rw [ite_eq_right wrap]
    split_ifs <;> first | omega | (push_cast; field_simp; ring)

/-- Sampled Dirichlet-energy bound for prime divisor rows, each centered at its exact density. -/
theorem prime_row_energy (g : ℕ → ℂ) (P : Finset Nat.Primes) (w : Nat.Primes → ℂ)
    (r : (p : Nat.Primes) → ZMod p.val) (T Q : ℕ) (hQ : 0<Q)
    (hp : ∀ p ∈ P, p.val ≤ Q) (hg : g 0 = 0) (ht : g T = 0) :
    ‖∑ j ∈ range T, g j * ∑ p ∈ P, w p *
        ((if j%p.val=(r p).val then 1 else 0) - (p.val:ℂ)⁻¹)‖^2 ≤
      (∑ j ∈ range T, ‖g (j+1)-g j‖^2) *
      (4*((max (6*T) (Q^2):ℕ):ℝ) * ∑ p ∈ P, ‖w p‖^2) := by
  simpa only [primitive_step] using difference_energy g P w (fun p => residuePrimitive p (r p))
    T Q hQ hp (fun p _ x => primitive_norm p (r p) x) hg ht

#print axioms prime_row_energy

end HypothesisS
