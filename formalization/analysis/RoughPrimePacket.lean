module

public import MixedPrimeBand
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Counting rough integers with a prime mark in a single residue class. -/

public section

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace HypothesisS

-- Expand only divisors shared by the sieve modulus and the sampled integer.
private lemma moebius_mask (M m : ℕ) (hM : 0<M) :
    (∑ e ∈ M.divisors, if e ∣ m then (μ e : ℂ) else 0) = if M.Coprime m then 1 else 0 := by
  have gpos := Nat.gcd_pos_of_pos_left m hM
  have eqset : M.divisors.filter (fun e => e ∣ m) = (M.gcd m).divisors := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, hM.ne', gpos.ne', ne_eq, not_false_eq_true, and_true]
    exact Nat.dvd_gcd_iff.symm
  rw [← sum_filter, eqset]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (M.gcd m)) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [coe_zeta_mul_apply, one_apply] at h
  change _ = if M.gcd m=1 then 1 else 0
  split_ifs with hc
  · rw [hc]; simp
  · rw [ite_eq_right hc] at h
    exact_mod_cast h

private lemma expand_sieve (M : ℕ) (hM : 0<M) (S : Finset ℕ) (F : ℕ → ℂ) :
    (∑ m ∈ S.filter (M.Coprime ·), F m) =
      ∑ e ∈ M.divisors, (μ e:ℂ) * ∑ m ∈ S.filter (e ∣ ·), F m := by
  classical
  simp_rw [sum_filter, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  calc
    _ = (if M.Coprime m then (1:ℂ) else 0)*F m := by split_ifs <;> simp
    _ = _ := by rw [← moebius_mask M m hM, Finset.sum_mul]; apply sum_congr rfl; intro e _; split_ifs <;> simp

private noncomputable def cofactorClass {N : ℕ} (u : ZMod N) (e : ℕ) : ℕ :=
  (u*(e:ZMod N)⁻¹).val

/-- Enumerate the multiples of e in one class, keeping the final partial period. -/
private lemma enumerate_sieve_row (N e T B : ℕ) [NeZero N] (he : 0<e)
    (hcop : e.Coprime N) (u : ZMod N) (F : ℕ → ℂ)
    (hcut : ∀ m < B, e ∣ m → m/e/N < T)
    (htail : ∀ m, B≤m → F m=0) :
    (∑ m ∈ ((range B).filter (fun (m:ℕ) => (m:ZMod N)=u)).filter (e ∣ ·), F m) =
      ∑ j ∈ range T, F (e*(cofactorClass u e+j*N)) := by
  classical
  let b := cofactorClass u e
  let row (j : ℕ) := e*(b+j*N)
  have hb : b<N := ZMod.val_lt _
  have bval : (b:ZMod N)=u*(e:ZMod N)⁻¹ := ZMod.natCast_zmod_val _
  have inv := ZMod.coe_mul_inv_eq_one _ hcop
  have left (j) : (row j:ZMod N)=u := by
    dsimp only [row]; push_cast; rw [bval]; simp [mul_left_comm, inv]
  have recover (m : ℕ) (hu : (m:ZMod N)=u) (hd : e ∣ m) : row (m/e/N)=m := by
    have em : e*(m/e)=m := Nat.mul_div_cancel' hd
    have cast : (e:ZMod N)*((m/e:ℕ):ZMod N)=u := by rw [← Nat.cast_mul, em, hu]
    have cc : ((m/e:ℕ):ZMod N) = (b:ZMod N) := by
      rw [bval, ← cast]; rw [mul_right_comm, inv, one_mul]
    have rem := congrArg ZMod.val cc
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hb] at rem
    dsimp only [row]
    rw [← rem, Nat.mul_comm (m/e/N) N, Nat.mod_add_div, em]
  have idx (j) : row j/e/N=j := by
    dsimp only [row]
    rw [Nat.mul_div_cancel_left _ he]
    simp [Nat.add_mul_div_right, Nat.div_eq_of_lt hb, Nat.pos_of_ne_zero (NeZero.ne N)]
  change _ = ∑ j ∈ range T, F (row j)
  symm
  calc
    _ = ∑ j ∈ (range T).filter (fun j => row j<B), F (row j) := by
      rw [sum_filter]; apply sum_congr rfl; intro j _
      split_ifs with h
      · rfl
      · exact htail _ (by omega)
    _ = _ := by
      apply sum_bij' (fun (j:ℕ) _ => row j) (fun (m:ℕ) _ => m/e/N)
      · intro j hj
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hj).2, left j⟩, dvd_mul_right _ _⟩
      · intro m hm
        obtain ⟨hu,hd⟩ := mem_filter.mp hm
        obtain ⟨hm',hu⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨mem_range.mpr (hcut m (mem_range.mp hm') hd), by simpa only [recover m hu hd] using mem_range.mp hm'⟩
      · intro j _; exact idx j
      · intro m hm; exact recover m (mem_filter.mp (mem_filter.mp hm).1).2 (mem_filter.mp hm).2
      · intro j _; rfl


private lemma absorb_packet_log {n x q z : ℝ} (hn : 1≤n) (hx : n^((1:ℝ)/1000)≤x)
    (hq : 1≤q) (hqn : q≤n*x^((13:ℝ)/20)) (hz : 0≤z) (hzn : z≤n^((1:ℝ)/100000)) :
    20*Real.log (2*q)*z*Real.sqrt z*x^((-1:ℝ)/40) ≤
      4100000*n^((-1:ℝ)/200000) := by
  have np : 0<n := by linarith
  have x1 := (Real.one_le_rpow hn (by norm_num : 0≤(1:ℝ)/1000)).trans hx
  have xp : 0<x := by linarith
  have dim : n≤x^(1000:ℝ) := calc
    _ = (n^((1:ℝ)/1000))^(1000:ℝ) := by rw [← Real.rpow_mul np.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have qx : q≤x^(1001:ℝ) := calc
    _ ≤ _ := hqn
    _ ≤ x^(1000:ℝ)*x^(1:ℝ) :=
      mul_le_mul dim (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add xp]; norm_num
  have logX : Real.log x ≤ 200*x^((1:ℝ)/200) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos xp ((1:ℝ)/200))
    rw [Real.log_rpow xp] at h
    linarith
  have logQ : Real.log (2*q) ≤ 200201*x^((1:ℝ)/200) := by
    have h := Real.log_le_log (by linarith : 0<q) qx
    rw [Real.log_rpow xp] at h
    rw [Real.log_mul (by norm_num) (by linarith : q ≠ 0)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      Real.one_le_rpow x1 (by norm_num : 0≤(1:ℝ)/200)]
  have zs : z*Real.sqrt z ≤ n^((3:ℝ)/200000) := calc
    _ ≤ n^((1:ℝ)/100000)*Real.sqrt (n^((1:ℝ)/100000)) := by gcongr
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul np.le, ← Real.rpow_add np]; norm_num
  have tail : x^((-1:ℝ)/50) ≤ n^((-1:ℝ)/50000) := calc
    _ ≤ (n^((1:ℝ)/1000))^((-1:ℝ)/50) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hx (by norm_num)
    _ = _ := by rw [← Real.rpow_mul np.le]; norm_num
  calc
    _ = 20*Real.log (2*q)*(z*Real.sqrt z)*x^((-1:ℝ)/40) := by ring
    _ ≤ 20*(200201*x^((1:ℝ)/200))*n^((3:ℝ)/200000)*x^((-1:ℝ)/40) := by gcongr
    _ = 4004020*n^((3:ℝ)/200000)*x^((-1:ℝ)/50) := by
      rw [show x^((-1:ℝ)/50) = x^((1:ℝ)/200)*x^((-1:ℝ)/40) by rw [← Real.rpow_add xp]; norm_num]
      ring
    _ ≤ 4100000*n^((3:ℝ)/200000)*n^((-1:ℝ)/50000) := by gcongr; norm_num
    _ = _ := by rw [mul_assoc, ← Real.rpow_add np]; norm_num

/-- Uniform multiplicative gain over the real cutoff of Theorem 12.50. -/
theorem mixed_cutoff_gain {n x : ℝ} (hn : 1≤n) (hx : n^((1:ℝ)/1000)≤x) :
    n^((7:ℝ)/50000)*(n^((1:ℝ)/100000)*(n*Real.sqrt x)*(x/n^((1:ℝ)/1000))^((1:ℝ)/8))
      ≤ n*x^((13:ℝ)/20) := by
  have np : 0<n := by linarith
  have xp := (Real.rpow_pos_of_pos np ((1:ℝ)/1000)).trans_le hx
  have gain : n^((1:ℝ)/40000) ≤ x^((1:ℝ)/40) := calc
    _ = (n^((1:ℝ)/1000))^((1:ℝ)/40) := by rw [← Real.rpow_mul np.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hx (by norm_num)
  rw [Real.div_rpow xp.le (by positivity), ← Real.rpow_mul np.le, Real.sqrt_eq_rpow]
  have id : n^((7:ℝ)/50000)*n^((1:ℝ)/100000)/(n^((1:ℝ)/1000*(1/8))) =
      n^((1:ℝ)/40000) := by
    rw [← Real.rpow_add np, ← Real.rpow_sub np]; norm_num
  calc
    _ = n*(x^((1:ℝ)/2)*x^((1:ℝ)/8))*(n^((7:ℝ)/50000)*n^((1:ℝ)/100000)/n^((1:ℝ)/1000*(1/8))) := by ring
    _ ≤ n*(x^((1:ℝ)/2)*x^((1:ℝ)/8))*x^((1:ℝ)/40) := by rw [id]; gcongr
    _ = _ := by rw [mul_assoc, ← Real.rpow_add xp, ← Real.rpow_add xp]; norm_num
#print axioms mixed_cutoff_gain

private noncomputable def primeSample (g : ℝ → ℂ) (W : ℝ) (P : Finset Nat.Primes) (m : ℕ) : ℂ :=
  g (m/W) * ∑ p ∈ P, (Real.log p.val:ℂ) * (if p.val ∣ m then 1 else 0)

/-- Rough integer count in one residue class, with a log weight for each selected prime divisor. -/
noncomputable def roughPrimePacket {N : ℕ} (g : ℝ → ℂ) (W : ℝ) (M : ℕ)
    (P : Finset Nat.Primes) (u : ZMod N) : ℂ :=
  ∑ m ∈ (((range ⌈2*W⌉₊).filter (fun (m:ℕ) => (m:ZMod N)=u)).filter (M.Coprime ·)), primeSample g W P m

private noncomputable def physicalGrid {N : ℕ} (g : ℝ → ℂ) (X : ℝ)
    (P : Finset Nat.Primes) (u : ZMod N) (e : ℕ) : ℂ :=
  let b := cofactorClass u e
  markedPrimeRow g P (fun p => Real.log p.val)
    (fun p => -(b:ZMod p.val)*(N:ZMod p.val)⁻¹) (packetSteps N e X)
    ((e*b:ℕ)/((N:ℝ)^2*X)) (packetStride N e X)

private lemma rough_packet_expansion (N M : ℕ) [NeZero N] (hM : 0<M) (hc : M.Coprime N)
    (g : ℝ → ℂ) (X : ℝ) (hx : 0<X) (gs : ∀ x, 2≤x → g x=0)
    (P : Finset Nat.Primes) (hp : ∀ p ∈ P, M<p.val ∧ N<p.val) (u : ZMod N) :
    roughPrimePacket g ((N:ℝ)^2*X) M P u =
      ∑ e ∈ M.divisors, (μ e:ℂ)*physicalGrid g X P u e := by
  let W := (N:ℝ)^2*X
  have npos : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have wp : 0<W := by dsimp [W]; positivity
  unfold roughPrimePacket
  rw [expand_sieve M hM]
  apply sum_congr rfl
  intro e hev
  congr 1
  have ed := Nat.dvd_of_mem_divisors hev
  have ep := Nat.pos_of_mem_divisors hev
  have epos : 0<(e:ℝ) := by exact_mod_cast ep
  have cop := Nat.Coprime.of_dvd_left ed hc
  -- Every physical sample below the cutoff lies in the enumerated periods.
  have cut (m : ℕ) (hm : m<⌈2*W⌉₊) (_hd : e∣m) : m/e/N < packetSteps N e X := by
    unfold packetSteps packetStride
    apply Nat.lt_ceil.mpr
    have h := Nat.lt_ceil.mp hm
    let j := m/e/N
    have jbound : j*N*e ≤ m := (Nat.mul_le_mul_right e (Nat.div_mul_le_self (m/e) N)).trans
      (Nat.div_mul_le_self m e)
    have jreal : (j:ℝ)*N*e ≤ m := by exact_mod_cast jbound
    change (j:ℝ) < 2/((e:ℝ)/(N*X))
    rw [div_div_eq_mul_div, lt_div_iff₀ epos]
    by_contra! hbad
    have hbad' := mul_le_mul_of_nonneg_right hbad npos.le
    dsimp [W] at h
    nlinarith only [jreal,h,hbad']
  have tail (m) (hm : ⌈2*W⌉₊≤m) : primeSample g W P m=0 := by
    have h : 2*W≤(m:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    simp [primeSample, gs _ ((le_div_iff₀ wp).mpr h)]
  have enum := enumerate_sieve_row N e (packetSteps N e X) ⌈2*W⌉₊ ep cop u (primeSample g W P) cut tail
  refine enum.trans ?_
  apply packet_sieve_grid_identity
  · exact Nat.pos_of_ne_zero (NeZero.ne N)
  · exact hx
  · intro p h
    have eb := Nat.le_of_dvd hM ed
    exact ⟨fun hd => (Nat.not_le_of_gt (eb.trans_lt (hp p h).1)) (Nat.le_of_dvd ep hd),
      fun hd => (Nat.not_le_of_gt (hp p h).2) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hd)⟩

/-- Uniform first-derivative cancellation of the rough prime band above the critical height. -/
theorem high_rough_prime_packet (N M Q : ℕ) (hN : 2≤N) (hM : 0<M) (hQ : 0<Q)
    (hc : M.Coprime N) (hm : (M:ℝ)≤(N:ℝ)^((1:ℝ)/100000))
    (X : ℝ) (hx : (N:ℝ)^((1:ℝ)/1000)≤X) (hq : (Q:ℝ)≤N*X^((13:ℝ)/20))
    (P : Finset Nat.Primes) (hp : ∀ p ∈ P, N<p.val ∧ Real.sqrt X≤p.val ∧ p.val≤Q)
    (g v : ℝ → ℂ) (hv : MemLp v 2 volume)
    (hg : ∀ a b, a≤b → g b-g a=∫ x in a..b, v x) (unit : (∫ x, ‖v x‖^2) ≤ 1)
    (gs : ∀ x, x≤1 ∨ 2≤x → g x=0) (u v₀ : ZMod N) :
    ‖roughPrimePacket g ((N:ℝ)^2*X) M P u - roughPrimePacket g ((N:ℝ)^2*X) M P v₀‖ /
      ((N:ℝ)*Real.sqrt X) ≤ 4100000*(N:ℝ)^((-1:ℝ)/200000) := by
  classical
  let _ : NeZero N := ⟨by omega⟩
  have np : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have n1 : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  have q1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have x1 := (Real.one_le_rpow n1 (by norm_num : 0≤(1:ℝ)/1000)).trans hx
  have xp : 0<X := by linarith
  have mn : (M:ℝ)≤N := hm.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le n1 (by norm_num : (1:ℝ)/100000≤1))
  have mnat : M≤N := by exact_mod_cast mn
  have mx : (M:ℝ)≤N*X := mn.trans (by nlinarith [mul_nonneg np.le (sub_nonneg.mpr x1)])
  have offset (b : ZMod N) (e : ℕ) :
      0≤((e*cofactorClass b e:ℕ):ℝ)/((N:ℝ)^2*X) ∧
      ((e*cofactorClass b e:ℕ):ℝ)/((N:ℝ)^2*X)≤packetStride N e X := by
    have lt : cofactorClass b e<N := ZMod.val_lt _
    constructor
    · positivity
    · unfold packetStride
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have h : (cofactorClass b e:ℝ)≤N := by exact_mod_cast lt.le
      calc
        _ ≤ (e:ℝ)*N*(N*X) := by gcongr
        _ = _ := by ring
  let C := Real.log (2*Q)
  have budget : 0≤C := Real.log_nonneg (by linarith)
  -- The row bound sums absolute values over e, so it absorbs the Möbius signs.
  have rows := variable_height_energy_band N Q M X x1 hN hQ hq mx P M.divisors
    (fun p h => (hp p h).2) (fun e h => ⟨Nat.pos_of_mem_divisors h, Nat.le_of_dvd hM (Nat.dvd_of_mem_divisors h)⟩)
    g v hv hg unit gs (fun _ p => (Real.log p.val:ℂ)) C budget
    (fun _ _ p h => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast p.property.pos))]
      apply Real.log_le_log (by exact_mod_cast p.property.pos)
      linarith [show (p.val:ℝ)≤Q by exact_mod_cast (hp p h).2.2])
    (fun e p => -(cofactorClass u e:ZMod p.val)*(N:ZMod p.val)⁻¹)
    (fun e p => -(cofactorClass v₀ e:ZMod p.val)*(N:ZMod p.val)⁻¹)
    (fun e => ((e*cofactorClass v₀ e:ℕ):ℝ)/((N:ℝ)^2*X))
    (fun e => ((e*cofactorClass u e:ℕ):ℝ)/((N:ℝ)^2*X))
    (fun e _ => ⟨(offset _ e).1,(offset _ e).2,offset _ e⟩)
  have expand := rough_packet_expansion N M hM hc g X xp (fun x h => gs x (.inr h)) P
    (fun p h => ⟨mnat.trans_lt (hp p h).1, (hp p h).1⟩)
  rw [expand u, expand v₀, ← sum_sub_distrib]
  refine le_trans ?_ (rows.trans (absorb_packet_log n1 hx q1 hq (by positivity) hm))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro e _
  rw [← mul_sub, norm_mul]
  have hμ : ‖(μ e:ℂ)‖≤1 := by
    rcases ArithmeticFunction.moebius_eq_or e with h | h | h <;> simp [h]
  exact (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans_eq (one_mul _)

#print axioms high_rough_prime_packet

end HypothesisS
