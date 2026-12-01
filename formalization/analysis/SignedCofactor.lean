module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.NumberTheory.Chebyshev
public import MixedPrimeBand

/-! Signed divisor rows for the prime mark in a critical cofactor interval. -/
public section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace HypothesisS

@[expose] def gridCount {N : ℕ} (a b c : ℕ) (u : ZMod N) : ℕ :=
  ((Ioc a b).filter (fun k : ℕ => (c:ZMod N)*k=u)).card

theorem grid_count_difference {N : ℕ} (hn : 0<N) (a b c : ℕ)
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    |(gridCount a b c u:ℝ)-gridCount a b c v| ≤ 1 := by
  let _ : NeZero N := ⟨hn.ne'⟩
  by_cases hc : IsUnit (c:ZMod N)
  · obtain ⟨t,ht⟩ := hc
    let r (z : ZMod N) := ((↑t⁻¹:ZMod N)*z-(a+1:ℕ)).val
    have row (z : ZMod N) : gridCount a b c z = (b-a)/N +
        if r z%N < (b-a)%N then 1 else 0 := by
      rw [← Nat.count_modEq_card _ hn, Nat.count_eq_card_filter_range]
      apply card_bij' (fun k _ => k-(a+1)) (fun j _ => a+1+j)
      · intro k hk; obtain ⟨hk,eq⟩ := mem_filter.mp hk
        obtain ⟨lo,hi⟩ := mem_Ioc.mp hk
        refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,Nat.cast_sub (by omega)]
        rw [← eq,← ht,← mul_assoc,Units.inv_mul,one_mul]
      · intro j hj; obtain ⟨hj,eq⟩ := mem_filter.mp hj
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by have := mem_range.mp hj; omega⟩,?_⟩
        rw [← ZMod.natCast_eq_natCast_iff] at eq
        change (j:ZMod N)=(((↑t⁻¹:ZMod N)*z-(a+1:ℕ)).val:ZMod N) at eq
        rw [ZMod.natCast_zmod_val] at eq
        push_cast at eq ⊢
        rw [eq,← ht]; ring_nf; simp
      · intro k hk; have := (mem_Ioc.mp (mem_filter.mp hk).1).1; omega
      · intro j _; omega
    rw [row u,row v]; split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  · have empty (z : ZMod N) (hz : IsUnit z) : gridCount a b c z=0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro k hk
      have eq := (mem_filter.mp hk).2
      exact hc (isUnit_of_mul_isUnit_left (show IsUnit ((c:ZMod N)*k) by rw [eq]; exact hz))
    rw [empty u hu,empty v hv]; norm_num

#print axioms grid_count_difference

/-- Candidate large factors when the cofactor is q and the product lies in (A,B]. -/
@[expose] def classFactors {N : ℕ} (A B q : ℕ) (u : ZMod N) : Finset ℕ :=
  (Ioc (A/q) (B/q)).filter (fun n : ℕ => (q:ZMod N)*n=u)

/-- Reindex an arbitrary weight on multiples of a fixed divisor in a residue class. -/
theorem cofactor_divisor_row {α : Type*} [AddCommMonoid α] {N : ℕ} (A B q d : ℕ) (hd : 0<d) (u : ZMod N) (f : ℕ → α) :
    (∑ n ∈ (classFactors A B q u).filter (fun n => d∣n), f (n/d)) =
      ∑ k ∈ (Ioc (A/q/d) (B/q/d)).filter (fun k : ℕ => ((q*d:ℕ):ZMod N)*k=u), f k := by
  apply sum_bij' (fun n _ => n/d) (fun k _ => k*d)
  · intro n hn; obtain ⟨hn,dv⟩ := mem_filter.mp hn
    obtain ⟨bound,eq⟩ := mem_filter.mp hn; obtain ⟨lo,hi⟩ := mem_Ioc.mp bound
    have fac := Nat.div_mul_cancel dv
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by simpa [fac] using lo),
      Nat.div_le_div_right hi⟩,?_⟩
    rw [← Nat.cast_mul,show q*d*(n/d)=q*n by rw [mul_assoc,Nat.mul_comm d,fac], Nat.cast_mul,eq]
  · intro k hk; obtain ⟨hk,eq⟩ := mem_filter.mp hk; obtain ⟨lo,hi⟩ := mem_Ioc.mp hk
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp lo,
      (Nat.le_div_iff_mul_le hd).mp hi⟩,?_⟩,dvd_mul_left d k⟩
    push_cast at eq ⊢; simpa [mul_assoc,mul_left_comm,mul_comm] using eq
  · intro n hn; exact Nat.div_mul_cancel (mem_filter.mp hn).2
  · intro k _; exact Nat.mul_div_cancel _ hd
  · intro _ _; rfl

#print axioms cofactor_divisor_row

private lemma divisor_class_count {N : ℕ} (A B q d : ℕ) (hd : 0<d) (u : ZMod N) :
    ((classFactors A B q u).filter (fun n => d∣n)).card =
      gridCount (A/q/d) (B/q/d) (q*d) u := by
  have eq := cofactor_divisor_row A B q d hd u (fun _ => (1:ℝ))
  simpa [gridCount] using eq

/-- The contribution of divisors above D in the logarithmic Möbius formula. -/
noncomputable def longLogDivisors (D n : ℕ) : ℝ :=
  -∑ d ∈ n.divisors.filter (fun d => D<d), (μ d:ℝ)*Real.log d

private noncomputable def shortLogDivisors (D n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, if d∣n then (μ d:ℝ)*Real.log d else 0

private lemma mangoldt_split (D n : ℕ) (hn : 0<n) :
    vonMangoldt n = longLogDivisors D n-shortLogDivisors D n := by
  let w (d : ℕ) := (μ d:ℝ)*Real.log d
  have eq : (Icc 1 D).filter (fun d => d∣n) = n.divisors.filter (fun d => ¬ D<d) := by
    ext d; simp only [mem_filter,mem_Icc,Nat.mem_divisors,not_lt]
    constructor
    · rintro ⟨⟨_,le⟩,dv⟩; exact ⟨⟨dv,hn.ne'⟩,le⟩
    · rintro ⟨⟨dv,_⟩,le⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos dv hn,le⟩,dv⟩
  have split := n.divisors.sum_filter_add_sum_filter_not (fun d => D<d) w
  have mu := sum_moebius_mul_log_eq (n:=n)
  dsimp only [longLogDivisors,shortLogDivisors]; rw [← sum_filter,eq]; dsimp [w] at split
  change (∑ d ∈ n.divisors,(μ d:ℝ)*Real.log d) = -vonMangoldt n at mu
  linarith


/-- A factor sum on the actual product interval in a single residue class. -/
@[expose] noncomputable def cofactorClassSum {N : ℕ} (A B : ℕ) (Q : Finset ℕ) (u : ZMod N)
    (f : ℕ → ℝ) : ℝ := ∑ q ∈ Q, ∑ n ∈ classFactors A B q u, f n

private lemma short_class_difference {N : ℕ} (hn : 0<N) (A B D : ℕ) (Q : Finset ℕ)
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    |cofactorClassSum A B Q u (shortLogDivisors D)-cofactorClassSum A B Q v (shortLogDivisors D)| ≤
      Q.card*D*Real.log D := by
  classical
  let w (d : ℕ) := (μ d:ℝ)*Real.log d
  have row (q : ℕ) (z : ZMod N) :
      (∑ n ∈ classFactors A B q z, shortLogDivisors D n) =
        ∑ d ∈ Icc 1 D, (gridCount (A/q/d) (B/q/d) (q*d) z:ℝ)*w d := by
    simp only [shortLogDivisors]; rw [sum_comm]; apply sum_congr rfl; intro d hd
    rw [← sum_filter,sum_const,nsmul_eq_mul,divisor_class_count A B q d (mem_Icc.mp hd).1 z]
  dsimp only [cofactorClassSum]; simp_rw [row]; rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ Q, |(∑ d ∈ Icc 1 D, (gridCount (A/q/d) (B/q/d) (q*d) u:ℝ)*w d)-
        ∑ d ∈ Icc 1 D, (gridCount (A/q/d) (B/q/d) (q*d) v:ℝ)*w d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Q, ∑ _d ∈ Icc 1 D, Real.log D := by
      apply sum_le_sum; intro q _; rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_); intro d hd
      rw [← sub_mul,abs_mul]; dsimp only [w]; rw [abs_mul,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hd).1))]
      have mu : |(μ d:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=d)
      calc
        _ ≤ 1*(1*Real.log d) := by
          gcongr
          exact grid_count_difference hn _ _ _ u v hu hv
        _ ≤ _ := by simpa using (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hd).1 : 0<(d:ℝ))
          (by exact_mod_cast (mem_Icc.mp hd).2))
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The logarithmic weight of an ordinary prime mark. -/
@[expose] noncomputable def ordinaryMark (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

/-- Restrict the lower endpoint separately for each cofactor. -/
@[expose] noncomputable def cofactorSliceSum {N : ℕ} (lo : ℕ → ℕ) (B : ℕ) (Q : Finset ℕ)
    (u : ZMod N) (f : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ n ∈ classFactors (lo q) B q u, f n

/-- The excess von Mangoldt mass is nonnegative and bounded uniformly in a unit class. -/
theorem cofactor_prime_power_loss {N : ℕ} (hn : 0<N) (lo : ℕ → ℕ) (B X : ℕ) (hx : 1≤X)
    (Q : Finset ℕ) (qr : ∀ q ∈ Q, q<N ∧ B/q≤X) (u : ZMod N) (hu : IsUnit u) :
    0 ≤ (cofactorSliceSum lo B Q u vonMangoldt-cofactorSliceSum lo B Q u ordinaryMark) ∧
    (cofactorSliceSum lo B Q u vonMangoldt-cofactorSliceSum lo B Q u ordinaryMark) ≤
      2*Real.sqrt X*Real.log X := by
  classical
  let _ : NeZero N := ⟨hn.ne'⟩
  let loss (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n
  have nn (n : ℕ) : 0≤loss n := by dsimp [loss]; split_ifs <;> simp [vonMangoldt_nonneg]
  have diff (n : ℕ) : vonMangoldt n-ordinaryMark n=loss n := by
    dsimp [ordinaryMark,loss]; split_ifs with h
    · simp [vonMangoldt_apply_prime h]
    · simp
  have eq : (cofactorSliceSum lo B Q u vonMangoldt-cofactorSliceSum lo B Q u ordinaryMark)=
      ∑ q ∈ Q, ∑ n ∈ classFactors (lo q) B q u, loss n := by
    dsimp only [cofactorSliceSum]; simp_rw [← sum_sub_distrib]; simp only [diff]
  rw [eq]; refine ⟨sum_nonneg (fun _ _ => sum_nonneg (fun n _ => nn n)),?_⟩
  let I := Ioc 0 X
  have sub (q : ℕ) (hq : q∈Q) : classFactors (lo q) B q u ⊆ I := by
    intro n h; obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp h).1
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt lo,hi.trans (qr q hq).2⟩
  have total : (∑ q ∈ Q, ∑ n ∈ classFactors (lo q) B q u, loss n) ≤ ∑ n ∈ I,loss n := by
    calc
      _ = ∑ q ∈ Q, ∑ n ∈ I, if n∈classFactors (lo q) B q u then loss n else 0 := by
        apply sum_congr rfl; intro q hq
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub q hq)]
      _ ≤ _ := by
        rw [sum_comm]; apply sum_le_sum; intro n _
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        have ct : (Q.filter (fun q => n∈classFactors (lo q) B q u)).card ≤ 1 := by
          apply card_le_one.mpr; intro a ha b hb
          obtain ⟨aq,am⟩ := mem_filter.mp ha; obtain ⟨bq,bm⟩ := mem_filter.mp hb
          have ea := (mem_filter.mp am).2; have eb := (mem_filter.mp bm).2
          have nu := isUnit_of_mul_isUnit_right (show IsUnit ((a:ZMod N)*n) by rw [ea]; exact hu)
          have same := congrArg ZMod.val (nu.mul_right_cancel (ea.trans eb.symm))
          simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (qr a aq).1,Nat.mod_eq_of_lt (qr b bq).1] using same
        simpa using mul_le_mul_of_nonneg_right (show ((Q.filter (fun q => n∈classFactors (lo q) B q u)).card:ℝ)≤1 by exact_mod_cast ct) (nn n)
  refine total.trans ?_
  have cheb := Chebyshev.psi_sub_theta_eq_sum_not_prime (X:ℝ)
  rw [Nat.floor_natCast,sum_filter] at cheb
  have same : (∑ n ∈ I, loss n)=Chebyshev.psi X-Chebyshev.theta X := by
    rw [cheb]; apply sum_congr rfl; intro n _; by_cases h : n.Prime <;> simp [loss,h]
  rw [same]; exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hx)

#print axioms cofactor_prime_power_loss

private lemma mark_row_bound {N : ℕ} (hn : 0<N) (A B D X : ℕ) (hx : 1≤X)
    (Q : Finset ℕ) (qr : ∀ q ∈ Q, q<N ∧ B/q≤X) (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    |(cofactorClassSum A B Q u ordinaryMark-cofactorClassSum A B Q v ordinaryMark)-
      (cofactorClassSum A B Q u (longLogDivisors D)-cofactorClassSum A B Q v (longLogDivisors D))|
      ≤ 2*Real.sqrt X*Real.log X + Q.card*D*Real.log D := by
  have identity (z : ZMod N) : cofactorClassSum A B Q z vonMangoldt =
      cofactorClassSum A B Q z (longLogDivisors D)-cofactorClassSum A B Q z (shortLogDivisors D) := by
    dsimp [cofactorClassSum]; simp_rw [← sum_sub_distrib]; apply sum_congr rfl
    intro q _; apply sum_congr rfl; intro n h
    exact mangoldt_split D n ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp h).1).1)
  have pu := cofactor_prime_power_loss hn (fun _ => A) B X hx Q qr u hu
  have pv := cofactor_prime_power_loss hn (fun _ => A) B X hx Q qr v hv
  have sh := short_class_difference hn A B D Q u v hu hv
  dsimp only [cofactorSliceSum] at pu pv
  dsimp only [cofactorClassSum] at sh ⊢
  dsimp only [cofactorClassSum] at identity
  rw [abs_le] at sh ⊢
  constructor <;> linarith [identity u,identity v,pu.1,pu.2,pv.1,pv.2,sh.1,sh.2]

/-- Uniform in both endpoints and both unit classes. The short divisors of the large factor
can be removed from the ordinary-prime discrepancy with a power saving. -/
theorem critical_long_mark_prefix (N Y A B : ℕ) (hy : 2≤Y) (size : Y^8≤N) (height : B≤4*N^2)
    (Q : Finset ℕ) (sector : Q⊆Ioc (Y^2) (Y^4)) (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    |(cofactorClassSum A B Q u ordinaryMark-cofactorClassSum A B Q v ordinaryMark)-
      (cofactorClassSum A B Q u (longLogDivisors (Y^3))-cofactorClassSum A B Q v (longLogDivisors (Y^3)))|
      ≤ 5*(N:ℝ)/Y*Real.log (4*(N:ℝ)^2) := by
  let X := 4*N^2/Y^2
  have yp : 0<Y := by omega
  have y4 : Y^4<N := (Nat.pow_lt_pow_right (by omega : 1<Y) (by decide : 4<8)).trans_le size
  have yn := (Nat.le_self_pow (by decide : (4:ℕ)≠0) Y).trans y4.le
  have hn : 0<N := yp.trans_le yn
  have xona : 1≤X := (Nat.le_div_iff_mul_le (pow_pos yp 2)).mpr (by
    simpa using (Nat.pow_le_pow_left yn 2).trans (by omega : N^2≤4*N^2))
  have qr (q : ℕ) (hq : q∈Q) : q<N ∧ B/q≤X := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (sector hq)
    exact ⟨hi.trans_lt y4,(Nat.div_le_div_right height).trans (Nat.div_le_div_left lo.le (pow_pos yp 2))⟩
  have raw := mark_row_bound hn A B (Y^3) X xona Q qr u v hu hv
  have yr : 0<(Y:ℝ) := by exact_mod_cast yp
  have cap : (X:ℝ)*(Y:ℝ)^2≤4*(N:ℝ)^2 := by exact_mod_cast Nat.div_mul_le_self (4*N^2) (Y^2)
  have root : Real.sqrt X≤2*(N:ℝ)/Y := by
    apply (le_div_iff₀ yr).mpr
    have sqr := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)
    have sqbound : (Real.sqrt X*(Y:ℝ))^2≤(2*(N:ℝ))^2 := by rw [mul_pow,sqr]; nlinarith only [cap]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp sqbound
  have logX : Real.log X≤Real.log (4*(N:ℝ)^2) := Real.log_le_log
    (by exact_mod_cast xona : 0<(X:ℝ)) (by exact_mod_cast Nat.div_le_self (4*N^2) (Y^2))
  have cube : Y^3≤N := (Nat.pow_le_pow_right yp (by decide : 3≤8)).trans size
  have nc : N≤4*N^2 := by nlinarith
  have logD : Real.log (Y^3:ℕ)≤Real.log (4*(N:ℝ)^2) := Real.log_le_log
    (by exact_mod_cast pow_pos yp 3) (by exact_mod_cast cube.trans nc)
  have card : Q.card≤Y^4 := (card_le_card sector).trans (by simp)
  have coeff : (Q.card:ℝ)*((Y^3:ℕ):ℝ)≤(N:ℝ)/Y := by
    apply (le_div_iff₀ yr).mpr
    exact_mod_cast (calc Q.card*Y^3*Y ≤ Y^4*Y^3*Y := by gcongr
                         _ = Y^8 := by ring
                         _ ≤ N := size)
  refine raw.trans ?_
  calc
    _ ≤ 2*(2*(N:ℝ)/Y)*Real.log (4*(N:ℝ)^2) + ((N:ℝ)/Y)*Real.log (4*(N:ℝ)^2) := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_left root (by norm_num)) logX
          (Real.log_nonneg (by exact_mod_cast xona)) (by positivity)
      · exact mul_le_mul coeff logD (Real.log_nonneg (by exact_mod_cast pow_pos yp 3)) (by positivity)
    _ = _ := by ring

#print axioms critical_long_mark_prefix

open MeasureTheory

/-- Test a real arithmetic weight in a single class at the product height W. -/
@[expose] noncomputable def testedCofactorSum {N : ℕ} (B : ℕ) (W : ℝ) (Q : Finset ℕ) (u : ZMod N)
    (g : ℝ → ℂ) (w : ℕ → ℝ) : ℂ :=
  ∑ q ∈ Q, ∑ n ∈ classFactors 0 B q u, g ((q:ℝ)*n/W) * (w n:ℂ)

/-- The physical weighted sum, with the ordinary prime weight minus its long-divisor model. -/
noncomputable def weightedMarkError {N : ℕ} (B D : ℕ) (W : ℝ) (Q : Finset ℕ) (u : ZMod N)
    (g : ℝ → ℂ) : ℂ :=
  testedCofactorSum B W Q u g (fun n => ordinaryMark n-longLogDivisors D n)

private lemma prefix_expansion {N : ℕ} (B : ℕ) (w : ℕ → ℝ) (W : ℝ) (Q : Finset ℕ)
    (pos : ∀ q ∈ Q,0<q) (u : ZMod N) (g : ℝ → ℂ) (right : g ((B+1:ℕ)/W)=0) :
    testedCofactorSum B W Q u g w =
      ∑ j ∈ range (B+1), (g ((j:ℝ)/W)-g ((j+1:ℕ)/W)) *
        ((cofactorClassSum 0 j Q u w:ℝ):ℂ) := by
  classical
  let f (j : ℕ) := g ((j:ℝ)/W)
  let c (j : ℕ) := f j-f (j+1)
  have expansion (m : ℕ) (hm : m≤B) : f m=∑ j ∈ range (B+1), if m≤j then c j else 0 := by
    have eq : (range (B+1)).filter (fun j => m≤j)=Ico m (B+1) := by ext j; simp [and_comm]
    rw [← sum_filter,eq,sum_Ico_eq_sub _ (by omega)]
    have tel (k : ℕ) : (∑ j ∈ range k, c j)=f 0-f k := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ,ih]; dsimp [c]; ring
    rw [tel,tel,show f (B+1)=0 from right]; abel
  have cut (q j : ℕ) (hq : q∈Q) (hj : j≤B) :
      (classFactors 0 B q u).filter (fun n => q*n≤j)=classFactors 0 j q u := by
    ext n; simp only [classFactors,mem_filter,mem_Ioc]
    have ord := Nat.le_div_iff_mul_le (k:=q) (x:=n) (y:=j) (pos q hq)
    have bound := Nat.div_le_div_right (c:=q) hj
    rw [Nat.mul_comm q n,← ord]
    constructor
    · rintro ⟨⟨⟨lo,_⟩,eq⟩,le⟩; exact ⟨⟨lo,le⟩,eq⟩
    · rintro ⟨⟨lo,le⟩,eq⟩; exact ⟨⟨⟨lo,le.trans bound⟩,eq⟩,le⟩
  change (∑ q ∈ Q, ∑ n ∈ classFactors 0 B q u, g ((q:ℝ)*n/W)*(w n:ℂ)) =
    ∑ j ∈ range (B+1), c j * ((cofactorClassSum 0 j Q u w:ℝ):ℂ)
  calc
    _ = ∑ q ∈ Q, ∑ n ∈ classFactors 0 B q u,
        ∑ j ∈ range (B+1), if q*n≤j then c j*(w n:ℂ) else 0 := by
      apply sum_congr rfl; intro q hq; apply sum_congr rfl; intro n hn
      have lim := (Nat.le_div_iff_mul_le (pos q hq)).mp (mem_Ioc.mp (mem_filter.mp hn).1).2
      rw [← Nat.cast_mul,show g ((↑(q*n):ℝ)/W)=f (q*n) by rfl,expansion _ (by simpa [mul_comm] using lim),sum_mul]
      apply sum_congr rfl; intro j _; split_ifs <;> simp
    _ = _ := by
      simp_rw [sum_comm (s:=classFactors 0 B _ u) (t:=range (B+1))]
      rw [sum_comm]; apply sum_congr rfl; intro j hj
      dsimp [cofactorClassSum]; push_cast; rw [mul_sum]; apply sum_congr rfl; intro q hq
      rw [← sum_filter,cut q j hq (by have := mem_range.mp hj; omega),mul_sum]

/-- Uniform sharp prefix control transfers to all first-derivative tests. -/
theorem cofactor_energy_of_prefix {N : ℕ} (B : ℕ) (W : ℝ) (w1 : 1≤W)
    (edge : 2*W≤(B+1:ℕ) ∧ ((B+1:ℕ):ℝ)≤3*W) (Q : Finset ℕ)
    (pos : ∀ q ∈ Q, 0<q) (u v : ZMod N) (f : ℕ → ℝ) (C : ℝ) (hc : 0≤C)
    (bounds : ∀ j≤B, |cofactorClassSum 0 j Q u f-cofactorClassSum 0 j Q v f|≤C)
    (g h : ℝ → ℂ) (hh : MemLp h 2 volume)
    (primitive : ∀ a b, a≤b → g b-g a=∫ x in a..b,h x) (support : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖h x‖^2)≤1) :
    ‖testedCofactorSum B W Q u g f-testedCofactorSum B W Q v g f‖≤2*C := by
  classical
  let T := B+1
  let c (j : ℕ) := g ((j:ℝ)/W)-g ((j+1:ℕ)/W)
  have wp : 0<W := by linarith
  have tr : (T:ℝ)≤3*W := edge.2
  have right : g ((B+1:ℕ)/W)=0 := support _ ((le_div_iff₀ wp).mpr edge.1)
  have mass : (∑ j ∈ range T, ‖c j‖)≤2 := by
    have inc := sampled_shift_energy g h hh primitive T 0 (1/W) (1/W) (by positivity) le_rfl
    have same (j : ℕ) : ‖g (0+j*(1/W)+1/W)-g (0+j*(1/W))‖=‖c j‖ := by
      dsimp only [c]; rw [norm_sub_rev, zero_add, ← div_eq_mul_one_div, Nat.cast_add_one]
      rw [add_div, one_div]
    simp_rw [same] at inc
    have cs := sq_sum_le_card_mul_sum_sq (s:=range T) (f:=fun j => ‖c j‖)
    rw [card_range] at cs
    have h1 := mul_le_mul_of_nonneg_left unit (by positivity : 0≤1/W)
    have le := cs.trans (mul_le_mul_of_nonneg_left (inc.trans h1) (Nat.cast_nonneg T))
    have scaled := (div_le_iff₀ wp).mpr tr
    rw [mul_one] at le; rw [← div_eq_mul_one_div] at le
    nlinarith
  rw [prefix_expansion B f W Q pos u g right,prefix_expansion B f W Q pos v g right,← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range T, ‖c j‖*C := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_); intro j hj
      rw [← mul_sub,norm_mul]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact bounds j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right mass hc

#print axioms cofactor_energy_of_prefix

/-- The short-divisor and proper-power errors cancel on the full first-derivative unit ball
of a critical packet. -/
theorem critical_long_mark_energy (N Y : ℕ) (hy : 2≤Y) (size : Y^8≤N) (W : ℝ)
    (low : (N:ℝ)^2≤W) (high : W≤2*(N:ℝ)^2) (Q : Finset ℕ) (sector : Q⊆Ioc (Y^2) (Y^4))
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) (g h : ℝ → ℂ) (hh : MemLp h 2 volume)
    (primitive : ∀ a b, a≤b → g b-g a=∫ x in a..b,h x) (support : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖h x‖^2)≤1) :
    ‖weightedMarkError ⌊2*W⌋₊ (Y^3) W Q u g-weightedMarkError ⌊2*W⌋₊ (Y^3) W Q v g‖ /
      N ≤ 10*Real.log (4*(N:ℝ)^2)/Y := by
  let f (n : ℕ) := ordinaryMark n-longLogDivisors (Y^3) n
  have hn : 0<N := (pow_pos (by omega : 0<Y) 8).trans_le size
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have w1 : 1≤W := (show (1:ℝ)≤(N:ℝ)^2 by exact_mod_cast (by positivity : 0<N^2)).trans low
  let bd := 5*(N:ℝ)/Y*Real.log (4*(N:ℝ)^2)
  have nz : 0≤bd := by
    dsimp [bd]; apply mul_nonneg (by positivity); apply Real.log_nonneg
    exact_mod_cast (by nlinarith : 1≤4*N^2)
  have pos (q : ℕ) (hq : q∈Q) : 0<q := (Nat.zero_le _).trans_lt (mem_Ioc.mp (sector hq)).1
  have bound := cofactor_energy_of_prefix ⌊2*W⌋₊ W w1 (by
    push_cast; constructor
    · exact (Nat.lt_floor_add_one _).le
    · linarith [Nat.floor_le (by positivity : 0≤2*W)]) Q pos u v f bd nz (by
    intro j hj
    have height : ⌊2*W⌋₊≤4*N^2 := Nat.floor_le_of_le (by push_cast; linarith)
    have est := critical_long_mark_prefix N Y 0 j hy size (hj.trans height) Q sector u v hu hv
    dsimp [cofactorClassSum,f] at est ⊢; simp_rw [sum_sub_distrib]
    convert est using 2
    ring) g h hh primitive support unit
  apply (div_le_iff₀ nr).mpr
  exact bound.trans_eq (by dsimp [bd]; ring)

#print axioms critical_long_mark_energy
end HypothesisS
