module
public import CriticalRoughTail
public import SemiprimePacket
public import Mathlib.NumberTheory.Chebyshev

/-! Same-cofactor pairs in the common screened prime rows. -/
public section
open Finset ArithmeticFunction
open scoped Classical
namespace HypothesisS

private lemma rough_square_tail {Y B : ℕ} (hy : 2 ≤ Y) (S : Finset ℕ)
    (hs : ∀ t ∈ S, 1 < t ∧ Y < t.minFac ∧ t ≤ B) :
    (∑ t ∈ S, 1 / (t : ℝ)^2) ≤ (4 * Real.log 4 + 1) / (Y * Real.log Y) := by
  have yp : (1:ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  have lp := Real.log_pos yp
  have prime := prime_square_tail Y B hy (S.filter Nat.Prime) (by
    intro t ht
    obtain ⟨h,pr⟩ := mem_filter.mp ht
    exact ⟨pr, (pr.minFac_eq ▸ (hs t h).2.1), (hs t h).2.2⟩)
  have sub : S.filter (fun t => ¬t.Prime) ⊆ Ioc (Y^2) B := by
    intro t ht
    obtain ⟨h,np⟩ := mem_filter.mp ht
    obtain ⟨gt,rough,cap⟩ := hs t h
    exact mem_Ioc.mpr ⟨(Nat.pow_lt_pow_left rough (by decide : 2 ≠ 0)).trans_le
      (Nat.minFac_sq_le_self (by omega) np),cap⟩
  have tail : (∑ t ∈ Ioc (Y^2) B,1/(t:ℝ)^2) ≤ 1/(Y:ℝ)^2 := by
    by_cases h : Y^2 ≤ B
    · simpa only [Nat.cast_pow, one_div] using
        (sum_Ioc_inv_sq_le_sub (α:=ℝ) (pow_ne_zero 2 (by omega : Y ≠ 0)) h).trans
          (sub_le_self _ (by positivity))
    · rw [Ioc_eq_empty (by omega),sum_empty]; positivity
  have small := (sum_le_sum_of_subset_of_nonneg sub
    (fun t _ _ => by positivity : ∀ t ∈ Ioc (Y^2) B, t ∉ S.filter (fun t => ¬t.Prime) → 0 ≤ 1/(t:ℝ)^2)).trans tail
  rw [← S.sum_filter_add_sum_filter_not Nat.Prime]
  refine (add_le_add prime small).trans ?_
  rw [add_div]
  refine add_le_add le_rfl ?_
  apply one_div_le_one_div_of_le (mul_pos (by linarith) lp)
  rw [sq]; gcongr; linarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < (Y:ℝ))]

/-- The cofactor slice of the actual positive common row, with an arbitrary multiplier. -/
@[expose] noncomputable def screenedCofactorRow {N : ℕ} (Q Z Y : ℕ) (W : ℝ)
    (u : ZMod N) (t : ℕ) (f : ℕ × ℕ → ℂ) : ℂ :=
  ∑ x ∈ (markedTailPairs Q (max Z Y) 1 W u).filter (fun x => x.2 = t),
    (Real.log x.1 : ℂ) * f x

private lemma screened_row_bound {N Q Z Y R t : ℕ} [NeZero N] {W : ℝ}
    (hr : 2 ≤ R) (rq : R ≤ Q) (level : N*R^4 ≤ Q) (large : ⌊2*W⌋₊ ≤ Q^2)
    (u : ZMod N) (hu : IsUnit u) (tp : 0 < t) (f : ℕ × ℕ → ℂ)
    (hf : ∀ x ∈ markedTailPairs Q (max Z Y) 1 W u, ‖f x‖ ≤ 1) :
    (N.totient : ℝ) * ‖screenedCofactorRow Q Z Y W u t f‖ ≤
      16 * ⌊2*W⌋₊ * (Real.log ⌊2*W⌋₊ / Real.log ((R:ℝ)+1)) / t := by
  let B := ⌊2*W⌋₊
  let S := (markedTailPairs Q (max Z Y) 1 W u).filter (fun x => x.2 = t)
  let m (x : ℕ × ℕ) := x.1*x.2
  have props (x) (hx : x∈S) := marked_pair_properties (by norm_num : (0:ℝ)≤1) large x (mem_filter.mp hx).1
  have recover (x) (hx : x∈S) : m x / t = x.1 := by
    dsimp [m]; rw [(mem_filter.mp hx).2, Nat.mul_div_cancel _ tp]
  have inj : Set.InjOn m ↑S := by
    intro x hx y hy eq
    exact Prod.ext ((recover x hx).symm.trans ((congrArg (· / t) eq).trans (recover y hy)))
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have count := cofactor_prime_count B N R t (Nat.pos_of_ne_zero (NeZero.ne N)) hr tp u hu
    (S.image m) (· / t) (by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨cut,pr,_,_,cl,cap⟩ := props x hx
      rw [recover x hx]
      exact ⟨cap,cl,by dsimp [m]; rw [(mem_filter.mp hx).2, mul_comm],pr,rq.trans_lt cut,level.trans cut.le⟩)
  rw [card_image_of_injOn inj] at count
  have mass : ‖screenedCofactorRow Q Z Y W u t f‖ ≤ (S.card:ℝ)*Real.log B := calc
    _ ≤ ∑ x ∈ S, ‖(Real.log x.1:ℂ)*f x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ S, Real.log B := by
      apply sum_le_sum; intro x hx
      obtain ⟨_,pr,xp,_,_,cap⟩ := props x hx
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hf x (mem_filter.mp hx).1) (Real.log_natCast_nonneg _)).trans ?_
      rw [mul_one]; apply Real.log_le_log (by exact_mod_cast pr.pos)
      exact_mod_cast (Nat.le_mul_of_pos_right _ xp).trans cap
    _ = _ := by simp [nsmul_eq_mul]
  have lg : 0 < Real.log ((R:ℝ)+1) := Real.log_pos (by linarith [show (2:ℝ)≤R by exact_mod_cast hr])
  change _ ≤ 16*(B:ℝ)*(Real.log B / _)/t
  refine (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)).trans ?_
  calc
    _ = ((N.totient:ℝ)*Real.log ((R:ℝ)+1)*S.card)*(Real.log B/Real.log ((R:ℝ)+1)) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right count (div_nonneg (Real.log_natCast_nonneg _) lg.le)).trans_eq (by ring)

/-- Sum of squared two-class row amplitudes grouped by the common cofactor.
The two multipliers can depend on both the input and the individual record. -/
@[expose] noncomputable def sameCofactorEnergy {N : ℕ} (Q Z Y : ℕ) (W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (f g : ℕ → ℕ × ℕ → ℂ) : ℝ :=
  ∑ t ∈ (Ioc 1 ⌊2*W⌋₊).filter (fun t => Y < t.minFac),
    ‖∑ n ∈ I, c n * (screenedCofactorRow Q Z Y W (u n) t (f n) -
      screenedCofactorRow Q Z Y W (v n) t (g n))‖^2



/-- The screened cell profile from the preceding reduction, regrouped exactly by cofactor. -/
theorem screened_profile_by_cofactor {N Q Z Y H : ℕ} {W : ℝ} (large : ⌊2*W⌋₊ ≤ Q^2)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (y : ℝ) :
    let B := ⌊2*W⌋₊
    let b := H*N
    let z (j : ℕ) := ((j*b:ℕ):ℝ)/W
    let f (x : ℕ × ℕ) := packetStep (z (x.1*x.2/b)) y
    packetProfile (range (B/b+1)) z (signedCellMass Q (max Z Y) H 1 W I c u v) y =
      ∑ t ∈ (Ioc 1 B).filter (fun t => Y < t.minFac), ∑ n ∈ I,
        c n*(screenedCofactorRow Q Z Y W (u n) t f - screenedCofactorRow Q Z Y W (v n) t f) := by
  intro B b z f
  let S := (Ioc 1 B).filter (fun t => Y < t.minFac)
  let J := range (B/b+1)
  let row (a : ZMod N) := markedTailPairs Q (max Z Y) 1 W a
  let idx (x : ℕ × ℕ) := x.1*x.2/b
  let w (x : ℕ × ℕ) := (Real.log x.1:ℂ)*f x
  have regroup (a : ZMod N) : (∑ j ∈ J, productCellMass N H j 1 (row a)*packetStep (z j) y) =
      ∑ t ∈ S, screenedCofactorRow Q Z Y W a t f := by
    have cells (x) (hx : x∈row a) : idx x∈J :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_filter.mp hx).2.2.2.2))
    have cof (x) (hx : x∈row a) : x.2∈S := by
      obtain ⟨_,pr,_,_,_,cap⟩ := marked_pair_properties (by norm_num : (0:ℝ)≤1) large x hx
      have gt : 1<x.2 := by exact_mod_cast (mem_filter.mp hx).2.1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,(Nat.le_mul_of_pos_left _ pr.pos).trans cap⟩,
        (input_screen_product_factors a x hx).2.1⟩
    calc
      _ = ∑ j ∈ J, ∑ x ∈ (row a).filter (fun x => idx x=j), w x := by
        apply sum_congr rfl; intro j _
        simp only [productCellMass,cofactorMu_one,mul_one,sum_mul]
        apply sum_congr rfl; intro x hx
        change _ = (Real.log x.1:ℂ)*packetStep (z (idx x)) y
        rw [show idx x = j from (mem_filter.mp hx).2]
      _ = ∑ x ∈ row a, w x := sum_fiberwise_of_maps_to cells w
      _ = _ := (sum_fiberwise_of_maps_to cof w).symm
  unfold packetProfile signedCellMass
  simp_rw [sum_mul]
  rw [sum_comm (s:=range _) (t:=I),sum_comm (s:=S) (t:=I)]
  apply sum_congr rfl; intro n _
  rw [show (∑ t ∈ S,c n*(screenedCofactorRow Q Z Y W (u n) t f-screenedCofactorRow Q Z Y W (v n) t f)) =
      c n*((∑ t ∈ S,screenedCofactorRow Q Z Y W (u n) t f)-
        ∑ t ∈ S,screenedCofactorRow Q Z Y W (v n) t f) by rw [←sum_sub_distrib,mul_sum]]
  rw [←regroup,←regroup,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl; intros; ring

#print axioms screened_profile_by_cofactor

private lemma cofactor_energy_bound {N Q Z Y R : ℕ} [NeZero N] {W K : ℝ}
    (hy : 2 ≤ Y) (hr : 2 ≤ R) (rq : R ≤ Q) (level : N*R^4 ≤ Q)
    (large : ⌊2*W⌋₊ ≤ Q^2)
    (cost : 16 * (⌊2*W⌋₊ : ℝ) * (Real.log ⌊2*W⌋₊ / Real.log ((R:ℝ)+1)) ≤ K)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N)
    (hu : ∀ n ∈ I, IsUnit (u n)) (hv : ∀ n ∈ I, IsUnit (v n))
    (f g : ℕ → ℕ × ℕ → ℂ)
    (hf : ∀ n ∈ I, ∀ x ∈ markedTailPairs Q (max Z Y) 1 W (u n), ‖f n x‖ ≤ 1)
    (hg : ∀ n ∈ I, ∀ x ∈ markedTailPairs Q (max Z Y) 1 W (v n), ‖g n x‖ ≤ 1) :
    (N.totient:ℝ)^2 * sameCofactorEnergy Q Z Y W I c u v f g ≤
      (2*K*(∑ n ∈ I, ‖c n‖))^2 * ((4*Real.log 4+1)/(Y*Real.log Y)) := by
  let S := (Ioc 1 ⌊2*W⌋₊).filter (fun t => Y < t.minFac)
  let a (n t : ℕ) := screenedCofactorRow Q Z Y W (u n) t (f n)
  let b (n t : ℕ) := screenedCofactorRow Q Z Y W (v n) t (g n)
  let M := 2*K*(∑ n ∈ I, ‖c n‖)
  have slice (t) (ht : t∈S) :
      (N.totient:ℝ)*‖∑ n ∈ I,c n*(a n t-b n t)‖ ≤ M/t := by
    have gt := (mem_Ioc.mp (mem_filter.mp ht).1).1
    have tp : 0<t := by omega
    have per (n) (hn : n∈I) : (N.totient:ℝ)*‖a n t-b n t‖ ≤ K/t+K/t := by
      have bound := mul_le_mul_of_nonneg_left (norm_sub_le (a n t) (b n t)) (Nat.cast_nonneg N.totient (α:=ℝ))
      rw [mul_add] at bound
      have cut := div_le_div_of_nonneg_right cost (Nat.cast_nonneg (α:=ℝ) t)
      exact bound.trans (add_le_add ((screened_row_bound hr rq level large _ (hu n hn) tp _ (hf n hn)).trans cut)
        ((screened_row_bound hr rq level large _ (hv n hn) tp _ (hg n hn)).trans cut))
    calc
      _ ≤ (N.totient:ℝ)*(∑ n ∈ I, ‖c n*(a n t-b n t)‖) := by gcongr; exact norm_sum_le _ _
      _ = ∑ n ∈ I, ‖c n‖*((N.totient:ℝ)*‖a n t-b n t‖) := by simp only [mul_sum,norm_mul]; apply sum_congr rfl; intros; ring
      _ ≤ ∑ n ∈ I, ‖c n‖*(K/t+K/t) := sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (per n hn) (norm_nonneg _))
      _ = _ := by rw [←sum_mul]; dsimp only [M]; ring
  change (N.totient:ℝ)^2*(∑ t ∈ S, ‖∑ n ∈ I,c n*(a n t-b n t)‖^2) ≤ M^2*_
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ S, M^2*(1/(t:ℝ)^2) := by
      apply sum_le_sum; intro t ht
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) (slice t ht) 2).trans_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact rough_square_tail hy S (fun t ht => ⟨(mem_Ioc.mp (mem_filter.mp ht).1).1,
        (mem_filter.mp ht).2,(mem_Ioc.mp (mem_filter.mp ht).1).2⟩)

private lemma projected_weight_sum (Y : ℕ) (I : Finset ℕ) (sub : I ⊆ Ioc 0 Y) :
    (∑ n ∈ I, vonMangoldt n / Real.sqrt n) ≤ 12*(Real.log 4+4)*Real.sqrt Y := by
  let C := Real.log 4+4
  let w (n : ℕ) := vonMangoldt n / Real.sqrt n
  have cp : 0 ≤ C := by dsimp [C]; positivity
  have wn (n : ℕ) : 0 ≤ w n := div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have dyad (k : ℕ) : (∑ n ∈ Ioc 0 (2^k), w n) ≤ 6*C*Real.sqrt (2^k:ℕ) := by
    induction k with
    | zero =>
      have singleton : Ioc (0:ℕ) 1 = {1} := by decide
      simp [w,singleton]; exact cp
    | succ k ih =>
      let a := 2^k
      have ap : 0<a := pow_pos (by decide) _
      have ar : 0<(a:ℝ) := by exact_mod_cast ap
      have sr := Real.sqrt_pos.mpr ar
      have union : Ioc 0 a ∪ Ioc a (2*a) = Ioc 0 (2*a) := by ext n; simp only [mem_union,mem_Ioc]; omega
      have dis : Disjoint (Ioc 0 a) (Ioc a (2*a)) := disjoint_left.mpr (by intro n h1 h2; exact (mem_Ioc.mp h2).1.not_ge (mem_Ioc.mp h1).2)
      have cheb := Chebyshev.psi_le_const_mul_self (x:=((2*a:ℕ):ℝ)) (by positivity)
      simp only [Chebyshev.psi,Nat.floor_natCast] at cheb
      have hi : (∑ n ∈ Ioc a (2*a), w n) ≤ 2*C*Real.sqrt a := calc
        _ ≤ ∑ n ∈ Ioc a (2*a), vonMangoldt n / Real.sqrt a := by
          apply sum_le_sum; intro n hn; apply div_le_div_of_nonneg_left vonMangoldt_nonneg sr
          exact Real.sqrt_le_sqrt (by exact_mod_cast (mem_Ioc.mp hn).1.le)
        _ ≤ (∑ n ∈ Ioc 0 (2*a), vonMangoldt n) / Real.sqrt a := by
          rw [←sum_div]; apply div_le_div_of_nonneg_right _ sr.le
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
          intro n hn; exact mem_Ioc.mpr ⟨ap.trans (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
        _ ≤ _ := by
          apply (div_le_iff₀ sr).mpr
          refine cheb.trans_eq ?_
          push_cast; rw [mul_assoc _ (Real.sqrt _) _, ←sq, Real.sq_sqrt ar.le]; dsimp only [C]; ring
      have scale : 4*Real.sqrt a ≤ 3*Real.sqrt (2*(a:ℝ)) := by
        apply le_of_sq_le_sq _ (by positivity)
        nlinarith only [Real.sq_sqrt ar.le, Real.sq_sqrt (by positivity : 0≤2*(a:ℝ)), ar.le]
      rw [pow_succ, Nat.mul_comm _ 2, ←union, sum_union dis, Nat.cast_mul, Nat.cast_ofNat]
      change (∑ n ∈ Ioc 0 a, w n) ≤ 6*C*Real.sqrt a at ih
      linarith only [add_le_add ih hi, mul_le_mul_of_nonneg_left scale cp]
  by_cases yp : Y=0
  · subst Y; simp_all
  let k := Nat.log 2 Y
  have low : 2^k ≤ Y := Nat.pow_log_le_self 2 yp
  have high : Y ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) Y).le
  have inc : I ⊆ Ioc 0 (2^(k+1)) := fun n h => mem_Ioc.mpr ⟨(mem_Ioc.mp (sub h)).1,(mem_Ioc.mp (sub h)).2.trans high⟩
  refine (sum_le_sum_of_subset_of_nonneg inc (fun n _ _ => wn n)).trans ((dyad (k+1)).trans ?_)
  have scale : Real.sqrt ((2^(k+1):ℕ):ℝ) ≤ 2*Real.sqrt Y := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [pow_succ,Nat.cast_mul,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have low' : ((2^k:ℕ):ℝ) ≤ Y := by exact_mod_cast low
    push_cast at *; linarith only [low',Nat.cast_nonneg (α:=ℝ) Y]
  dsimp only [C] at cp ⊢
  nlinarith only [mul_le_mul_of_nonneg_left scale (mul_nonneg (by norm_num : (0:ℝ)≤6) cp)]

/-- Pointwise same-cofactor energy for the projected small-input weights.
Valid for every unit-class pair up to the top critical height. -/
theorem projected_same_cofactor_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (X W : ℝ) (Z Y : ℕ),
    4 ≤ X → X^1000 = N → 1 ≤ W → W ≤ X^2001 → 2 ≤ Y →
    let Q := ⌊2*X^1002⌋₊
    ∀ (I : Finset ℕ), I ⊆ Ioc 0 Y → ∀ (c : ℕ → ℂ),
    (∀ n ∈ I, ‖c n‖ ≤ vonMangoldt n / Real.sqrt n) →
    ∀ u v : ℕ → ZMod N, (∀ n ∈ I, IsUnit (u n)) → (∀ n ∈ I, IsUnit (v n)) →
    ∀ f g : ℕ → ℕ × ℕ → ℂ,
    (∀ n ∈ I, ∀ x ∈ markedTailPairs Q (max Z Y) 1 W (u n), ‖f n x‖ ≤ 1) →
    (∀ n ∈ I, ∀ x ∈ markedTailPairs Q (max Z Y) 1 W (v n), ‖g n x‖ ≤ 1) →
    ((N.totient:ℝ)/N)^2 * sameCofactorEnergy Q Z Y W I c u v f g / W ≤
      C * W / ((N:ℝ)^2 * Real.log Y) := by
  let D := 2*128128*(12*(Real.log 4+4))
  refine ⟨D^2*(4*Real.log 4+1),by dsimp [D]; positivity,?_⟩
  intro N inst X W Z Y x4 scale w1 wh hy Q I sub c hc u v hu hv f g hf hg
  let R := ⌊Real.sqrt X⌋₊
  let B := ⌊2*W⌋₊
  have xp : 0<X := by linarith
  have x2 : 2≤X := by linarith
  have wp : 0<W := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have yp : (1:ℝ)<Y := by exact_mod_cast (by omega : 1<Y)
  have lp := Real.log_pos yp
  have hr : 2≤R := Nat.le_floor (by norm_num; exact (Real.le_sqrt (by norm_num) xp.le).mpr (by linarith))
  have rr : (R:ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg _)
  have level : N*R^4 ≤ Q := by
    apply Nat.le_floor
    push_cast; rw [←scale]
    have lev := pow_le_pow_left₀ (Nat.cast_nonneg R (α:=ℝ)) rr 4
    rw [show 4=2*2 by decide, pow_mul (Real.sqrt X), Real.sq_sqrt xp.le] at lev
    calc
      _ ≤ X^1000*X^2 := mul_le_mul_of_nonneg_left lev (by positivity)
      _ ≤ _ := by rw [←pow_add]; norm_num; linarith only [pow_pos xp 1002]
  have rq : R ≤ Q := (Nat.le_self_pow (by decide : 4≠0) R).trans
    ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne N))).trans level)
  have lg : 0<Real.log ((R:ℝ)+1) := Real.log_pos (by linarith [show (2:ℝ)≤R by exact_mod_cast hr])
  have bl : 1 ≤ B := Nat.le_floor (by push_cast; linarith)
  have bb : (B:ℝ) ≤ 2*W := Nat.floor_le (by positivity)
  have bpow : (B:ℝ) ≤ X^2002 := bb.trans ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring))
  have lB := Real.log_le_log (by exact_mod_cast bl : 0<(B:ℝ)) bpow
  rw [Real.log_pow] at lB
  have lR := Real.log_le_log (Real.sqrt_pos.mpr xp) (Nat.lt_floor_add_one (Real.sqrt X)).le
  rw [Real.log_sqrt xp.le] at lR
  change Real.log X / 2 ≤ Real.log ((R:ℝ)+1) at lR
  have ratio : Real.log B / Real.log ((R:ℝ)+1) ≤ 4004 :=
    (div_le_iff₀ lg).mpr (by push_cast at lB; linarith only [lB,lR])
  have cost : 16*(B:ℝ)*(Real.log B / Real.log ((R:ℝ)+1)) ≤ 128128*W := calc
    _ ≤ 16*(2*W)*4004 := by gcongr
    _ = _ := by ring
  have main := cofactor_energy_bound hy hr rq level (critical_tail_cutoff x2 wp wh)
    cost I c u v hu hv f g hf hg
  have coef := (sum_le_sum hc).trans (projected_weight_sum Y I sub)
  have upper : 2*(128128*W)*(∑ n ∈ I, ‖c n‖) ≤ (D*W)*Real.sqrt Y := by
    refine (mul_le_mul_of_nonneg_left coef (by positivity : 0≤2*(128128*W))).trans_eq ?_
    dsimp [D]; ring
  have sqbound := pow_le_pow_left₀ (by positivity) upper 2
  rw [mul_pow (D*W), Real.sq_sqrt (Nat.cast_nonneg _)] at sqbound
  have bound := main.trans (mul_le_mul_of_nonneg_right sqbound
    (by positivity : 0 ≤ (4*Real.log 4+1)/((Y:ℝ)*Real.log Y)))
  rw [div_pow,div_mul_eq_mul_div]
  calc
    _ ≤ (((D*W)^2*Y)*((4*Real.log 4+1)/(Y*Real.log Y))) / N^2 / W := by gcongr
    _ = _ := by field_simp

#print axioms projected_same_cofactor_energy

private lemma sum_half_heights {U : ℝ} (J : Finset ℕ)
    (cap : ∀ j ∈ J, (2:ℝ)^((j:ℝ)/2) ≤ U) :
    (∑ j ∈ J, Real.sqrt ((2:ℝ)^((j:ℝ)/2))) ≤
      ((2:ℝ)^((1:ℝ)/4)/((2:ℝ)^((1:ℝ)/4)-1))*Real.sqrt U := by
  let a := (2:ℝ)^((1:ℝ)/4)
  have a1 : 1 < a := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ap : 0 < a := by linarith
  have power (j : ℕ) : Real.sqrt ((2:ℝ)^((j:ℝ)/2)) = a^j := by
    rw [Real.sqrt_eq_rpow, ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    dsimp only [a]; rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1; ring
  by_cases nonempty : J.Nonempty
  · let m := J.max' nonempty
    have sub : J ⊆ range (m+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_max' J j hj))
    have top := Real.sqrt_le_sqrt (cap m (max'_mem J nonempty))
    rw [power] at top
    simp_rw [power]
    refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (pow_pos ap i).le)).trans ?_
    rw [geom_sum_eq a1.ne', pow_succ]
    change _ ≤ a/(a-1)*Real.sqrt U
    calc
      _ ≤ a^m*a/(a-1) := by gcongr; linarith
      _ = a/(a-1)*a^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left top (div_nonneg ap.le (sub_nonneg.mpr a1.le))
  · rw [not_nonempty_iff_eq_empty.mp nonempty,sum_empty]
    exact mul_nonneg (div_nonneg ap.le (sub_nonneg.mpr a1.le)) (Real.sqrt_nonneg U)


private lemma packet_step_bound (x y : ℝ) : ‖packetStep x y‖ ≤ 1 := by
  let z := max 1 (min x 2)
  have lo : 1 ≤ z := le_max_left ..
  have hi : z ≤ 2 := max_le (by norm_num) (min_le_right ..)
  change ‖(if 1<y ∧ y≤z then (1:ℂ) else 0) -
    (if 1<y ∧ y≤2 then ((z-1:ℝ):ℂ) else 0)‖ ≤ 1
  by_cases h : 1<y ∧ y≤z
  · rw [ite_eq_left h,ite_eq_left ⟨h.1,h.2.trans hi⟩,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_le]; constructor <;> linarith
  · rw [ite_eq_right h]; split_ifs <;> simp only [zero_sub,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,norm_zero,zero_le_one]; rw [abs_le]; constructor <;> linarith

open MeasureTheory

/-- Normalized integrated sum of the squared cofactor profiles at the given cell positions. -/
@[expose] noncomputable def sameCofactorCellDiagonal {N : ℕ} (Q Z Y : ℕ) (W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (pos : ℕ × ℕ → ℝ) : ℝ :=
  ∫ y in Set.Ioc (1:ℝ) 2, ((N.totient:ℝ)/N)^2 * sameCofactorEnergy Q Z Y W I c u v
    (fun _ x => packetStep (pos x) y) (fun _ x => packetStep (pos x) y) / W

/-- Sum the square roots of the integrated same-cofactor diagonals on half-dyadic heights. -/
theorem projected_same_cofactor_packets :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (X U : ℝ) (Z Y : ℕ),
    4 ≤ X → X^1000 = N → 2 ≤ Y →
    let Q := ⌊2*X^1002⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    ∀ (J : Finset ℕ) (I : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ)
      (u v : ℕ → ℕ → ZMod N) (pos : ℕ → ℕ × ℕ → ℝ),
    (∀ j ∈ J, W j ≤ X^2001 ∧ W j ≤ U ∧ I j ⊆ Ioc 0 Y) →
    (∀ j ∈ J, ∀ n ∈ I j, ‖c j n‖ ≤ vonMangoldt n / Real.sqrt n ∧
      IsUnit (u j n) ∧ IsUnit (v j n)) →
    (∑ j ∈ J, Real.sqrt (sameCofactorCellDiagonal Q Z Y (W j) (I j) (c j) (u j) (v j) (pos j))) ≤
      C*Real.sqrt U / ((N:ℝ)*Real.sqrt (Real.log Y)) := by
  obtain ⟨K,kp,bound⟩ := projected_same_cofactor_energy
  let a := (2:ℝ)^((1:ℝ)/4)
  have a1 : 1 < a := Real.one_lt_rpow (by norm_num) (by norm_num)
  refine ⟨Real.sqrt K*(a/(a-1)),mul_pos (Real.sqrt_pos.mpr kp) (div_pos (by linarith) (by linarith)),?_⟩
  intro N inst X U Z Y x4 scale hy Q W J I c u v pos caps vals
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have lp := Real.log_pos (show (1:ℝ)<Y by exact_mod_cast (by omega : 1<Y))
  let B := Real.sqrt K / ((N:ℝ)*Real.sqrt (Real.log Y))
  have each (j) (hj : j∈J) :
      sameCofactorCellDiagonal Q Z Y (W j) (I j) (c j) (u j) (v j) (pos j) ≤
        K*W j/((N:ℝ)^2*Real.log Y) := by
    let M := K*W j/((N:ℝ)^2*Real.log Y)
    have w1 : 1 ≤ W j := Real.one_le_rpow (by norm_num) (by positivity)
    have posW : 0 ≤ W j := zero_le_one.trans w1
    unfold sameCofactorCellDiagonal
    calc
      _ ≤ ∫ _y in Set.Ioc (1:ℝ) 2, M := by
        apply setIntegral_mono_of_nonneg
        · intro y _; unfold sameCofactorEnergy; positivity
        · intro y _
          apply bound N X (W j) Z Y x4 scale w1 (caps j hj).1 hy (I j)
            (caps j hj).2.2 (c j) (fun n hn => (vals j hj n hn).1) (u j) (v j)
            (fun n hn => (vals j hj n hn).2.1) (fun n hn => (vals j hj n hn).2.2)
          all_goals intros; apply packet_step_bound
        · exact integrableOn_const measure_Ioc_lt_top.ne
      _ = _ := by simp [M,MeasureTheory.measureReal_def,Real.volume_Ioc]; ring
  calc
    _ ≤ ∑ j ∈ J, B*Real.sqrt (W j) := by
      apply sum_le_sum; intro j hj
      refine (Real.sqrt_le_sqrt (each j hj)).trans_eq ?_
      rw [Real.sqrt_div (mul_nonneg kp.le (Real.rpow_nonneg (by norm_num) _)),Real.sqrt_mul kp.le,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq np.le]
      dsimp only [B]; ring
    _ ≤ B*((a/(a-1))*Real.sqrt U) := by
      rw [←mul_sum]; apply mul_le_mul_of_nonneg_left (sum_half_heights J (fun j hj => (caps j hj).2.1))
      dsimp only [B]; positivity
    _ = _ := by dsimp only [B]; ring

#print axioms projected_same_cofactor_packets

end HypothesisS
