module

public import SquarefreePacket
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Cutting inclusion-exclusion by divisor size in a single unit progression. -/
public section
open Finset
namespace HypothesisS

def sieveProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

noncomputable def cutMask (F : Finset ℕ) (D m : ℕ) : ℝ :=
  ∑ s ∈ F.powerset, if sieveProduct s≤D ∧ sieveProduct s∣m then (-1:ℝ)^s.card else 0

private lemma sieve_insert {q : ℕ} {s : Finset ℕ} (h : q∉s) :
    sieveProduct (insert q s)=q*sieveProduct s := by simp [sieveProduct,h]

private lemma insert_dvd {q m : ℕ} {s : Finset ℕ} (hq : q.Prime) (notin : q∉s)
    (pr : ∀ a ∈ s, a.Prime) (qm : q∣m) : q*sieveProduct s∣m ↔ sieveProduct s∣m := by
  have nd : ¬q∣sieveProduct s := by
    intro hd
    obtain ⟨a,ha,d⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
    exact notin (((Nat.prime_dvd_prime_iff_eq hq (pr a ha)).mp d) ▸ ha)
  exact ⟨fun h => dvd_trans (dvd_mul_left _ _) h,
    fun h => (hq.coprime_iff_not_dvd.mpr nd).mul_dvd_of_dvd_of_dvd qm h⟩

/-- Pairing the subsets at one excluded prime localizes the entire truncation error. -/
theorem cutoff_mask_boundary (F : Finset ℕ) (D y m : ℕ) (hD : 0<D)
    (pr : ∀ q ∈ F, q.Prime ∧ q≤y) :
    |cutMask F D m - (if ∀ q ∈ F, ¬q∣m then 1 else 0)| ≤
      ∑ s ∈ F.powerset, if D<sieveProduct s ∧ sieveProduct s≤D*y ∧ sieveProduct s∣m
        then (1:ℝ) else 0 := by
  classical
  by_cases clean : ∀ q ∈ F, ¬q∣m
  · have mask : cutMask F D m=1 := by
      unfold cutMask
      rw [sum_eq_single ∅]
      · simp [sieveProduct,hD.ne']
      · intro t ht ne
        obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr ne
        have nd : ¬sieveProduct t∣m := fun d => clean q (mem_powerset.mp ht hq)
          ((dvd_prod_of_mem id hq).trans d)
        simp [nd]
      · simp
    rw [mask,ite_eq_left clean,sub_self,abs_zero]
    exact sum_nonneg fun _ _ => by positivity
  · rw [ite_eq_right clean,sub_zero]
    push Not at clean
    obtain ⟨q,hq,qm⟩ := clean
    let A := F.erase q
    have notin : q∉A := notMem_erase _ _
    have split : F=insert q A := (insert_erase hq).symm
    let w (s : Finset ℕ) : ℝ := if sieveProduct s≤D ∧ sieveProduct s∣m then (-1:ℝ)^s.card else 0
    let v (s : Finset ℕ) : ℝ := if D<sieveProduct s ∧ sieveProduct s≤D*y ∧ sieveProduct s∣m then 1 else 0
    change |∑ s ∈ F.powerset, w s| ≤ ∑ s ∈ F.powerset, v s
    rw [split,sum_powerset_insert notin,sum_powerset_insert notin,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum ?_).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => by dsimp [v]; positivity))
    intro s hs
    have sub : s⊆F := (mem_powerset.mp hs).trans (erase_subset _ _)
    have nq : q∉s := fun h => notin (mem_powerset.mp hs h)
    have dvd := insert_dvd (pr q hq).1 nq (fun a h => (pr a (sub h)).1) qm
    have small : sieveProduct s≤q*sieveProduct s := Nat.le_mul_of_pos_left _ (pr q hq).1.pos
    dsimp only [v,w]
    rw [sieve_insert nq,card_insert_of_notMem nq,pow_succ]
    simp only [dvd]
    by_cases d : sieveProduct s∣m
    · by_cases e : q*sieveProduct s≤D
      · simp [d,e,small.trans e]; positivity
      · by_cases t : sieveProduct s≤D
        · have cap : q*sieveProduct s≤D*y := (Nat.mul_le_mul (pr q hq).2 t).trans_eq (Nat.mul_comm _ _)
          simp [d,t,e,show D<q*sieveProduct s by omega,cap]
        · simp [d,e,t]; positivity
    · simp [d]

#print axioms cutoff_mask_boundary
private lemma boundary_mass (D : ℕ) (hD : 0<D) (F : Finset ℕ)
    (T : Finset (Finset ℕ)) (sub : T⊆F.powerset) (large : ∀ s ∈ T, D<sieveProduct s) :
    (∑ s ∈ T, 1/(sieveProduct s:ℝ)) ≤ (∏ p ∈ F, (1+1/Real.sqrt p))/Real.sqrt D := by
  have dp : (0:ℝ)<D := by exact_mod_cast hD
  rw [le_div_iff₀ (Real.sqrt_pos.mpr dp),sum_mul,prod_one_add]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => by positivity))
  intro s hs
  have dsp : (0:ℝ)<sieveProduct s := by exact_mod_cast lt_trans hD (large s hs)
  have root : Real.sqrt D ≤ Real.sqrt (sieveProduct s) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (large s hs).le)
  have eq : (∏ p ∈ s, (1/Real.sqrt p)) = 1/Real.sqrt (sieveProduct s) := by
    simp only [one_div,prod_inv_distrib,sieveProduct,Nat.cast_prod]
    rw [Real.sqrt_prod s (x:=fun p : ℕ => (p:ℝ)) (fun _ _ => by positivity)]
  rw [eq]
  calc
    _ ≤ (1/(sieveProduct s:ℝ))*Real.sqrt (sieveProduct s) := by gcongr
    _ = _ := by field_simp; rw [Real.sq_sqrt dsp.le]

private lemma invsqrt_sum (y : ℕ) :
    (∑ j ∈ range y, 1/Real.sqrt ((j:ℝ)+1)) ≤ 2*Real.sqrt y := by
  induction y with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have pos : (0:ℝ)<(n:ℝ)+1 := by positivity
    have rt := Real.sqrt_pos.mpr pos
    have h : Real.sqrt n ≤ Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have diff : (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)*(Real.sqrt ((n:ℝ)+1)+Real.sqrt n)=1 := by
      nlinarith [Real.sq_sqrt pos.le,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
    have change : 1/Real.sqrt ((n:ℝ)+1) ≤ 2*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      apply (div_le_iff₀ rt).mpr
      linarith [mul_le_mul_of_nonneg_left (show Real.sqrt ((n:ℝ)+1)+Real.sqrt n≤2*Real.sqrt ((n:ℝ)+1) by linarith)
        (sub_nonneg.mpr h),show 2*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n)*Real.sqrt ((n:ℝ)+1) =
        (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)*(2*Real.sqrt ((n:ℝ)+1)) by ring]
    linarith

private lemma sieve_euler_bound (F : Finset ℕ) (y : ℕ) (pr : ∀ p ∈ F, p.Prime ∧ p≤y) :
    (∏ p ∈ F, (1+1/Real.sqrt p))≤Real.exp (2*Real.sqrt y) := by
  have cost : (∑ p ∈ F, 1/Real.sqrt p)≤2*Real.sqrt y := by
    refine le_trans ?_ (invsqrt_sum y)
    have sub : F⊆Icc 1 y := fun p h => mem_Icc.mpr ⟨(pr p h).1.pos,(pr p h).2⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity)).trans_eq ?_
    refine sum_bij' (fun p _ => p-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
    · intro p h; obtain ⟨_,_⟩ := mem_Icc.mp h; apply mem_range.mpr; omega
    · intro j h; exact mem_Icc.mpr ⟨by omega,mem_range.mp h⟩
    · intro p h; have := (mem_Icc.mp h).1; omega
    · intro j _; omega
    · intro p h; have eq : p-1+1=p := by have := (mem_Icc.mp h).1; omega
      rw [← Nat.cast_one, ← Nat.cast_add,eq]
  calc
    _ ≤ ∏ p ∈ F, Real.exp (1/Real.sqrt p) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p _; linarith [Real.add_one_le_exp (1/Real.sqrt p)]
    _ = Real.exp (∑ p ∈ F, 1/Real.sqrt p) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr cost

theorem rough_cutoff_packet (B N D y : ℕ) (hN : 0<N) (hD : 0<D)
    (F : Finset ℕ) (pr : ∀ p ∈ F, p.Prime ∧ p≤y) (u : ZMod N) (hu : IsUnit u)
    (E : Finset ℕ) (samples : ∀ m ∈ E, m≤B ∧ (m:ZMod N)=u) :
    (∑ m ∈ E, |cutMask F D m - (if ∀ q ∈ F, ¬q∣m then 1 else 0)|) ≤
      (B:ℝ)/N*(Real.exp (2*Real.sqrt y)/Real.sqrt D)+D*y := by
  classical
  let T := F.powerset.filter (fun s => D<sieveProduct s ∧ sieveProduct s≤D*y)
  have sub : T⊆F.powerset := filter_subset _ _
  have mass := (boundary_mass D hD F T sub
    (fun s h => (mem_filter.mp h).2.1)).trans (div_le_div_of_nonneg_right (sieve_euler_bound F y pr) (by positivity))
  have ct : (T.card:ℝ)≤D*y := by
    have inj := card_le_card_of_injOn (s:=T) (t:=Icc 1 (D*y)) sieveProduct (by
      intro s h
      exact mem_Icc.mpr ⟨by have := (mem_filter.mp h).2.1; omega,(mem_filter.mp h).2.2⟩) (by
      intro a ha b hb eq
      have inv (s : Finset ℕ) (h : s∈T) : (sieveProduct s).primeFactors=s :=
        Nat.primeFactors_prod (fun p h' => (pr p (mem_powerset.mp (sub h) h')).1)
      exact (inv a ha).symm.trans ((congrArg Nat.primeFactors eq).trans (inv b hb)))
    exact_mod_cast (by simpa using inj : T.card≤D*y)
  have row (s : Finset ℕ) (hs : s∈T) :
      (∑ m ∈ E, if sieveProduct s∣m then (1:ℝ) else 0)≤(B:ℝ)/N*(1/(sieveProduct s:ℝ))+1 := by
    let R := E.filter (fun m => sieveProduct s∣m)
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change (R.card:ℝ)≤_
    by_cases ne : R.Nonempty
    · obtain ⟨m,h⟩ := ne
      have e := (mem_filter.mp h).1
      have c := (ZMod.isUnit_iff_coprime m N).mp ((samples m e).2 ▸ hu)
      have bound := divisor_row_card B N (sieveProduct s) hN (hD.trans (mem_filter.mp hs).2.1)
        (c.of_dvd_left (mem_filter.mp h).2) u R (by
          intro k hk; obtain ⟨ke,kd⟩ := mem_filter.mp hk; exact ⟨(samples k ke).1,(samples k ke).2,kd⟩)
      exact bound.trans_eq (by ring)
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp; positivity
  have each (m : ℕ) (_hm : m∈E) := cutoff_mask_boundary F D y m hD pr
  refine (sum_le_sum each).trans ?_
  rw [sum_comm]
  have eq : (∑ s ∈ F.powerset, ∑ m ∈ E, if D<sieveProduct s ∧ sieveProduct s≤D*y ∧ sieveProduct s∣m
        then (1:ℝ) else 0) = ∑ s ∈ T, ∑ m ∈ E, if sieveProduct s∣m then (1:ℝ) else 0 := by
    dsimp only [T]; rw [sum_filter]
    apply sum_congr rfl; intro s _
    by_cases h : D<sieveProduct s ∧ sieveProduct s≤D*y
    · simp [h.1,h.2]
    · simp only [ite_eq_right h]; apply sum_eq_zero; intro m _; rw [ite_eq_right]; tauto
  rw [eq]
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib,← mul_sum]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left mass (by positivity)) ct

#print axioms rough_cutoff_packet

/-- The weighted physical count, with a squared-logarithmic sieve limit and
the normalization used for one mixed packet. -/
theorem resieved_marked_packet (B N D y : ℕ) (hB : 1<B) (hN : 0<N) (hD : 0<D)
    (level : 8*Real.sqrt y≤Real.log D) (height : (B:ℝ)≤(N:ℝ)^2*(D:ℝ)^((1:ℝ)/4))
    (endpoint : (D:ℝ)*y≤(B:ℝ)^((1:ℝ)/4))
    (F : Finset ℕ) (pr : ∀ q ∈ F, q.Prime ∧ q≤y) (u : ZMod N) (hu : IsUnit u)
    (E : Finset ℕ) (samples : ∀ m ∈ E, m≤B ∧ (m:ZMod N)=u)
    (w : ℕ → ℂ) (weights : ∀ m ∈ E, ‖w m‖≤Real.log B) :
    ‖(∑ m ∈ E.filter (fun m => ∀ q ∈ F, ¬q∣m), w m) -
      ∑ t ∈ F.powerset.filter (fun t => sieveProduct t≤D), (-1:ℂ)^t.card *
        ∑ m ∈ E.filter (fun m => sieveProduct t∣m), w m‖ / Real.sqrt B ≤
      Real.log B*((D:ℝ)^((-1:ℝ)/8)+(B:ℝ)^((-1:ℝ)/4)) := by
  classical
  have bp : 0<(B:ℝ) := by exact_mod_cast (by omega : 0<B)
  have np : 0<(N:ℝ) := by exact_mod_cast hN
  have dp : 0<(D:ℝ) := by exact_mod_cast hD
  have logB := Real.log_nonneg (show 1≤(B:ℝ) by exact_mod_cast hB.le)
  have delta (m) (hm : m∈E) :
      ‖(if ∀ q ∈ F, ¬q∣m then w m else 0)-(cutMask F D m:ℂ)*w m‖ ≤
        Real.log B*|cutMask F D m-(if ∀ q ∈ F, ¬q∣m then 1 else 0)| := by
    let a : ℝ := if ∀ q ∈ F, ¬q∣m then 1 else 0
    have eq : (if ∀ q ∈ F, ¬q∣m then w m else 0)-(cutMask F D m:ℂ)*w m =
        ((a-cutMask F D m:ℝ):ℂ)*w m := by
      dsimp [a]; split_ifs <;> push_cast <;> ring
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,mul_comm]
    exact mul_le_mul_of_nonneg_right (weights _ hm) (abs_nonneg _)
  have rows : (∑ t ∈ F.powerset.filter (fun t => sieveProduct t≤D), (-1:ℂ)^t.card *
        ∑ m ∈ E.filter (fun m => sieveProduct t∣m), w m) =
        ∑ m ∈ E, (cutMask F D m:ℂ)*w m := by
    rw [sum_filter]
    simp_rw [sum_filter,mul_sum]
    unfold cutMask
    push_cast
    simp_rw [sum_mul]
    rw [sum_comm (s:=E)]
    apply sum_congr rfl; intro t _
    by_cases ht : sieveProduct t≤D
    · rw [ite_eq_left ht]; apply sum_congr rfl; intro m _
      by_cases hd : sieveProduct t∣m <;> simp [ht,hd]
    · simp [ht]
  rw [rows]
  rw [sum_filter,← sum_sub_distrib]
  have absolute := (norm_sum_le _ _).trans (sum_le_sum delta)
  rw [← mul_sum] at absolute
  have raw := absolute.trans (mul_le_mul_of_nonneg_left (rough_cutoff_packet B N D y hN hD F pr u hu E samples) logB)
  have e : Real.exp (2*Real.sqrt y)≤(D:ℝ)^((1:ℝ)/4) := by
    rw [Real.rpow_def_of_pos dp]; apply Real.exp_le_exp.mpr; linarith
  have mass : Real.exp (2*Real.sqrt y)/Real.sqrt D≤(D:ℝ)^((-1:ℝ)/4) := calc
    _ ≤ (D:ℝ)^((1:ℝ)/4)/Real.sqrt D := by gcongr
    _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_sub dp]; norm_num
  have bh : Real.sqrt B≤N*(D:ℝ)^((1:ℝ)/8) := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,?_⟩
    rw [mul_pow,← Real.rpow_mul_natCast dp.le]; norm_num; exact height
  have lead : ((B:ℝ)/N*(Real.exp (2*Real.sqrt y)/Real.sqrt D))/Real.sqrt B ≤ (D:ℝ)^((-1:ℝ)/8) := calc
    _ = (Real.sqrt B/(N:ℝ))*(Real.exp (2*Real.sqrt y)/Real.sqrt D) := by
      field_simp; rw [Real.sq_sqrt bp.le]
    _ ≤ (D:ℝ)^((1:ℝ)/8)*(D:ℝ)^((-1:ℝ)/4) := by
      have h : Real.sqrt B/(N:ℝ)≤(D:ℝ)^((1:ℝ)/8) := (div_le_iff₀ np).mpr (by simpa [mul_comm] using bh)
      gcongr
    _ = _ := by rw [← Real.rpow_add dp]; norm_num
  have tail : (D:ℝ)*y/Real.sqrt B≤(B:ℝ)^((-1:ℝ)/4) := calc
    _ ≤ (B:ℝ)^((1:ℝ)/4)/Real.sqrt B := by gcongr
    _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_sub bp]; norm_num
  refine (div_le_div_of_nonneg_right raw (by positivity)).trans ?_
  rw [mul_div_assoc,add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add lead tail) logB

#print axioms resieved_marked_packet

/-- The squared-logarithmic choice is valid throughout the critical interval
from N² to 4N² for every D with 256≤D and D⁴≤N. -/
theorem critical_roughness_parameters (B N D : ℕ) (dlarge : 256≤D) (level : D^4≤N)
    (lo : N^2≤B) (hi : B≤4*N^2) :
    let y := ⌊(Real.log D/8)^2⌋₊
    8*Real.sqrt y≤Real.log D ∧ (B:ℝ)≤(N:ℝ)^2*(D:ℝ)^((1:ℝ)/4) ∧ (D:ℝ)*y≤(B:ℝ)^((1:ℝ)/4) := by
  dsimp only
  have dp : 0<(D:ℝ) := by exact_mod_cast (by omega : 0<D)
  have lg : 0≤Real.log D := Real.log_nonneg (by exact_mod_cast (by omega : 1≤D))
  have yp := Nat.floor_le (sq_nonneg (Real.log D/8))
  have rootD := Real.sqrt_pos.mpr dp
  have logroot := Real.log_le_sub_one_of_pos rootD
  rw [Real.sqrt_eq_rpow,Real.log_rpow dp] at logroot
  rw [← Real.sqrt_eq_rpow] at logroot
  have yroot : Real.sqrt ⌊(Real.log D/8)^2⌋₊ ≤ Real.log D/8 :=
    (Real.sqrt_le_sqrt yp).trans_eq (Real.sqrt_sq (by positivity))
  have ybound : (⌊(Real.log D/8)^2⌋₊:ℝ) ≤ D := by
    refine yp.trans ?_
    have r : Real.log D/8≤Real.sqrt D := by linarith
    exact (pow_le_pow_left₀ (by positivity) r 2).trans_eq (Real.sq_sqrt dp.le)
  have four : (4:ℝ)≤(D:ℝ)^((1:ℝ)/4) := calc
    _ = ((4:ℝ)^4)^((1:ℝ)/4) := by rw [← Real.rpow_natCast (4:ℝ) 4,← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by norm_num; exact dlarge) (by norm_num)
  have dim : (D:ℝ)^4≤N := by exact_mod_cast level
  have sqN : (N:ℝ)^2≤B := by exact_mod_cast lo
  refine ⟨by linarith, ?_, ?_⟩
  · refine (show (B:ℝ)≤4*(N:ℝ)^2 by exact_mod_cast hi).trans ?_
    rw [mul_comm (4:ℝ)]; gcongr
  · calc
      _ ≤ (D:ℝ)*D := by gcongr
      _ = (((D:ℝ)^4)^2)^((1:ℝ)/4) := by
        rw [show ((D:ℝ)^4)^2 = (D:ℝ)^8 by ring, ← Real.rpow_natCast (D:ℝ) 8,← Real.rpow_mul dp.le]
        norm_num [sq]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) ((pow_le_pow_left₀ (by positivity) dim 2).trans sqN) (by norm_num)

#print axioms critical_roughness_parameters

end HypothesisS
