module

public import SquarefreePacket
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Cutting inclusion-exclusion by divisor size in a single unit progression. -/
public section
open Finset
namespace HypothesisS

@[expose] def sieveProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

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


/-- Reciprocal mass of divisors on the far side of the sieve cutoff. The
constant is independent of the prime set and the two sieve parameters. -/
theorem rankin_sieve_mass (s b : ℝ) (sp : 0≤s) (sb : s<b) :
    ∃ K : ℝ, 0<K ∧ ∀ (D y : ℕ), 0<D → ∀ F : Finset ℕ,
    (∀ p∈F, p.Prime ∧ p≤y) → ∀ S ⊆ F.powerset, (∀ t∈S, D<sieveProduct t) →
      (∑ t∈S,1/(sieveProduct t:ℝ)) ≤ Real.exp (K*(y:ℝ)^b)/(D:ℝ)^s := by
  let w (n : ℕ) := (n:ℝ)^(s-1-b)
  have summ : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  have non (n : ℕ) : 0≤w n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let K := 1+∑' n,w n
  have kp : 0<K := by dsimp only [K]; linarith only [show 0≤∑' n,w n from tsum_nonneg non]
  refine ⟨K,kp,?_⟩
  intro D y dp F prime S sub large
  have bp := sp.trans sb.le
  have euler : (∏ p∈F, (1+(p:ℝ)^(s-1))) ≤ Real.exp (K*(y:ℝ)^b) := by
    refine le_trans (b:=∏ p∈F, Real.exp ((p:ℝ)^(s-1))) ?_ ?_
    · apply prod_le_prod₀ (fun p _ => by positivity)
      intro p _; linarith only [Real.add_one_le_exp ((p:ℝ)^(s-1))]
    rw [←Real.exp_sum]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ∑ p∈F,w p*(y:ℝ)^b := by
        apply sum_le_sum; intro p hp
        have pp : 0<(p:ℝ) := by exact_mod_cast (prime p hp).1.pos
        calc
          _ = w p*(p:ℝ)^b := by dsimp only [w]; rw [←Real.rpow_add pp]; congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pp.le (by exact_mod_cast (prime p hp).2) bp) (non p)
      _ ≤ K*(y:ℝ)^b := by
        rw [←sum_mul]; apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (summ.sum_le_tsum F (fun n _ => non n)).trans (by dsimp only [K]; linarith)
  have dr : 0<(D:ℝ) := by exact_mod_cast dp
  rw [le_div_iff₀ (Real.rpow_pos_of_pos dr _),sum_mul]
  refine le_trans ?_ euler
  rw [prod_one_add]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  intro t ht
  have tp : 0<(sieveProduct t:ℝ) := by exact_mod_cast dp.trans (large t ht)
  rw [Real.finsetProd_rpow t (fun p : ℕ => (p:ℝ)) (fun _ _ => by positivity), ←Nat.cast_prod, ←sieveProduct]
  calc
    _ ≤ 1/(sieveProduct t:ℝ)*(sieveProduct t:ℝ)^s := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow dr.le (by exact_mod_cast (large t ht).le) sp
    _ = _ := by rw [Real.rpow_sub_one tp.ne']; ring

#print axioms rankin_sieve_mass

/-- Chebyshev's reciprocal-prime bound on one dyadic interval. -/
theorem reciprocal_dyadic_block (F : Finset ℕ) (k : ℕ) (hk : 0<k)
    (pr : ∀ p ∈ F, p.Prime ∧ 2^k<p ∧ p≤2^(k+1)) :
    (∑ p ∈ F, 2/(p:ℝ)) ≤ 8/k := by
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have cap : (∑ p ∈ F, Real.log p) ≤ Real.log 4*(2:ℝ)^(k+1) := by
    have sub : F⊆Nat.primesLE (2^(k+1)) := fun p h => Nat.mem_primesLE.mpr ⟨(pr p h).2.2,(pr p h).1⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun p h _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).pos))).trans ?_
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    simpa using Chebyshev.theta_le_log4_mul_x (x:=((2^(k+1):ℕ):ℝ)) (by positivity)
  have block (p : ℕ) (hp : p∈F) :
      2/(p:ℝ) ≤ 2*Real.log p/((2:ℝ)^k*(k*Real.log 2)) := by
    have lo : (2:ℝ)^k≤p := by exact_mod_cast (pr p hp).2.1.le
    have pp : (0:ℝ)<p := by exact_mod_cast (pr p hp).1.pos
    have lg := Real.log_le_log (by positivity : 0<(2:ℝ)^k) lo
    rw [Real.log_pow] at lg
    have mult := mul_le_mul lo lg (by positivity) pp.le
    apply (div_le_div_iff₀ pp (by positivity)).mpr
    linarith
  refine (sum_le_sum block).trans ?_
  rw [← sum_div,← mul_sum]
  have log4 : Real.log 4=2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  calc
    _ ≤ 2*(Real.log 4*(2:ℝ)^(k+1))/((2:ℝ)^k*(k*Real.log 2)) := by gcongr
    _ = _ := by rw [log4,pow_succ]; field_simp; ring

#print axioms reciprocal_dyadic_block

private lemma dyadic_euler_bound (k : ℕ) (hk : 0<k) (F : Finset ℕ)
    (pr : ∀ p ∈ F, p.Prime ∧ p≤2^k) :
    (∏ p ∈ F, (1+2/(p:ℝ)))≤2*(k:ℝ)^16 := by
  induction k, hk using Nat.le_induction generalizing F with
  | base =>
    have sub : F⊆{2} := by
      intro p hp; have h := (pr p hp).1.two_le; have u := (pr p hp).2
      simp only [pow_one] at u; simp [show p=2 by omega]
    by_cases h : 2∈F
    · have eq : F={2} := le_antisymm sub (singleton_subset_iff.mpr h)
      norm_num [eq]
    · have eq : F=∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
        h ((mem_singleton.mp (sub hp)) ▸ hp))
      norm_num [eq]
  | succ k hk ih =>
    let A := F.filter (fun p => p≤2^k)
    let C := F.filter (fun p => ¬p≤2^k)
    have old := ih A (fun p h => ⟨(pr p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
    have cost := reciprocal_dyadic_block C k hk (fun p h =>
      ⟨(pr p (mem_filter.mp h).1).1,lt_of_not_ge (mem_filter.mp h).2,(pr p (mem_filter.mp h).1).2⟩)
    have kp : (0:ℝ)<k := by exact_mod_cast hk
    have k1 : (1:ℝ)≤k := by exact_mod_cast hk
    have lp := Real.one_sub_inv_le_log_of_pos (x:=((k:ℝ)+1)/k) (by positivity)
    have rat : 8/(k:ℝ) ≤ 16*(1-(((k:ℝ)+1)/k)⁻¹) := by
      rw [inv_div]; field_simp; linarith
    have newblock : (∏ p ∈ C, (1+2/(p:ℝ)))≤(((k:ℝ)+1)/k)^16 := calc
      _ ≤ ∏ p ∈ C, Real.exp (2/(p:ℝ)) := by
        apply prod_le_prod₀ (fun _ _ => by positivity)
        intro p _; linarith [Real.add_one_le_exp (2/(p:ℝ))]
      _ = _ := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (16*Real.log (((k:ℝ)+1)/k)) := by
        exact Real.exp_le_exp.mpr (cost.trans (rat.trans (by linarith)))
      _ = _ := by
        nth_rw 2 [← Real.exp_log (by positivity : 0<((k:ℝ)+1)/k)]
        rw [← Real.exp_nat_mul]; norm_num
    rw [← F.prod_filter_mul_prod_filter_not (fun p => p≤2^k) (fun p : ℕ => 1+2/(p:ℝ))]
    refine (mul_le_mul old newblock (by positivity) (by positivity)).trans_eq ?_
    rw [div_pow,Nat.cast_succ]; field_simp

private lemma dyadic_boundary_mass (D k r : ℕ) (hk : 0<k) (level : 2^(k*r)≤D)
    (F : Finset ℕ) (pr : ∀ q ∈ F, q.Prime ∧ q≤2^k)
    (T : Finset (Finset ℕ)) (sub : T⊆F.powerset) (large : ∀ s ∈ T, D<sieveProduct s) :
    (∑ s ∈ T, 1/(sieveProduct s:ℝ)) ≤ 2*(k:ℝ)^16/(2:ℝ)^r := by
  refine (le_div_iff₀ (by positivity)).mpr ?_
  rw [sum_mul]
  refine le_trans ?_ (dyadic_euler_bound k hk F pr)
  rw [prod_one_add]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => by positivity))
  intro s hs
  have hpow : sieveProduct s ≤ (2^k)^s.card :=
    prod_le_pow_card s id _ (fun p h => (pr p (mem_powerset.mp (sub hs) h)).2)
  have cards : r≤s.card := by
    by_contra! lt
    have := (hpow.trans (Nat.pow_le_pow_right (by positivity) lt.le))
    rw [← pow_mul] at this
    exact (Nat.not_lt_of_ge (this.trans level)) (large s hs)
  rw [prod_div_distrib,prod_const]
  change _ ≤ (2:ℝ)^s.card/∏ p ∈ s, (p:ℝ)
  simp only [sieveProduct,Nat.cast_prod]
  rw [one_div,inv_mul_eq_div]
  gcongr
  norm_num

private lemma packet_from_mass (B N D y : ℕ) (hN : 0<N) (hD : 0<D)
    (F : Finset ℕ) (pr : ∀ p ∈ F, p.Prime ∧ p≤y)
    (M : ℝ) (bound : ∀ T ⊆ F.powerset, (∀ s ∈ T, D<sieveProduct s) →
      (∑ s ∈ T, 1/(sieveProduct s:ℝ))≤M)
    (u : ZMod N) (hu : IsUnit u)
    (E : Finset ℕ) (samples : ∀ m ∈ E, m≤B ∧ (m:ZMod N)=u) :
    (∑ m ∈ E, |cutMask F D m - (if ∀ q ∈ F, ¬q∣m then 1 else 0)|) ≤
      (B:ℝ)/N*M+D*y := by
  classical
  let T := F.powerset.filter (fun s => D<sieveProduct s ∧ sieveProduct s≤D*y)
  have sub : T⊆F.powerset := filter_subset _ _
  have mass := bound T sub (fun s h => (mem_filter.mp h).2.1)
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

theorem square_root_sieve_mass (D y : ℕ) (dp : 0<D) (F : Finset ℕ)
    (pr : ∀ p∈F, p.Prime ∧ p≤y) (S : Finset (Finset ℕ)) (sub : S⊆F.powerset)
    (large : ∀ t∈S, D<sieveProduct t) :
    (∑ t∈S,1/(sieveProduct t:ℝ))≤Real.exp (2*Real.sqrt y)/Real.sqrt D :=
  (boundary_mass D dp F S sub large).trans
    (div_le_div_of_nonneg_right (sieve_euler_bound F y pr) (by positivity))

#print axioms square_root_sieve_mass

theorem rough_cutoff_packet (B N D y : ℕ) (hN : 0<N) (hD : 0<D)
    (F : Finset ℕ) (pr : ∀ p ∈ F, p.Prime ∧ p≤y) (u : ZMod N) (hu : IsUnit u)
    (E : Finset ℕ) (samples : ∀ m ∈ E, m≤B ∧ (m:ZMod N)=u) :
    (∑ m ∈ E, |cutMask F D m - (if ∀ q ∈ F, ¬q∣m then 1 else 0)|) ≤
      (B:ℝ)/N*(Real.exp (2*Real.sqrt y)/Real.sqrt D)+D*y := by
  refine packet_from_mass B N D y hN hD F pr _ ?_ u hu E samples
  intro T sub large
  exact square_root_sieve_mass D y hD F pr T sub large

#print axioms rough_cutoff_packet

private lemma weighted_cut_error {ι : Type*} (M : ℝ) (D : ℕ) (F : Finset ℕ) (E : Finset ι) (f : ι → ℕ)
    (w : ι → ℂ) (weights : ∀ m ∈ E, ‖w m‖≤M) :
    ‖(∑ m ∈ E.filter (fun m => ∀ q ∈ F, ¬q∣f m), w m) -
      ∑ t ∈ F.powerset.filter (fun t => sieveProduct t≤D), (-1:ℂ)^t.card *
        ∑ m ∈ E.filter (fun m => sieveProduct t∣f m), w m‖ ≤
      M*∑ m ∈ E, |cutMask F D (f m) - (if ∀ q ∈ F, ¬q∣f m then 1 else 0)| := by
  classical
  have delta (m) (hm : m∈E) :
      ‖(if ∀ q ∈ F, ¬q∣f m then w m else 0)-(cutMask F D (f m):ℂ)*w m‖ ≤
        M*|cutMask F D (f m)-(if ∀ q ∈ F, ¬q∣f m then 1 else 0)| := by
    let a : ℝ := if ∀ q ∈ F, ¬q∣f m then 1 else 0
    have eq : (if ∀ q ∈ F, ¬q∣f m then w m else 0)-(cutMask F D (f m):ℂ)*w m =
        ((a-cutMask F D (f m):ℝ):ℂ)*w m := by
      dsimp [a]; split_ifs <;> push_cast <;> ring
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,mul_comm]
    exact mul_le_mul_of_nonneg_right (weights _ hm) (abs_nonneg _)
  have rows : (∑ t ∈ F.powerset.filter (fun t => sieveProduct t≤D), (-1:ℂ)^t.card *
        ∑ m ∈ E.filter (fun m => sieveProduct t∣f m), w m) =
        ∑ m ∈ E, (cutMask F D (f m):ℂ)*w m := by
    rw [sum_filter]
    simp_rw [sum_filter,mul_sum]
    unfold cutMask
    push_cast
    simp_rw [sum_mul]
    rw [sum_comm (s:=E)]
    apply sum_congr rfl; intro t _
    by_cases ht : sieveProduct t≤D
    · rw [ite_eq_left ht]; apply sum_congr rfl; intro m _
      by_cases hd : sieveProduct t∣f m <;> simp [ht,hd]
    · simp [ht]
  rw [rows]
  rw [sum_filter,← sum_sub_distrib]
  have absolute := (norm_sum_le _ _).trans (sum_le_sum delta)
  rw [← mul_sum] at absolute
  exact absolute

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
  have raw := (weighted_cut_error (Real.log B) D F E id w weights).trans (mul_le_mul_of_nonneg_left (rough_cutoff_packet B N D y hN hD F pr u hu E samples) logB)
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

/-- On the critical interval the sieve endpoint may be exponential in k.
The cutoff D pays for products of r primes up to that endpoint. -/
theorem dyadic_roughness_packet (B N D k r : ℕ) (hB : 1<B) (hN : 0<N) (hk : 0<k)
    (level : 2^(k*r)≤D) (height : B≤4*N^2)
    (F : Finset ℕ) (pr : ∀ q ∈ F, q.Prime ∧ q≤2^k) (u : ZMod N) (hu : IsUnit u)
    (E : Finset ℕ) (samples : ∀ m ∈ E, m≤B ∧ (m:ZMod N)=u)
    (w : ℕ → ℂ) (weights : ∀ m ∈ E, ‖w m‖≤Real.log B) :
    ‖(∑ m ∈ E.filter (fun m => ∀ q ∈ F, ¬q∣m), w m) -
      ∑ t ∈ F.powerset.filter (fun t => sieveProduct t≤D), (-1:ℂ)^t.card *
        ∑ m ∈ E.filter (fun m => sieveProduct t∣m), w m‖ / Real.sqrt B ≤
      Real.log B*(4*(k:ℝ)^16/(2:ℝ)^r+(D:ℝ)*(2:ℝ)^k/Real.sqrt B) := by
  have bp : 0<(B:ℝ) := by exact_mod_cast (by omega : 0<B)
  have np : 0<(N:ℝ) := by exact_mod_cast hN
  have logB := Real.log_nonneg (show 1≤(B:ℝ) by exact_mod_cast hB.le)
  have hd : 0<D := lt_of_lt_of_le (by positivity) level
  have count := packet_from_mass B N D (2^k) hN hd F pr _ (dyadic_boundary_mass D k r hk level F pr) u hu E samples
  have raw := (weighted_cut_error (Real.log B) D F E id w weights).trans (mul_le_mul_of_nonneg_left count logB)
  have root : Real.sqrt B ≤ 2*N := Real.sqrt_le_iff.mpr ⟨by positivity,by
    have H : (B:ℝ)≤4*(N:ℝ)^2 := by exact_mod_cast height
    nlinarith⟩
  refine (div_le_div_of_nonneg_right raw (by positivity)).trans ?_
  rw [mul_div_assoc,add_div]
  apply mul_le_mul_of_nonneg_left _ logB
  push_cast
  apply add_le_add_left
  calc
    _ = (Real.sqrt B/(N:ℝ))*(2*(k:ℝ)^16/(2:ℝ)^r) := by field_simp; rw [Real.sq_sqrt bp.le]
    _ ≤ 2*(2*(k:ℝ)^16/(2:ℝ)^r) := by
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ np).mpr root) (by positivity)
    _ = _ := by ring

#print axioms dyadic_roughness_packet

section
set_option exponentiation.threshold 100000

/-- Integer parameters for a divisor cutoff within the short-row range of Theorem 12.50.
The factor count uses multiplicity. -/
private lemma critical_dyadic_sieve_parameters (N B : ℕ) (hN : 0<N)
    (lo : N^2≤B) (hi : B≤4*N^2) (big : 32≤Nat.log 2 (Nat.log 2 N)) :
    let L := Nat.log 2 N
    let h := Nat.log 2 L+1
    let k := L/(3200000*h)
    let r := 32*h
    let D : ℕ := 2^(k*r)
    0<k ∧ D^100000≤N ∧
      4*(k:ℝ)^16/(2:ℝ)^r+(D:ℝ)*(2:ℝ)^k/Real.sqrt B ≤ 4/(L:ℝ)^16+1/Real.sqrt N ∧
      ∀ a : ℕ, 0<a → a≤B → (∀ p, p.Prime → p∣a → 2^k<p) →
        a.primeFactorsList.length ≤ 12800004*h := by
  intro L h k r D
  have hp : 0<h := Nat.succ_pos _
  have kl : k*(3200000*h)≤L := Nat.div_mul_le_self _ _
  have lower (j : ℕ) (hj : 32≤j) : 3200000*(j+1)≤2^j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih => rw [pow_succ]; omega
  have lp : 0<L := by
    by_contra! eq
    have bz : Nat.log 2 L=0 := by simp [Nat.eq_zero_of_le_zero eq]
    change 32≤Nat.log 2 L at big
    omega
  have hk : 0<k := Nat.div_pos
    ((lower _ big).trans (Nat.pow_log_le_self 2 lp.ne')) (by positivity)
  have kL : k≤L := Nat.div_le_self _ _
  have exponents : (k*r)*100000 = k*(3200000*h) := by dsimp only [r]; ring
  have cutoff : (k*r)*100000≤L := exponents.le.trans kl
  have dN : D^100000≤N := (pow_mul 2 (k*r) 100000).symm.le.trans
    ((Nat.pow_le_pow_right (by decide : 0<2) cutoff).trans (Nat.pow_log_le_self 2 hN.ne'))
  have yD : 2^k≤D := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by dsimp only [r]; positivity))
  have dpos : 0<D := Nat.pow_pos (by decide : 0<2)
  have cmp : D^4≤D^100000 := Nat.pow_le_pow_right dpos (by decide)
  have D4 : D^4≤N := cmp.trans dN
  have endpoint : (D:ℝ)*(2:ℝ)^k≤Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (calc
      (D*2^k)^2 ≤ (D*D)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left D yD) _
      _ = D^4 := by ring
      _ ≤ N := D4)
  have np : 0<(N:ℝ) := by exact_mod_cast hN
  have dim : (N:ℝ)≤Real.sqrt B := (Real.le_sqrt np.le (by positivity)).mpr (by exact_mod_cast lo)
  have tail : (D:ℝ)*(2:ℝ)^k/Real.sqrt B≤1/Real.sqrt N := calc
    _ ≤ Real.sqrt N/(N:ℝ) := div_le_div₀ (by positivity) endpoint np dim
    _ = _ := by field_simp; rw [Real.sq_sqrt np.le]
  have logs : (L:ℝ)≤(2:ℝ)^h := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) L).le
  have Lreal : (0:ℝ)<L := by exact_mod_cast lp
  have lead : 4*(k:ℝ)^16/(2:ℝ)^r≤4/(L:ℝ)^16 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have kN : (k:ℝ)≤L := by exact_mod_cast kL
    calc
      _ ≤ 4*((L:ℝ)^16*L^16) := by rw [← mul_assoc]; gcongr
      _ = 4*(L:ℝ)^32 := by ring
      _ ≤ 4*((2:ℝ)^h)^32 := by gcongr
      _ = _ := by rw [← pow_mul]; dsimp only [r]; rw [Nat.mul_comm h]
  refine ⟨hk,dN,add_le_add lead tail,?_⟩
  intro a ha hab rough
  have fac := List.pow_length_le_prod a.primeFactorsList (2^k)
    (fun q hq => (rough q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)).le)
  rw [Nat.prod_primeFactorsList ha.ne',← pow_mul] at fac
  have Nhi : N≤2^(L+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  have upper : 4*N^2≤2^(2*L+4) := calc
    _ ≤ 4*(2^(L+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nhi _)
    _ = _ := by rw [← pow_mul,show 2*L+4=(L+1)*2+2 by omega,pow_add]; ring
  have ex : k*a.primeFactorsList.length≤2*L+4 :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (fac.trans (hab.trans (hi.trans upper)))
  have trunc : L<(k+1)*(3200000*h) := by simpa only [Nat.mul_comm (3200000*h),k] using Nat.lt_mul_div_succ L (by positivity : 0<3200000*h)
  have lmax : L≤k*(6400000*h) := by
    have m := Nat.mul_le_mul_right (3200000*h) (by omega : k+1≤k*2)
    nlinarith only [trunc,m]
  refine Nat.le_of_mul_le_mul_left ?_ hk
  calc
    k*a.primeFactorsList.length ≤ 2*L+4 := ex
    _ ≤ k*(12800004*h) := by
      have one : 1≤k*h := Nat.mul_pos hk hp
      nlinarith only [lmax,one]

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private lemma sieve_moebius_rows (F : Finset ℕ) (D : ℕ) (pr : ∀ p ∈ F, p.Prime) (row : ℕ → ℂ) :
    (∑ t ∈ F.powerset.filter (fun t => sieveProduct t≤D), (-1:ℂ)^t.card*row (sieveProduct t)) =
      ∑ d ∈ (sieveProduct F).divisors.filter (fun d => d≤D), (μ d:ℂ)*row d := by
  classical
  have sf : Squarefree (sieveProduct F) := by
    unfold sieveProduct
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq pq => ?_) (fun p hp => (pr p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr pq)
  have inv (d : ℕ) (hd : d∣sieveProduct F) : sieveProduct d.primeFactors=d :=
    Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd hd)
  refine sum_bij' (fun t _ => sieveProduct t) (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨sub,le⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ id (mem_powerset.mp sub),sf.ne_zero⟩,le⟩
  · intro d hd
    obtain ⟨dv,le⟩ := mem_filter.mp hd
    have dvd := (Nat.mem_divisors.mp dv).1
    have sub := Nat.primeFactors_mono dvd sf.ne_zero
    change d.primeFactors⊆(∏ p ∈ F, p).primeFactors at sub
    rw [Nat.primeFactors_prod pr] at sub
    exact mem_filter.mpr ⟨mem_powerset.mpr sub,(inv d dvd).le.trans le⟩
  · intro t ht; exact Nat.primeFactors_prod (fun p h => pr p (mem_powerset.mp (mem_filter.mp ht).1 h))
  · intro d hd; exact inv d (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  · intro t ht
    have prime : ∀ p ∈ t, p.Prime := fun p h => pr p (mem_powerset.mp (mem_filter.mp ht).1 h)
    have sign : μ (sieveProduct t)=(-1:ℤ)^t.card := calc
      _ = ∏ p ∈ t, μ p := isMultiplicative_moebius.map_prod_of_prime t prime
      _ = ∏ _p ∈ t, (-1:ℤ) := prod_congr rfl (fun p hp => moebius_apply_prime (prime p hp))
      _ = _ := prod_const _
    rw [sign]; push_cast; rfl

private lemma sieve_clean_iff (F : Finset ℕ) (pr : ∀ p ∈ F, p.Prime) (m : ℕ) :
    (∀ q ∈ F, ¬q∣m) ↔ m.Coprime (sieveProduct F) := by
  rw [sieveProduct,Nat.coprime_prod_right_iff]
  exact forall_congr' (fun q => forall_congr' (fun h => (pr q h).coprime_iff_not_dvd.symm.trans Nat.coprime_comm))

/-- Truncate the small-prime screen for a weighted family whose integer labels
are distinct in one unit residue class. -/
theorem indexed_sieve_rows_of_mass {ι : Type*} (B N T y : ℕ) (np : 0<N) (tp : 0<T)
    (F : Finset ℕ) (prime : ∀ p∈F, p.Prime ∧ p≤y) (V : ℝ)
    (mass : ∀ S ⊆ F.powerset, (∀ s∈S, T<sieveProduct s) → (∑ s∈S, 1/(sieveProduct s:ℝ))≤V) (u : ZMod N) (hu : IsUnit u)
    (E : Finset ι) (f : ι → ℕ) (inj : Set.InjOn f ↑E)
    (sample : ∀ i∈E, f i≤B ∧ (f i:ZMod N)=u) (w : ι → ℂ) (M : ℝ) (mp : 0≤M)
    (weight : ∀ i∈E, ‖w i‖≤M) :
    ‖(∑ i ∈ E.filter (fun i => ∀ p∈F, ¬p∣f i), w i) -
      ∑ d ∈ (sieveProduct F).divisors.filter (fun d => d≤T), (μ d:ℂ) *
        ∑ i ∈ E.filter (fun i => d∣f i), w i‖ ≤
      M*((B:ℝ)/N*V+T*y) := by
  classical
  have e := weighted_cut_error M T F E f w weight
  rw [sieve_moebius_rows F T (fun p hp => (prime p hp).1) (fun d => ∑ i ∈ E.filter (fun i => d∣f i), w i)] at e
  have count := packet_from_mass B N T y np tp F prime V mass u hu (E.image f) (by
    intro m hm; obtain ⟨i,hi,rfl⟩ := mem_image.mp hm; exact sample i hi)
  rw [sum_image inj] at count
  exact e.trans (mul_le_mul_of_nonneg_left count mp)

#print axioms indexed_sieve_rows_of_mass

theorem indexed_rough_sieve_rows {ι : Type*} (B N T y : ℕ) (np : 0<N) (tp : 0<T)
    (F : Finset ℕ) (prime : ∀ p∈F, p.Prime ∧ p≤y) (u : ZMod N) (hu : IsUnit u)
    (E : Finset ι) (f : ι → ℕ) (inj : Set.InjOn f ↑E)
    (sample : ∀ i∈E, f i≤B ∧ (f i:ZMod N)=u) (w : ι → ℂ) (M : ℝ) (mp : 0≤M)
    (weight : ∀ i∈E, ‖w i‖≤M) :
    ‖(∑ i ∈ E.filter (fun i => ∀ p∈F, ¬p∣f i), w i) -
      ∑ d ∈ (sieveProduct F).divisors.filter (fun d => d≤T), (μ d:ℂ) *
        ∑ i ∈ E.filter (fun i => d∣f i), w i‖ ≤
      M*((B:ℝ)/N*(Real.exp (2*Real.sqrt y)/Real.sqrt T)+T*y) := by
  apply indexed_sieve_rows_of_mass B N T y np tp F prime _ _ u hu E f inj sample w M mp weight
  intro S sub large
  exact square_root_sieve_mass T y tp F prime S sub large

#print axioms indexed_rough_sieve_rows

/-- Divisor sieve at the actual row height. X controls the weight size independently. -/
theorem dyadic_weighted_sieve_rows (B N D k r X : ℕ) (hn : 0<N) (hk : 0<k) (xp : 0<X)
    (level : 2^(k*r)≤D) (F : Finset ℕ) (pr : ∀ p ∈ F, p.Prime ∧ p≤2^k)
    (u : ZMod N) (hu : IsUnit u) (E : Finset ℕ) (samples : ∀ m ∈ E, m≤B ∧ (m:ZMod N)=u)
    (w : ℕ → ℂ) (weights : ∀ m ∈ E, ‖w m‖≤Real.log X) :
    ‖(∑ m ∈ E.filter (fun m => ∀ p ∈ F, ¬p∣m), w m) -
      ∑ d ∈ (sieveProduct F).divisors.filter (fun d => d≤D), (μ d:ℂ) *
        ∑ m ∈ E.filter (fun m => d∣m), w m‖ ≤
      Real.log X*((B:ℝ)/N*(2*(k:ℝ)^16/(2:ℝ)^r)+D*(2^k:ℕ)) := by
  classical
  have err := weighted_cut_error (Real.log X) D F E id w weights
  simp only [id_eq] at err
  rw [sieve_moebius_rows F D (fun p hp => (pr p hp).1) (fun d => ∑ m ∈ E.filter (fun m => d∣m), w m)] at err
  exact err.trans (mul_le_mul_of_nonneg_left
    (packet_from_mass B N D (2^k) hn ((Nat.two_pow_pos _).trans_le level) F pr _
      (dyadic_boundary_mass D k r hk level F pr) u hu E samples)
    (Real.log_nonneg (by exact_mod_cast xp)))

#print axioms dyadic_weighted_sieve_rows

/-- Critical-height specialization, with the cofactor factor count and the full
weighted error in every unit class at the same short-divisor cutoff. -/
theorem critical_dyadic_roughness_packet (N B : ℕ) (hN : 0<N) (hB : 1<B)
    (lo : N^2≤B) (hi : B≤4*N^2) (big : 32≤Nat.log 2 (Nat.log 2 N)) :
    let L := Nat.log 2 N
    let h := Nat.log 2 L+1
    let k := L/(3200000*h)
    let D : ℕ := 2^(k*(32*h))
    0<k ∧ D^100000≤N ∧
      (∀ a : ℕ, 0<a → a≤B → (∀ p, p.Prime → p∣a → 2^k<p) →
        a.primeFactorsList.length≤12800004*h) ∧
      ∀ (F : Finset ℕ), (∀ q ∈ F, q.Prime ∧ q≤2^k) → ∀ (u : ZMod N), IsUnit u →
      ∀ (E : Finset ℕ), (∀ m ∈ E, m≤B ∧ (m:ZMod N)=u) →
      ∀ (w : ℕ → ℂ), (∀ m ∈ E, ‖w m‖≤Real.log B) →
        ‖(∑ m ∈ E.filter (fun m => m.Coprime (sieveProduct F)), w m) -
          ∑ d ∈ (sieveProduct F).divisors.filter (fun d => d≤D), (μ d:ℂ) *
            ∑ m ∈ E.filter (fun m => d∣m), w m‖ / Real.sqrt B ≤
            Real.log B*(4/(L:ℝ)^16+1/Real.sqrt N) := by
  intro L h k D
  obtain ⟨hk,hd,rate,factors⟩ := critical_dyadic_sieve_parameters N B hN lo hi big
  refine ⟨hk,hd,factors,?_⟩
  intro F pr u hu E samples w weights
  have prime : ∀ p ∈ F, p.Prime := fun p hp => (pr p hp).1
  simp_rw [← sieve_clean_iff F prime]
  rw [← sieve_moebius_rows F D prime (fun d => ∑ m ∈ E.filter (fun m => d∣m), w m)]
  exact (dyadic_roughness_packet B N D k (32*h) hB hN hk le_rfl hi F pr u hu E samples w weights).trans
    (mul_le_mul_of_nonneg_left rate (Real.log_nonneg (by exact_mod_cast hB.le)))

#print axioms critical_dyadic_roughness_packet
end
end HypothesisS
