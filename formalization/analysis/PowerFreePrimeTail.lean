module
public import CriticalPrimeBlocks
public import SquarefreePacket

/-! Power-free sieving of the signed critical prime rows. Small divisors use
two-class cancellation; larger divisors are counted on the product progression. -/
public section
open Finset ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction.Moebius Interval
open scoped Classical
namespace HypothesisS

/-- Cofactors without a nontrivial perfect kth-power divisor. -/
@[expose] def cofactorPowerFree (k t : ℕ) : Prop := ∀ d : ℕ, d^k∣t → d≤1

private lemma power_indicator {t k H : ℕ} (tp : 0<t) (kp : 0<k)
    (bound : ∀ d : ℕ, d^k∣t → d≤H) :
    (∑ d ∈ (Icc 1 H).filter (fun d : ℕ => d^k∣t),(μ d:ℂ)) =
      if cofactorPowerFree k t then 1 else 0 := by
  classical
  let e := t.factorization.mapRange (fun v => v/k) (Nat.zero_div k)
  have ele : e≤t.factorization := fun p => Nat.div_le_self _ _
  let h := e.prod (· ^ ·)
  have hp := Nat.pos_of_dvd_of_pos (Nat.prod_pow_dvd_of_le_factorization ele) tp
  have repr (d : ℕ) : d^k∣t ↔ d∣h := by
    by_cases dz : d=0
    · subst d; simp [zero_pow kp.ne',tp.ne',show h≠0 from hp.ne']
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ dz) tp.ne', Nat.factorization_pow,
      ← Nat.factorization_le_iff_dvd dz hp.ne',show h.factorization=e from Nat.factorization_prod_pow_eq_self_of_le_factorization ele]
    constructor
    · intro b p; apply (Nat.le_div_iff_mul_le kp).mpr; simpa [mul_comm] using b p
    · intro b p; have H := (Nat.le_div_iff_mul_le kp).mp (b p); simpa [mul_comm] using H
  have indices : (Icc 1 H).filter (fun d : ℕ => d^k∣t)=h.divisors := by
    ext d; rw [mem_filter,mem_Icc,Nat.mem_divisors,and_iff_left hp.ne']
    exact ⟨fun v => (repr d).mp v.2,fun v => ⟨⟨Nat.pos_of_dvd_of_pos v hp,bound _ ((repr d).mpr v)⟩,(repr d).mpr v⟩⟩
  have free : cofactorPowerFree k t ↔ h=1 := by
    constructor
    · intro v; have le := v h ((repr h).mpr (dvd_refl _)); omega
    · intro one d dd; exact Nat.le_of_dvd (by decide : 0<1) (one ▸ (repr d).mp dd)
  rw [indices,free]
  have val := congrArg (fun f : ArithmeticFunction ℤ => f h) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [coe_zeta_mul_apply,one_apply] at val
  split_ifs with hz
  · rw [hz]; simp
  · rw [ite_eq_right hz] at val; exact_mod_cast val

@[expose] noncomputable def markedTailPairs {N : ℕ} (Q Z : ℕ) (D W : ℝ) (u : ZMod N) :
    Finset (ℕ × ℕ) :=
  (((Ioc Q ⌊2*W⌋₊).filter (fun p => p.Prime ∧ p.Coprime N)) ×ˢ
    range (criticalGridEnd N Q 1 W)).filter (fun x =>
    D<(x.2:ℝ) ∧ Z<(x.1*x.2).minFac ∧ (x.1:ZMod N)*x.2=u ∧ x.1*x.2≤⌊2*W⌋₊)

@[expose] noncomputable def markedPairWeight (D W : ℝ) (g : ℝ → ℂ) (x : ℕ × ℕ) : ℂ :=
  (Real.log x.1:ℂ)*(cofactorMu D x.2*g ((x.1:ℝ)*x.2/W))

lemma shared_as_pairs {N : ℕ} (Q Z a : ℕ) (D W : ℝ) (u : ZMod N) (g : ℝ → ℂ)
    (wp : 0<W) (right : ∀ x,2≤x → g x=0) :
    sharedPrimeTail Q Z a D W u g =
    ∑ x ∈ (markedTailPairs Q Z D W u).filter (fun x => a∣x.2), markedPairWeight D W g x := by
  classical
  unfold sharedPrimeTail markedTailPairs
  conv_rhs => rw [filter_filter,sum_filter,sum_product]
  apply sum_congr rfl; intro p _
  rw [sum_filter,mul_sum]
  apply sum_congr rfl; intro t _
  by_cases ok : D<(t:ℝ) ∧ a∣t ∧ Z<(p*t).minFac ∧ (p:ZMod N)*t=u
  · obtain ⟨dt,dv,rough,eq⟩ := ok
    by_cases pt : p*t≤⌊2*W⌋₊
    · simp [dt,dv,rough,eq,pt,markedPairWeight,cofactorMu]
    · have gt := Nat.lt_of_floor_lt (lt_of_not_ge pt)
      have zero := right ((p:ℝ)*t/W) ((le_div_iff₀ wp).mpr (by exact_mod_cast gt.le))
      simp [dt,dv,rough,eq,pt,zero]
  · have fail : ¬((D<(t:ℝ) ∧ Z<(p*t).minFac ∧ (p:ZMod N)*t=u ∧ p*t≤⌊2*W⌋₊) ∧ a∣t) :=
      fun h => ok ⟨h.1.1,h.2,h.1.2.1,h.1.2.2.1⟩
    simp [ok,fail]

#print axioms shared_as_pairs

/-- The full signed prime row evaluated at its actual product locations. -/
lemma signed_tail_as_pairs {N : ℕ} (Q Z : ℕ) (D W : ℝ) (u : ZMod N) (g : ℝ → ℂ)
    (wp : 0<W) (right : ∀ x,2≤x → g x=0) :
    signedMarkedBand Q ⌊2*W⌋₊ Z D W u g =
      ∑ x ∈ markedTailPairs Q Z D W u, markedPairWeight D W g x := by
  simpa [sharedPrimeTail,signedMarkedBand] using shared_as_pairs Q Z 1 D W u g wp right

#print axioms signed_tail_as_pairs

lemma marked_pair_properties {N Q Z : ℕ} {D W : ℝ} {u : ZMod N}
    (dp : 0≤D) (large : ⌊2*W⌋₊≤Q^2) (x : ℕ × ℕ) (hx : x∈markedTailPairs Q Z D W u) :
    Q<x.1 ∧ x.1.Prime ∧ 0<x.2 ∧ x.2≤Q ∧ ((x.1*x.2:ℕ):ZMod N)=u ∧ x.1*x.2≤⌊2*W⌋₊ := by
  obtain ⟨rect,dt,_,eq,cap⟩ := mem_filter.mp hx
  obtain ⟨bound,pr,_⟩ := mem_filter.mp (mem_product.mp rect).1
  have cut := (mem_Ioc.mp bound).1
  have tp : 0<x.2 := by exact_mod_cast dp.trans_lt dt
  have side : x.2≤Q := by
    by_contra! lt
    have h := Nat.mul_lt_mul_of_lt_of_lt cut lt
    rw [← sq] at h; exact h.not_ge (cap.trans large)
  exact ⟨cut,pr,tp,side,by simpa only [Nat.cast_mul] using eq,cap⟩

#print axioms marked_pair_properties

/-- A squarefree retained cofactor makes the physical product squarefree. -/
lemma marked_squarefree_product {N Q Z : ℕ} {D W : ℝ} {u : ZMod N} {x : ℕ × ℕ}
    (dp : 0≤D) (large : ⌊2*W⌋₊≤Q^2) (hx : x∈markedTailPairs Q Z D W u)
    (free : cofactorPowerFree 2 x.2) : Squarefree (x.1*x.2) := by
  obtain ⟨cut,pr,tp,side,_,_⟩ := marked_pair_properties dp large x hx
  have cop := pr.coprime_iff_not_dvd.mpr (fun dv => cut.not_ge ((Nat.le_of_dvd tp dv).trans side))
  refine (Nat.squarefree_mul cop).mpr ⟨pr.squarefree, Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro d prime dv
  exact prime.one_lt.not_ge (free d (by simpa only [sq] using dv))

#print axioms marked_squarefree_product

/-- A product below the square of the large-prime cutoff determines its pair. -/
lemma marked_product_injective {N Q Z : ℕ} {D W : ℝ} (u : ZMod N)
    (dp : 0≤D) (large : ⌊2*W⌋₊≤Q^2) :
    Set.InjOn (fun x : ℕ × ℕ => x.1*x.2) ↑(markedTailPairs Q Z D W u) := by
  have props := marked_pair_properties (u:=u) (Z:=Z) dp large
  intro x hx y hy eq
  obtain ⟨cut,pr,_,_,_,_⟩ := props x hx
  obtain ⟨_,other,_,side,_,_⟩ := props y hy
  have dv : x.1∣y.1*y.2 := by change x.1*x.2=y.1*y.2 at eq; rw [← eq]; exact dvd_mul_right _ _
  have same : x.1=y.1 := (Nat.prime_dvd_prime_iff_eq pr other).mp ((pr.dvd_mul.mp dv).resolve_right
    (fun d => cut.not_ge ((Nat.le_of_dvd (props y hy).2.2.1 d).trans side)))
  apply Prod.ext same
  exact Nat.eq_of_mul_eq_mul_left pr.pos (by change x.1*x.2=y.1*y.2 at eq; rwa [← same] at eq)

#print axioms marked_product_injective

lemma power_row_card {N Q Z m : ℕ} [NeZero N] {D W : ℝ} (u : ZMod N) (hu : IsUnit u)
    (dp : 0≤D) (mp : 0<m) (large : ⌊2*W⌋₊≤Q^2)
    (E : Finset (ℕ × ℕ)) (sub : E⊆markedTailPairs Q Z D W u) (divs : ∀ x∈E,m∣x.2) :
    (E.card:ℝ)≤(⌊2*W⌋₊:ℝ)/(N*m)+1 := by
  classical
  let f (x : ℕ × ℕ) := x.1*x.2
  have props (x) (hx : x∈E) := marked_pair_properties dp large x (sub hx)
  have inj : Set.InjOn f ↑E := (marked_product_injective u dp large).mono sub
  by_cases ne : E.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have md (x) (hx : x∈E) := (divs x hx).trans (dvd_mul_left x.2 x.1)
    have cop := ((ZMod.isUnit_iff_coprime (f x) N).mp ((props x hx).2.2.2.2.1 ▸ hu)).of_dvd_left (md x hx)
    rw [← card_image_of_injOn inj]
    apply divisor_row_card _ _ _ (Nat.pos_of_ne_zero (NeZero.ne N)) mp cop u
    intro b hb; obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact ⟨(props y hy).2.2.2.2.2,(props y hy).2.2.2.2.1,md y hy⟩
  · rw [not_nonempty_iff_eq_empty.mp ne]; simp; positivity

#print axioms power_row_card

lemma marked_pair_weight_bound {N Q Z : ℕ} {D W : ℝ} {u : ZMod N} (g h : ℝ → ℂ)
    (hh : MemLp h 2 volume) (prim : ∀ l r,l≤r → g r-g l=∫ z in l..r,h z)
    (right : ∀ x,2≤x → g x=0) (unit : (∫ x,‖h x‖^2)≤1) (wp : 0<W) (dp : 0≤D)
    {x : ℕ × ℕ} (hx : x∈markedTailPairs Q Z D W u) :
    ‖markedPairWeight D W g x‖≤2*D*Real.log ⌊2*W⌋₊ := by
  obtain ⟨rect,_,_,_,_⟩ := mem_filter.mp hx
  obtain ⟨bd,pr,_⟩ := mem_filter.mp (mem_product.mp rect).1
  have ppos : 0<(x.1:ℝ) := by exact_mod_cast pr.pos
  have logs := Real.log_le_log ppos (by exact_mod_cast (mem_Ioc.mp bd).2 : (x.1:ℝ)≤⌊2*W⌋₊)
  have gg := energy_test_bound g h hh prim right unit ((x.1:ℝ)*x.2/W) (by positivity)
  rw [markedPairWeight,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pr.pos))]
  exact (mul_le_mul logs (mul_le_mul (cofactorMu_bound dp _) gg (norm_nonneg _) dp)
    (by positivity) ((Real.log_nonneg (by exact_mod_cast pr.pos)).trans logs)).trans_eq (by ring)

#print axioms marked_pair_weight_bound

@[expose] noncomputable def divisorContribution (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℂ) (d : ℕ) :=
  ∑ x ∈ E.filter (fun x => d∣x.2),w x

private lemma large_power_rows {N Q Z : ℕ} [NeZero N] {D W : ℝ} (u : ZMod N) (hu : IsUnit u)
    (dp : 0≤D) (large : ⌊2*W⌋₊≤Q^2) (E : Finset (ℕ × ℕ)) (sub : E⊆markedTailPairs Q Z D W u)
    (w : ℕ × ℕ → ℂ) (M : ℝ) (mp : 0≤M) (cap : ∀ x∈E, ‖w x‖≤M)
    (K H s : ℕ) (kp : 0<K) :
    (∑ d ∈ Ioc K H, ‖(μ d:ℂ)*divisorContribution E w (d^(2+s))‖)≤
      M*((⌊2*W⌋₊:ℝ)/N/((K:ℝ)*(K:ℝ)^s)+H) := by
  let B := ⌊2*W⌋₊
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have kr : 0<(K:ℝ) := by exact_mod_cast kp
  have each (d : ℕ) (hd : d∈Ioc K H) :
      ‖(μ d:ℂ)*divisorContribution E w (d^(2+s))‖≤M*((B:ℝ)/N*((1/(d:ℝ)^2)/(K:ℝ)^s)+1) := by
    have kd := (mem_Ioc.mp hd).1
    have dr : 0<(d:ℝ) := by exact_mod_cast kp.trans kd
    let S := E.filter (fun x => d^(2+s)∣x.2)
    have cnt := power_row_card u hu dp (pow_pos (kp.trans kd) _) large S ((filter_subset ..).trans sub)
      (fun x hx => (mem_filter.mp hx).2)
    have wt : ‖divisorContribution E w (d^(2+s))‖≤(S.card:ℝ)*M := calc
      _ ≤ ∑ x ∈ S,‖w x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ S,M := sum_le_sum (fun x hx => cap _ (mem_filter.mp hx).1)
      _ = _ := by simp [nsmul_eq_mul]
    have mu : ‖(μ d:ℂ)‖≤1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d)
    have density : (B:ℝ)/(N*(d:ℝ)^(2+s))≤(B:ℝ)/N*((1/(d:ℝ)^2)/(K:ℝ)^s) := calc
      _ = (B:ℝ)/N*((1/(d:ℝ)^2)/(d:ℝ)^s) := by rw [pow_add]; field_simp
      _ ≤ _ := by gcongr
    rw [norm_mul]
    calc
      _ ≤ 1*((S.card:ℝ)*M) := mul_le_mul mu wt (norm_nonneg _) (by norm_num)
      _ ≤ _ := by rw [one_mul,mul_comm _ M]; apply mul_le_mul_of_nonneg_left _ mp; push_cast at cnt; exact cnt.trans (add_le_add density le_rfl)
  have tail : (∑ d ∈ Ioc K H,1/(d:ℝ)^2)≤1/(K:ℝ) := by
    by_cases kh : K≤H
    · simp only [one_div]; exact (sum_Ioc_inv_sq_le_sub (α:=ℝ) kp.ne' kh).trans (sub_le_self _ (by positivity))
    · rw [Ioc_eq_empty (by omega),sum_empty]; positivity
  refine (sum_le_sum each).trans ?_
  rw [←mul_sum,sum_add_distrib,←mul_sum,←sum_div]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  have count : ((H-K:ℕ):ℝ)≤H := by exact_mod_cast Nat.sub_le H K
  apply mul_le_mul_of_nonneg_left _ mp
  refine add_le_add ?_ count
  calc
    _ ≤ (B:ℝ)/N*((1/(K:ℝ))/(K:ℝ)^s) := by gcongr
    _ = _ := by ring

private lemma power_expansion (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℂ) (k H : ℕ) (kp : 0<k)
    (data : ∀ x∈E,0<x.2 ∧ ∀ d : ℕ,d^k∣x.2 → d≤H) :
    (∑ x ∈ E.filter (fun x => cofactorPowerFree k x.2),w x) =
    ∑ d ∈ Icc 1 H,(μ d:ℂ)*divisorContribution E w (d^k) := by
  classical
  conv_rhs => enter [2,d]; rw [divisorContribution,sum_filter,mul_sum]
  rw [sum_comm (s:=Icc 1 H),sum_filter]
  apply sum_congr rfl; intro x hx
  have e := congrArg (fun z : ℂ => z*w x) (power_indicator (data x hx).1 kp (data x hx).2)
  rw [sum_mul,sum_filter] at e
  simp only [ite_mul,one_mul,zero_mul] at e
  rw [← e]; apply sum_congr rfl; intro d _
  by_cases yes : d^k∣x.2 <;> simp [yes]

@[expose] noncomputable def survivingPairs {N : ℕ} (Q Z a : ℕ) (D W : ℝ) (u : ZMod N) :=
  (markedTailPairs Q Z D W u).filter (fun x => ¬a∣x.2)

/-- The critical large-prime cutoff exceeds the square root of the whole packet. -/
lemma critical_tail_cutoff {X W : ℝ} (x2 : 2≤X) (wp : 0<W) (wh : W≤X^2001) :
    ⌊2*W⌋₊≤⌊2*X^1002⌋₊^2 := by
  let Q := ⌊2*X^1002⌋₊
  let B := ⌊2*W⌋₊
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have qb : X^1002≤(Q:ℝ) := by
    have cut := Nat.lt_floor_add_one (2*X^1002)
    change 2*X^1002<(Q:ℝ)+1 at cut; linarith only [cut,one_le_pow₀ x1 (n:=1002)]
  have bb : (B:ℝ)≤2*W := Nat.floor_le (by positivity)
  have b2 : (B:ℝ)≤X^2002 := bb.trans ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring))
  have pq := pow_le_pow_left₀ (pow_nonneg xp.le 1002) qb 2
  exact_mod_cast (b2.trans ((pow_le_pow_right₀ x1 (by decide : 2002≤2004)).trans ((by ring : X^2004=(X^1002)^2).le.trans pq)))

#print axioms critical_tail_cutoff

/-- The original signed prime tail in one class after removing shared cofactors
and cofactors divisible by a nontrivial kth power. -/
@[expose] noncomputable def powerFreePrimeTail {N : ℕ} (Q Z a k : ℕ) (D W : ℝ)
    (u : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ x ∈ (survivingPairs Q Z a D W u).filter (fun x => cofactorPowerFree k x.2),markedPairWeight D W g x

lemma surviving_divisor_row {N : ℕ} (Q Z a b : ℕ) (D W : ℝ) (u : ZMod N) (g : ℝ → ℂ)
    (wp : 0<W) (right : ∀ x,2≤x → g x=0) :
    divisorContribution (survivingPairs Q Z a D W u) (markedPairWeight D W g) b =
      sharedPrimeTail Q Z b D W u g-sharedPrimeTail Q Z (a.lcm b) D W u g := by
  rw [shared_as_pairs _ _ _ _ _ _ _ wp right,shared_as_pairs _ _ _ _ _ _ _ wp right]
  simp only [divisorContribution,survivingPairs,filter_filter,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl; intro x _
  by_cases av : a∣x.2 <;> by_cases bv : b∣x.2 <;> simp [av,bv,Nat.lcm_dvd_iff]

#print axioms surviving_divisor_row

private lemma split_power_rows {N : ℕ} (Q Z a k K H : ℕ) (D W : ℝ) (u : ZMod N) (g : ℝ → ℂ)
    (kp : 0<k) (k1 : 1≤K) (kh : K≤H) (wp : 0<W) (right : ∀ x,2≤x → g x=0)
    (data : ∀ x∈survivingPairs Q Z a D W u,0<x.2 ∧ ∀ d : ℕ,d^k∣x.2 → d≤H) :
    let R (d : ℕ) := (μ d:ℂ)*divisorContribution (survivingPairs Q Z a D W u) (markedPairWeight D W g) (d^k)
    powerFreePrimeTail Q Z a k D W u g =
      signedMarkedBand Q ⌊2*W⌋₊ Z D W u g-sharedPrimeTail Q Z a D W u g+
        (∑ d ∈ Ioc 1 K,R d)+(∑ d ∈ Ioc K H,R d) := by
  intro R
  rw [powerFreePrimeTail,power_expansion _ _ k H kp data]
  change (∑ d ∈ Icc 1 H,R d)=_
  have ident : Icc 1 H=(insert 1 (Ioc 1 K)) ∪ Ioc K H := by ext d; simp; omega
  have disj : Disjoint (insert 1 (Ioc 1 K)) (Ioc K H) := by rw [disjoint_left]; intro d; simp; omega
  rw [ident,sum_union disj,sum_insert (by simp)]
  congr 2
  simp only [R,one_pow,moebius_apply_one,Int.cast_one,one_mul]
  rw [surviving_divisor_row _ _ _ _ _ _ _ _ wp right,Nat.lcm_one_right]
  simp [sharedPrimeTail,signedMarkedBand]

private lemma power_sieve_cutoff (X W : ℝ) (N s : ℕ) (x2 : 2≤X) (scale : X^1000=(N:ℝ))
    (wl : X^1999≤W) (wh : W≤X^2001) (ss : s≤1) :
    ∃ K : ℕ, 1≤K ∧ K≤⌊X^600⌋₊ ∧
      (K:ℝ)^(2+s)≤X^((196:ℝ)/100) ∧
      (K:ℝ)*(X^((2:ℝ)/100)*(X^999/Real.sqrt W))≤X^((-48:ℝ)/100) ∧
      Real.sqrt W/N≤4*X^((-48:ℝ)/100)*((K:ℝ)*(K:ℝ)^s) := by
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have np : 0<(N:ℝ) := scale ▸ pow_pos xp _
  have wp := (pow_pos xp 1999).trans_le wl
  let r := Real.sqrt W
  have rp : 0<r := Real.sqrt_pos.mpr wp
  have rootexp (t : ℝ) : (X^t)^2=X^(t*2) := (Real.rpow_mul_natCast xp.le t 2).symm
  have low : X^((1999:ℝ)/2)≤r := (Real.le_sqrt (by positivity) wp.le).mpr (by
    rw [rootexp]; norm_num; exact wl)
  have high : r≤X^((2001:ℝ)/2) := Real.sqrt_le_iff.mpr ⟨by positivity,by rw [rootexp]; norm_num; exact wh⟩
  let q := X^((48:ℝ)/100)
  let Y := max 1 (q*r/N)
  let T := if s=0 then Y else Real.sqrt Y
  let K := ⌊T⌋₊
  have yp : 1≤Y := le_max_left ..
  have tp : 1≤T := by
    dsimp only [T]; split
    · exact yp
    · exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using yp)
  have k1 : 1≤K := Nat.le_floor (by simpa using tp)
  have kpos : (1:ℝ)≤K := by exact_mod_cast k1
  have kt : (K:ℝ)≤T := Nat.floor_le (by linarith)
  have tf : T≤2*(K:ℝ) := by linarith only [Nat.lt_floor_add_one T,kpos]
  have kl : (K:ℝ)≤Y := kt.trans (by dsimp only [T]; split; exact le_rfl; exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith only [yp,sq_nonneg (Y-1)]⟩)
  have ycap : Y≤X^((98:ℝ)/100) := by
    refine max_le (Real.one_le_rpow x1 (by norm_num)) ((div_le_iff₀ np).mpr ?_)
    refine (mul_le_mul_of_nonneg_left high (show 0≤q by positivity)).trans_eq ?_
    dsimp only [q]; rw [←scale,←Real.rpow_natCast X 1000,←Real.rpow_add xp,←Real.rpow_add xp]; norm_num
  have kc : K≤⌊X^600⌋₊ := Nat.le_floor ((kl.trans ycap).trans (by
    rw [←Real.rpow_natCast X 600]; exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)))
  have short : (K:ℝ)^(2+s)≤Y^2 := by
    by_cases zero : s=0
    · rw [zero]; exact pow_le_pow_left₀ (Nat.cast_nonneg K) kl 2
    · have one : s=1 := by omega
      have bound : (K:ℝ)≤Real.sqrt Y := by simpa only [T,ite_eq_right zero] using kt
      have ksq : (K:ℝ)^2≤Y := (pow_le_pow_left₀ (Nat.cast_nonneg K) bound 2).trans_eq (Real.sq_sqrt (by linarith))
      rw [one]; change (K:ℝ)^3≤Y^2
      rw [pow_succ,sq Y]
      exact mul_le_mul ksq kl (Nat.cast_nonneg _) (by linarith)
  have factor : Y≤4*((K:ℝ)*(K:ℝ)^s) := by
    by_cases zero : s=0
    · have bound : Y≤2*(K:ℝ) := by simpa only [T,ite_eq_left zero] using tf
      rw [zero,pow_zero,mul_one]; linarith
    · have one : s=1 := by omega
      have rt : Real.sqrt Y≤2*(K:ℝ) := by simpa only [T,ite_eq_right zero] using tf
      have h := mul_self_le_mul_self (Real.sqrt_nonneg Y) rt
      rw [Real.mul_self_sqrt (by linarith)] at h; rw [one,pow_one]; nlinarith only [h]
  let M := X^((2:ℝ)/100)*(X^999/r)
  have mp : 0≤M := by dsimp [M]; positivity
  have mcap : M≤X^((-48:ℝ)/100) := by
    dsimp only [M]; rw [←mul_div_assoc,div_le_iff₀ rp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (Real.rpow_nonneg xp.le _))
    rw [←Real.rpow_natCast X 999,←Real.rpow_add xp,←Real.rpow_add xp]; norm_num
  have ym : q*r/N*M≤X^((-48:ℝ)/100) := by
    have eq : q*r/N*M=X^((-50:ℝ)/100) := by
      dsimp only [q,M]
      rw [show X^((48:ℝ)/100)*r/N*(X^((2:ℝ)/100)*(X^999/r))=
        X^((48:ℝ)/100)*X^((2:ℝ)/100)*X^999/N by field_simp]
      rw [←scale,←Real.rpow_natCast X 999,←Real.rpow_natCast X 1000,←Real.rpow_add xp,
        ←Real.rpow_add xp,←Real.rpow_sub xp]; norm_num
    exact eq.le.trans (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num))
  refine ⟨K,k1,kc,short.trans ((pow_le_pow_left₀ (by linarith) ycap 2).trans_eq (by rw [rootexp]; norm_num)),?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right kl mp).trans ?_
    change max 1 (q*r/N)*M≤_; rw [max_mul_of_nonneg _ _ mp,one_mul]; exact max_le mcap ym
  · have raw := (le_max_right 1 (q*r/N)).trans factor
    have inv : X^((-48:ℝ)/100)*q=1 := by dsimp only [q]; rw [←Real.rpow_add xp]; norm_num
    calc
      r/N = X^((-48:ℝ)/100)*(q*r/N) := by rw [←mul_div_assoc,←mul_assoc,inv,one_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_left raw (Real.rpow_nonneg xp.le _)).trans_eq (by ring)

private lemma long_scale_bound (X W D : ℝ) (N B K H s : ℕ) (x2 : 2≤X) (wp : 0<W)
    (np : 0<(N:ℝ)) (dx : D≤X^((1:ℝ)/100))
    (k1 : 1≤K) (hcap : (H:ℝ)≤X^600)
    (bcap : (B:ℝ)≤2*W) (logs : Real.log B≤200300*X^((1:ℝ)/100))
    (height : Real.sqrt W/N≤4*X^((-48:ℝ)/100)*((K:ℝ)*(K:ℝ)^s))
    (low : X^999≤Real.sqrt W) :
    (2*D*Real.log B)*((B:ℝ)/N/((K:ℝ)*(K:ℝ)^s)+H)/Real.sqrt W≤
      4000000*X^((-46:ℝ)/100) := by
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have kp : 0<(K:ℝ) := by exact_mod_cast k1
  have sw := Real.sqrt_pos.mpr wp
  have vol : (B:ℝ)/N/((K:ℝ)*(K:ℝ)^s)/Real.sqrt W≤8*X^((-48:ℝ)/100) := by
    have S : (B:ℝ)/Real.sqrt W≤2*Real.sqrt W := (div_le_iff₀ sw).mpr (by nlinarith only [bcap,Real.sq_sqrt wp.le])
    have v : (B:ℝ)/N/((K:ℝ)*(K:ℝ)^s)/Real.sqrt W≤(2*Real.sqrt W/N)/((K:ℝ)*(K:ℝ)^s) := by
      rw [show (B:ℝ)/N/((K:ℝ)*(K:ℝ)^s)/Real.sqrt W=((B:ℝ)/Real.sqrt W/N)/((K:ℝ)*(K:ℝ)^s) by ring]
      gcongr
    apply v.trans
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_div_assoc 2]
    exact (mul_le_mul_of_nonneg_left height (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have edge : (H:ℝ)/Real.sqrt W≤X^((-48:ℝ)/100) := by
    apply (div_le_iff₀ sw).mpr
    calc
      _ ≤ X^600 := hcap
      _ ≤ X^((-48:ℝ)/100)*X^999 := by
        rw [← Real.rpow_natCast X 600,← Real.rpow_natCast X 999,← Real.rpow_add xp]
        exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
      _ ≤ _ := by gcongr
  have pos : 0≤Real.log B := by exact Real.log_natCast_nonneg _
  have wt : 2*D*Real.log B≤400600*(X^((1:ℝ)/100)*X^((1:ℝ)/100)) := by
    have m := mul_le_mul dx logs pos (Real.rpow_nonneg xp.le _); linarith only [m]
  have net : ((B:ℝ)/N/((K:ℝ)*(K:ℝ)^s)+H)/Real.sqrt W≤9*X^((-48:ℝ)/100) := by rw [add_div]; linarith only [vol,edge]
  rw [mul_div_assoc]
  refine (mul_le_mul wt net (by positivity) (by positivity)).trans ?_
  rw [show 400600*(X^((1:ℝ)/100)*X^((1:ℝ)/100))*(9*X^((-48:ℝ)/100))=
    3605400*((X^((1:ℝ)/100)*X^((1:ℝ)/100))*X^((-48:ℝ)/100)) by ring,
    ←Real.rpow_add xp,←Real.rpow_add xp]
  norm_num
  gcongr; norm_num

/-- Squarefree or cubefree cofactors throughout the critical window. The large prime cutoff, Möbius weight and energy test
are those of the original mixed row. -/
theorem critical_power_free_tail :
    ∃ C : ℝ, 0<C ∧ ∀ (N a s : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    1<a → (a:ℝ)≤X^((1:ℝ)/100) → s≤1 →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖(signedMarkedBand Q B Z D W u g-signedMarkedBand Q B Z D W v g)-
      (powerFreePrimeTail Q Z a (2+s) D W u g-powerFreePrimeTail Q Z a (2+s) D W v g)‖/Real.sqrt W≤
      C*X^((-46:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := critical_shared_prime_at_height
  refine ⟨3*C+8000000,by linarith,?_⟩
  intro N a s inst W D X Q Z B even x2 wl wh d1 dx ap ax ss u v hu hv g h hh prim left right unit
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  obtain ⟨K,k1,kh,kpow,kshort,klong⟩ := power_sieve_cutoff X W N s x2 scale wl wh ss
  let H := ⌊X^600⌋₊
  let E (z : ZMod N) := survivingPairs Q Z a D W z
  let w := markedPairWeight D W g
  let R (z : ZMod N) (d : ℕ) := (μ d:ℂ)*divisorContribution (E z) w (d^(2+s))
  let S (b : ℕ) (z : ZMod N) := sharedPrimeTail Q Z b D W z g
  let F (z : ZMod N) := signedMarkedBand Q B Z D W z g
  let V (z : ZMod N) := powerFreePrimeTail Q Z a (2+s) D W z g
  let G (z : ZMod N) := ∑ d ∈ Ioc K H,R z d
  let A := ∑ d ∈ Ioc 1 K,(R u d-R v d)
  let r := Real.sqrt W
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  have rp : 0<r := Real.sqrt_pos.mpr wp
  have dp : 0≤D := by linarith
  have bb : (B:ℝ)≤2*W := Nat.floor_le (by positivity)
  have big : B≤Q^2 := critical_tail_cutoff x2 wp wh
  have Esub (z : ZMod N) : E z⊆markedTailPairs Q Z D W z := filter_subset ..
  have data (z : ZMod N) (x) (hx : x∈E z) : 0<x.2 ∧ ∀ d : ℕ, d^(2+s)∣x.2 → d≤H := by
    obtain ⟨rect,dt,_,_,cap⟩ := mem_filter.mp (Esub z hx)
    have tp : 0<x.2 := by exact_mod_cast dp.trans_lt dt
    refine ⟨tp,?_⟩
    intro d dv
    have tc := even_tail_cofactor_bound W x.1 x.2 wh (mem_Ioc.mp (mem_filter.mp (mem_product.mp rect).1).1).1
      ((by exact_mod_cast cap : (x.1:ℝ)*x.2≤B).trans bb)
    have ds : d^2≤x.2 := Nat.le_of_dvd tp ((show d^2∣d^(2+s) by rw [pow_add]; exact dvd_mul_right ..).trans dv)
    have sq : (d:ℝ)^2≤(X^600)^2 := (by exact_mod_cast ds : (d:ℝ)^2≤x.2).trans
      (tc.le.trans ((pow_le_pow_right₀ x1 (by decide : 999≤1200)).trans_eq (by ring)))
    exact Nat.le_floor (le_of_sq_le_sq sq (by positivity))
  have split (z : ZMod N) : V z=F z-S a z+(∑ d ∈ Ioc 1 K,R z d)+G z :=
    split_power_rows Q Z a _ K H D W z g (by omega) k1 kh wp right (data z)
  let M := X^((2:ℝ)/100)*(X^999/r)
  have mp : 0≤M := by dsimp [M]; positivity
  have bound (b : ℕ) (bp : 1<b) (bx : (b:ℝ)≤X^((198:ℝ)/100)) :
      ‖S b u-S b v‖/r≤C*M :=
    row N b W D even x2 wl wh d1 dx bp bx u v hu hv g h hh prim left right unit
  have shared := bound a ap (ax.trans (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)))
  have short (d : ℕ) (hd : d∈Ioc 1 K) : ‖R u d-R v d‖/r≤2*C*M := by
    obtain ⟨dpos,lim⟩ := mem_Ioc.mp hd
    let b := d^(2+s)
    have bp : 1<b := one_lt_pow₀ dpos (by omega)
    have power : (b:ℝ)≤X^((196:ℝ)/100) := by
      dsimp only [b]; push_cast
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast lim : (d:ℝ)≤K) _).trans kpow
    have bx := power.trans (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (196:ℝ)/100≤198/100))
    have lab := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<a) (by omega : 0<b)) (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    have lb : 1<a.lcm b := bp.trans_le (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_right a b))
    have lx : ((a.lcm b:ℕ):ℝ)≤X^((198:ℝ)/100) := calc
      _ ≤ (a:ℝ)*b := by exact_mod_cast lab
      _ ≤ X^((1:ℝ)/100)*X^((196:ℝ)/100) := mul_le_mul ax power (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by rw [←Real.rpow_add xp]; exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
    have id : R u d-R v d=(μ d:ℂ)*((S b u-S b v)-(S (a.lcm b) u-S (a.lcm b) v)) := by
      dsimp only [R,E,w,S,b]; rw [surviving_divisor_row _ _ _ _ _ _ _ _ wp right,surviving_divisor_row _ _ _ _ _ _ _ _ wp right]; ring
    rw [id,norm_mul,mul_div_assoc]
    have m : ‖(μ d:ℂ)‖≤1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d)
    have tri := div_le_div_of_nonneg_right (norm_sub_le (S b u-S b v) (S (a.lcm b) u-S (a.lcm b) v)) rp.le
    rw [add_div] at tri
    refine (mul_le_mul_of_nonneg_right m (by positivity)).trans ?_
    rw [one_mul]; linarith only [tri,bound b bp bx,bound _ lb lx]
  have As : ‖A‖/r≤2*C*X^((-48:ℝ)/100) := calc
    _ ≤ (∑ d ∈ Ioc 1 K,‖R u d-R v d‖)/r := div_le_div_of_nonneg_right (norm_sum_le ..) rp.le
    _ ≤ ∑ _d ∈ Ioc 1 K,2*C*M := by rw [sum_div]; exact sum_le_sum short
    _ ≤ (K:ℝ)*(2*C*M) := by simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]; gcongr; exact_mod_cast Nat.sub_le K 1
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left kshort (by positivity)
  have den : X^999≤r := (Real.le_sqrt (by positivity) wp.le).mpr ((by ring : (X^999)^2=X^1998).le.trans
    ((pow_le_pow_right₀ x1 (by decide : 1998≤1999)).trans wl))
  have logs : Real.log B≤200300*X^((1:ℝ)/100) := by
    have bl : 1≤B := Nat.le_floor (by push_cast; linarith only [wl,one_le_pow₀ x1 (n:=1999)])
    have bl2 := bb.trans ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring : X*X^2001=X^2002))
    have lr := Real.log_le_log (by exact_mod_cast bl : 0<(B:ℝ)) bl2
    rw [Real.log_pow] at lr
    have sm := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/100)
    push_cast at lr; linarith only [lr,sm,Real.rpow_nonneg xp.le ((1:ℝ)/100)]
  have bigcost (z : ZMod N) (hz : IsUnit z) : ‖G z‖/r≤4000000*X^((-46:ℝ)/100) := by
    have mpos := mul_nonneg (by positivity : 0≤2*D) (Real.log_natCast_nonneg B)
    have tail := large_power_rows z hz dp big (E z) (Esub z) w _ mpos
      (fun x hx => marked_pair_weight_bound g h hh prim right unit wp dp (Esub z hx)) K H s k1
    have Gnorm := (norm_sum_le (Ioc K H) (R z)).trans tail
    exact (div_le_div_of_nonneg_right Gnorm rp.le).trans (long_scale_bound X W D N B K H s x2 wp np dx k1
      (Nat.floor_le (by positivity)) bb logs klong den)
  have id : (F u-F v)-(V u-V v)=((S a u-S a v)-A)-(G u-G v) := by
    rw [split u,split v]; dsimp only [A]; rw [sum_sub_distrib]; ring
  change ‖(F u-F v)-(V u-V v)‖/r≤_
  rw [id]
  have tri := (norm_sub_le ((S a u-S a v)-A) (G u-G v)).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  have raw := div_le_div_of_nonneg_right tri rp.le
  simp only [add_div] at raw
  have rowSize : M≤X^((-48:ℝ)/100) := (le_mul_of_one_le_left mp (by exact_mod_cast k1 : (1:ℝ)≤K)).trans kshort
  have cmp := Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (-48:ℝ)/100≤-46/100)
  have first := mul_le_mul_of_nonneg_left (rowSize.trans cmp) cp.le
  have second := mul_le_mul_of_nonneg_left cmp (show 0≤2*C by positivity)
  linarith only [raw,shared,As,bigcost u hu,bigcost v hv,first,second]

#print axioms critical_power_free_tail

private noncomputable def freeCofactors (N Q B Z a k : ℕ) (D : ℝ) :=
  (markedCofactors N Q B Z a D).filter (cofactorPowerFree k)

/-- The same unweighted prime table with a power-free cofactor filter. -/
@[expose] noncomputable def powerFreeBlockTail {N : ℕ} (Q B L Z a k : ℕ) (D W : ℝ)
    (u : ZMod N) (g : ℝ → ℂ) : ℂ :=
  blockCountTail Q B L W ((markedCofactors N Q B Z a D).filter (cofactorPowerFree k)) (cofactorMu D) (fun t => u*(t:ZMod N)⁻¹) g

private lemma free_reindex {N : ℕ} [NeZero N] (Q Z a k : ℕ) (W D : ℝ) (u : ZMod N)
    (hu : IsUnit u) (wp : 0<W) (d1 : 1≤D) (qp : 0<Q) (zq : Z≤Q) (g : ℝ → ℂ) :
    let B := ⌊2*W⌋₊
    powerFreePrimeTail Q Z a k D W u g =
      primeTailByCofactor Q B W (freeCofactors N Q B Z a k D) (cofactorMu D) (fun t => u*(t:ZMod N)⁻¹) g := by
  classical
  intro B
  let E := (survivingPairs Q Z a D W u).filter (fun x => cofactorPowerFree k x.2)
  let T := freeCofactors N Q B Z a k D
  let P (t : ℕ) := primeSlice Q (B/t) (u*(t:ZMod N)⁻¹)
  have eq (p t : ℕ) : (p,t)∈E ↔ t∈T ∧ p∈P t := by
    have equiv := surviving_pair_iff Q Z a W D u hu wp d1 qp zq p t
    change (_ ∧ _) ↔ (_ ∧ _) at equiv
    simp only [mem_filter] at equiv
    simp only [E,T,P,freeCofactors,survivingPairs,markedTailPairs,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨⟨pp,tv⟩,dt,rough,row,pt⟩,no⟩,free⟩
      obtain ⟨pres,tm⟩ := equiv.mp ⟨pp,tv,⟨dt,rough,row⟩,no,pt⟩
      exact ⟨⟨tm,free⟩,pres⟩
    · rintro ⟨⟨tm,free⟩,pres⟩
      obtain ⟨pp,tv,⟨dt,rough,row⟩,no,pt⟩ := equiv.mpr ⟨pres,tm⟩
      exact ⟨⟨⟨⟨pp,tv⟩,dt,rough,row,pt⟩,no⟩,free⟩
  have ident : E=(T.sigma P).image (fun z => (z.2,z.1)) := by
    ext x; obtain ⟨p,t⟩ := x
    rw [eq,mem_image]
    constructor
    · intro h; exact ⟨⟨t,p⟩,mem_sigma.mpr h,rfl⟩
    · rintro ⟨⟨t',p'⟩,h,eqn⟩; cases eqn; exact mem_sigma.mp h
  change (∑ x ∈ E,markedPairWeight D W g x)=_
  rw [ident,sum_image (by intro x _ y _ eqn; obtain ⟨t,p⟩ := x; obtain ⟨t',p'⟩ := y; cases eqn; rfl),sum_sigma]
  unfold primeTailByCofactor ordinaryTailRow
  apply sum_congr rfl; intro t _
  rw [mul_sum]; apply sum_congr rfl; intro p _; dsimp only [markedPairWeight]; ring

/-- A uniform comparison of the original signed row with the filtered block
table for squarefree and cubefree cofactors at every critical height. -/
theorem critical_power_free_blocks :
    ∃ C : ℝ, 0<C ∧ ∀ (N a s : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    let L := ⌊X⌋₊*N
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    1<a → (a:ℝ)≤X^((1:ℝ)/100) → s≤1 →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖(signedMarkedBand Q B Z D W u g-signedMarkedBand Q B Z D W v g)-
      (powerFreeBlockTail Q B L Z a (2+s) D W u g-powerFreeBlockTail Q B L Z a (2+s) D W v g)‖/Real.sqrt W≤
      C*X^((-46:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := critical_power_free_tail
  refine ⟨C+6409600,by linarith,?_⟩
  intro N a s inst W D X Q Z B L even x2 wl wh d1 dx ap ax ss u v hu hv g h hh prim left right unit
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  have qp : 0<Q := Nat.le_floor (by push_cast; linarith only [one_le_pow₀ x1 (n:=1002)])
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have zq : Z≤Q := by
    apply Nat.floor_mono
    calc
      Real.log N/400000 ≤ (N:ℝ) := by linarith [Real.log_le_sub_one_of_pos np]
      _ = X^1000 := scale.symm
      _ ≤ 2*X^1002 := by linarith only [pow_le_pow_right₀ x1 (by decide : 1000≤1002),pow_nonneg xp.le 1002]
  let F (z : ZMod N) := signedMarkedBand Q B Z D W z g
  let V (z : ZMod N) := powerFreePrimeTail Q Z a (2+s) D W z g
  let M (z : ZMod N) := powerFreeBlockTail Q B L Z a (2+s) D W z g
  let T := freeCofactors N Q B Z a (2+s) D
  have one (z : ZMod N) (hz : IsUnit z) : ‖V z-M z‖/Real.sqrt W≤3204800*X^((-48:ℝ)/100) := by
    dsimp only [V,M,powerFreeBlockTail]
    rw [free_reindex _ _ _ _ _ _ _ hz wp d1 qp zq]
    apply critical_block_count_error W D T _ _ g h hh prim right unit x2 wl wh (by linarith) dx
    intro t ht
    obtain ⟨tp,lim⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp ht).1).1
    exact ⟨tp,(Nat.le_div_iff_mul_le qp).mp lim,cofactorMu_bound (by linarith) t⟩
  have primary := row N a s W D even x2 wl wh d1 dx ap ax ss
    u v hu hv g h hh prim left right unit
  change ‖(F u-F v)-(V u-V v)‖/Real.sqrt W≤_ at primary
  change ‖(F u-F v)-(M u-M v)‖/Real.sqrt W≤_
  have id : (F u-F v)-(M u-M v)=((F u-F v)-(V u-V v))+((V u-M u)-(V v-M v)) := by ring
  rw [id]
  have tri := (norm_add_le ((F u-F v)-(V u-V v)) ((V u-M u)-(V v-M v))).trans (add_le_add (le_refl _) (norm_sub_le _ _))
  have raw := div_le_div_of_nonneg_right tri (Real.sqrt_nonneg W)
  simp only [add_div] at raw
  have loss := Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (-48:ℝ)/100≤-46/100)
  linarith only [raw,primary,one u hu,one v hv,loss]

#print axioms critical_power_free_blocks

open Filter

/-- Total absolute error across all actual small inputs and critical half-dyadic heights.
The squarefree or cubefree choice may vary by packet. -/
theorem mixed_power_free_packets :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let A := (Real.log N)^2*(Real.log (Real.log N))^4
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let L := ⌊X⌋₊*N
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (k : ℕ → ℕ) (s : ℕ → ℕ → ℕ)
      (u v : ℕ → ℕ → ZMod N) (g h : ℕ → ℕ → ℝ → ℂ),
    (∀ j ∈ J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^((1:ℝ)/100) ∧ k j≤1) →
    (∀ j ∈ J, ∀ n ∈ Icc 2 ⌊2*A⌋₊, 2≤s j n ∧ s j n≤n ∧ IsUnit (u j n) ∧ IsUnit (v j n) ∧
      MemLp (h j n) 2 volume ∧ (∀ l r, l≤r → g j n r-g j n l=∫ x in l..r,h j n x) ∧
      (∀ x, x≤1 → g j n x=0) ∧ (∀ x, 2≤x → g j n x=0) ∧ (∫ x, ‖h j n x‖^2)≤1) →
    (∑ j ∈ J, ∑ n ∈ Icc 2 ⌊2*A⌋₊,
      ‖(signedMarkedBand Q ⌊2*W j⌋₊ Z (D j) (W j) (u j n) (g j n)-
         signedMarkedBand Q ⌊2*W j⌋₊ Z (D j) (W j) (v j n) (g j n))-
       (powerFreeBlockTail Q ⌊2*W j⌋₊ L Z (s j n) (2+k j) (D j) (W j) (u j n) (g j n)-
        powerFreeBlockTail Q ⌊2*W j⌋₊ L Z (s j n) (2+k j) (D j) (W j) (v j n) (g j n))‖/Real.sqrt (W j))
      ≤ C*X^((-44:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := critical_power_free_blocks
  refine ⟨C,cp,?_⟩
  have window := mixed_labels_fit_power ((1:ℝ)/100000) (by norm_num)
  filter_upwards [sum_mixed_input_errors cp.le,sum_mixed_packet_errors cp.le,window] with N inputs heights win
  intro inst X A Q Z L W even J D k s u v g h packets tests
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have xp : 0<X := Real.rpow_pos_of_pos np _
  have scale : X^((1:ℝ)/100)=(N:ℝ)^((1:ℝ)/100000) := by
    dsimp only [X]; rw [←Real.rpow_mul np.le]; norm_num
  have labels : (⌊2*A⌋₊:ℝ)≤X^((1:ℝ)/100) := by
    rw [scale]; refine (Nat.floor_le (by dsimp [A]; positivity)).trans ?_
    dsimp only [A]; nlinarith only [win,mul_nonneg (sq_nonneg (Real.log N)) (pow_nonneg (sq_nonneg (Real.log (Real.log N))) 2)]
  let E (j n : ℕ) :=
    ‖(signedMarkedBand Q ⌊2*W j⌋₊ Z (D j) (W j) (u j n) (g j n)-
       signedMarkedBand Q ⌊2*W j⌋₊ Z (D j) (W j) (v j n) (g j n))-
     (powerFreeBlockTail Q ⌊2*W j⌋₊ L Z (s j n) (2+k j) (D j) (W j) (u j n) (g j n)-
      powerFreeBlockTail Q ⌊2*W j⌋₊ L Z (s j n) (2+k j) (D j) (W j) (v j n) (g j n))‖/Real.sqrt (W j)
  let f := X^((-2:ℝ)/100)
  have fp : 0<f := Real.rpow_pos_of_pos xp _
  have lift := heights J (fun j => ∑ n ∈ Icc 2 ⌊2*A⌋₊,E j n*f) (fun j hj => (packets j hj).2.1)
  have each (j) (hj : j∈J) : (∑ n ∈ Icc 2 ⌊2*A⌋₊,E j n*f)≤C*X^((-47:ℝ)/100) := by
    apply inputs
    intro n hn big _
    obtain ⟨sp,sn,hu,hv,hh,prim,left,right,unit⟩ := tests j hj n hn
    obtain ⟨wl,wh,d1,dx,k1⟩ := packets j hj
    have ax := (show (s j n:ℝ)≤⌊2*A⌋₊ by exact_mod_cast sn.trans (mem_Icc.mp hn).2).trans labels
    have one := row N (s j n) (k j) (W j) (D j) even big wl wh d1 dx sp ax k1
      (u j n) (v j n) hu hv (g j n) (h j n) hh prim left right unit
    refine (mul_le_mul_of_nonneg_right one fp.le).trans_eq ?_
    change C*X^((-46:ℝ)/100)*X^((-2:ℝ)/100)=C*X^((-48:ℝ)/100)
    rw [mul_assoc,←Real.rpow_add xp]; norm_num
  have total := lift each
  simp_rw [←sum_mul] at total
  change (∑ j ∈ J,∑ n ∈ Icc 2 ⌊2*A⌋₊,E j n)≤_
  apply le_of_mul_le_mul_right (a:=f) _ fp
  refine total.trans_eq ?_
  change C*X^((-46:ℝ)/100)=C*X^((-44:ℝ)/100)*X^((-2:ℝ)/100)
  rw [mul_assoc,←Real.rpow_add xp]; norm_num

#print axioms mixed_power_free_packets

end HypothesisS
