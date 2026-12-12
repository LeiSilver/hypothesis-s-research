module
public import SharedMarkComplement
public import SharedPrimeMark
public import VaughanPacket

/-! Cancellation of the part of the critical signed mixed row with a
prescribed cofactor divisor, and simultaneous removal of the input prime bases. -/
public section
open Finset ArithmeticFunction MeasureTheory
open scoped Interval ArithmeticFunction.Moebius
namespace HypothesisS

private noncomputable def residual (R r : ℕ) : ℝ :=
  if r≤R ∨ ¬r.Prime then vonMangoldt r else 0

private noncomputable def divisibilitySum (S : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ S.filter (fun r => r∣k), c r

private lemma screened_prefix {N : ℕ} (hn : 0<N) (j b : ℕ) (u v : ZMod N)
    (hu : IsUnit u) (hv : IsUnit v) (S : Finset ℕ) (c : ℕ → ℝ)
    (pos : ∀ r ∈ S, 0<r) (nn : ∀ r ∈ S,0≤c r) :
    |cofactorClassSum 0 j {b} u (divisibilitySum S c)-
     cofactorClassSum 0 j {b} v (divisibilitySum S c)|≤∑ r ∈ S,c r := by
  have rows (z : ZMod N) : cofactorClassSum 0 j {b} z (divisibilitySum S c)=
      ∑ r ∈ S,c r*(gridCount (0/b/r) (j/b/r) (b*r) z:ℝ) := by
    simp only [cofactorClassSum,sum_singleton,divisibilitySum,sum_filter]
    rw [sum_comm]; apply sum_congr rfl; intro r hr
    rw [← sum_filter,cofactor_divisor_row (f:=fun _ => c r) 0 j b r (pos r hr) z]
    simp only [sum_const,nsmul_eq_mul,gridCount,mul_comm]
  rw [rows,rows,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro r hr
  rw [← mul_sub,abs_mul,abs_of_nonneg (nn r hr)]
  simpa using mul_le_mul_of_nonneg_left (grid_count_difference hn (0/b/r) (j/b/r) (b*r) u v hu hv) (nn r hr)

private lemma residual_mass (R Q : ℕ) :
    ∑ r ∈ Ioc 0 Q,residual R r≤Chebyshev.psi R+(Chebyshev.psi Q-Chebyshev.theta Q) := by
  let V (r : ℕ) := if ¬r.Prime then vonMangoldt r else 0
  have low : ∑ r ∈ Ioc 0 Q,(if r≤R then vonMangoldt r else 0)≤Chebyshev.psi R := by
    rw [← sum_filter,Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg (fun r h => mem_Icc.mpr ⟨Nat.zero_le _,(mem_filter.mp h).2⟩)
      (fun _ _ _ => vonMangoldt_nonneg)
  have powers : ∑ r ∈ Ioc 0 Q,V r=Chebyshev.psi Q-Chebyshev.theta Q := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
  calc
    _ ≤ ∑ r ∈ Ioc 0 Q,((if r≤R then vonMangoldt r else 0)+V r) := by
      apply sum_le_sum; intro r _
      by_cases h : r≤R <;> by_cases p : r.Prime <;> simp [residual,V,h,p,vonMangoldt_nonneg]
    _ ≤ _ := by rw [sum_add_distrib,powers]; linarith only [low]

private noncomputable def lowComplement (R Q k : ℕ) : ℝ :=
  Real.log k-divisibilitySum (Ioc 0 Q) (residual R) k

private lemma low_energy {N : ℕ} (hn : 0<N) (B R Q b : ℕ) (bp : 0<b) (bb : 1≤B)
    (W : ℝ) (w1 : 1≤W) (edge : 2*W≤(B+1:ℕ) ∧ ((B+1:ℕ):ℝ)≤3*W) (u v : ZMod N)
    (hu : IsUnit u) (hv : IsUnit v) (g h : ℝ → ℂ) (hh : MemLp h 2 volume)
    (prim : ∀ l r, l≤r → g r-g l=∫ x in l..r,h x) (right : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖h x‖^2)≤1) :
    ‖testedCofactorSum B W {b} u g (lowComplement R Q)-testedCofactorSum B W {b} v g (lowComplement R Q)‖≤
      2*(2*Real.log B+Chebyshev.psi R+(Chebyshev.psi Q-Chebyshev.theta Q)) := by
  have mass := residual_mass R Q
  have nn (r : ℕ) : 0≤residual R r := by unfold residual; split_ifs <;> simp [vonMangoldt_nonneg]
  have lp := Real.log_nonneg (by exact_mod_cast bb : (1:ℝ)≤B)
  apply cofactor_energy_of_prefix B W w1 edge {b} (by simpa using bp) u v _ _
    (by linarith [sum_nonneg (fun r (_ : r∈Ioc 0 Q) => nn r)]) _ g h hh prim right unit
  intro j jb
  have logdif : |(∑ k ∈ classFactors 0 j b u,Real.log k)-(∑ k ∈ classFactors 0 j b v,Real.log k)|≤2*Real.log B := by
    by_cases zero : j=0
    · simp [zero,classFactors]; linarith
    · have lj := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero zero) (by exact_mod_cast jb : (j:ℝ)≤B)
      have raw := marked_divisor_log hn 0 j b 1 (by decide) (Nat.pos_of_ne_zero zero) u v hu hv
      simp at raw
      linarith
  have divdif := screened_prefix hn j b u v hu hv (Ioc 0 Q) (residual R)
    (fun r h => (mem_Ioc.mp h).1) (fun r _ => nn r)
  simp only [cofactorClassSum,sum_singleton] at divdif ⊢
  simp only [lowComplement,sum_sub_distrib]
  rw [sub_sub_sub_comm]
  rw [abs_le] at logdif divdif ⊢
  constructor <;> linarith only [logdif.1,logdif.2,divdif.1,divdif.2,mass]

private lemma grid_end_row {N R b p : ℕ} [NeZero N] (W : ℝ) (wp : 0<W) (rp : 0<R)
    (pr : R<p) (bp : 0<b) (u : ZMod N) (g : ℝ → ℂ)
    (left : ∀ x, x≤1 → g x=0) (right : ∀ x, 2≤x → g x=0) :
    (∑ k ∈ (Ioc 0 (⌊2*W⌋₊/b/p)).filter (fun k : ℕ => ((b*p:ℕ):ZMod N)*k=u),g ((b:ℝ)*(k*p)/W)) =
      ∑ k ∈ (range (criticalGridEnd N R b W)).filter (fun k : ℕ => (b:ZMod N)*p*k=u),g ((p:ℝ)*(k*(b/W))) := by
  have pp := rp.trans pr
  have rr : 0<(R:ℝ)*b*N := by
    have np := Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  have threshold := (div_le_iff₀ rr).mp (Nat.le_ceil (2*W/((R:ℝ)*b*N)))
  have cap (k : ℕ) : k≤⌊2*W⌋₊/b/p ↔ ((k*p*b:ℕ):ℝ)≤2*W := by
    rw [Nat.le_div_iff_mul_le pp,Nat.le_div_iff_mul_le bp,Nat.le_floor_iff (by positivity)]
  simp only [Nat.cast_mul]
  have same (k : ℕ) : (b:ℝ)*(k*p)/W=p*(k*(b/W)) := by ring
  simp_rw [same]
  apply sum_subset
  · intro k hk
    obtain ⟨hb,eq⟩ := mem_filter.mp hk
    obtain ⟨kp,sz⟩ := mem_Ioc.mp hb
    refine mem_filter.mpr ⟨mem_range.mpr ?_,eq⟩
    by_contra! large
    have lb : (⌈2*W/((R:ℝ)*b*N)⌉₊:ℝ)*N≤k := by
      change ⌈2*W/((R:ℝ)*b*N)⌉₊*N≤k at large
      simpa only [Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr large
    have low := mul_le_mul_of_nonneg_right lb (by positivity : 0≤(R:ℝ)*b)
    have strict := mul_lt_mul_of_pos_left (by exact_mod_cast pr : (R:ℝ)<p) (by positivity : 0<(k:ℝ)*b)
    have high := (cap k).mp sz
    push_cast at high
    nlinarith only [threshold,low,strict,high]
  · intro k hk miss
    obtain ⟨_,eq⟩ := mem_filter.mp hk
    by_cases kz : k=0
    · simp [kz,left 0 (by norm_num)]
    · have large : ¬k≤⌊2*W⌋₊/b/p := fun h => miss (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero kz,h⟩,eq⟩)
      have bound := lt_of_not_ge (large ∘ (cap k).mpr)
      push_cast at bound
      apply right; rw [← same,le_div_iff₀ wp]; nlinarith only [bound]

private noncomputable def middle (R Q k : ℕ) : ℝ :=
  divisibilitySum ((Ioc R Q).filter Nat.Prime) (fun r => Real.log r) k

private lemma middle_is_grid {N R Q b : ℕ} [NeZero N] (W : ℝ) (wp : 0<W) (rp : 0<R) (bp : 0<b)
    (u : ZMod N) (hu : IsUnit u) (g : ℝ → ℂ) (left : ∀ x, x≤1 → g x=0) (right : ∀ x, 2≤x → g x=0) :
    testedCofactorSum ⌊2*W⌋₊ W {b} u g (middle R Q)=criticalPrimeGrid R Q b W u g := by
  classical
  let B := ⌊2*W⌋₊
  let P := (Ioc R Q).filter Nat.Prime
  let A := classFactors 0 B b u
  let f (k : ℕ) := g ((b:ℝ)*k/W)
  let row (p : ℕ) := ∑ t ∈ (range (criticalGridEnd N R b W)).filter
    (fun t : ℕ => (b:ZMod N)*p*t=u), g ((p:ℝ)*(t*(b/W)))
  have one (p) (hp : p∈P) :
      (∑ k ∈ A.filter (fun k => p∣k), f k)=row p := by
    have pp := (mem_filter.mp hp).2.pos
    have step := cofactor_divisor_row 0 B b p pp u (fun t => f (t*p))
    have recover (k) (hk : k∈A.filter (fun k => p∣k)) : k/p*p=k := Nat.div_mul_cancel (mem_filter.mp hk).2
    calc
      _ = ∑ k ∈ A.filter (fun k => p∣k), f (k/p*p) := sum_congr rfl (fun k hk => by rw [recover k hk])
      _ = _ := step.trans (by simpa [B,f,row] using grid_end_row W wp rp (mem_Ioc.mp (mem_filter.mp hp).1).1 bp u g left right)
  have reindex : testedCofactorSum B W {b} u g (middle R Q)=∑ p ∈ P,(Real.log p:ℂ)*row p := by
    simp only [testedCofactorSum,sum_singleton]
    change (∑ k ∈ A,f k*((∑ p ∈ P.filter (fun p => p∣k),Real.log p:ℝ):ℂ))=_
    conv_lhs => enter [2,k]; rw [sum_filter]
    simp only [Complex.ofReal_sum,mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro p hp
    rw [← one p hp,mul_sum,sum_filter]
    apply sum_congr rfl; intro k _
    by_cases d : p∣k <;> simp [d,f,mul_comm]
  rw [reindex]; unfold criticalPrimeGrid
  symm
  apply sum_subset
  · intro p h; exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  · intro p hp miss
    have nc : ¬p.Coprime N := fun h => miss (mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2,h⟩)
    have empty : ((range (criticalGridEnd N R b W)).filter (fun t : ℕ => (b:ZMod N)*p*t=u))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro t ht
      have eq := (mem_filter.mp ht).2
      exact nc ((ZMod.isUnit_iff_coprime p N).mp (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (eq ▸ hu))))
    simp [empty]

/-- Long outer factors of a product after prescribing its cofactor divisor. -/
@[expose] noncomputable def outerTail (Q : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ k.divisors.filter (fun r => Q<r),w r

private lemma split_outer {R Q k : ℕ} (kp : 0<k) :
    outerTail Q vonMangoldt k=lowComplement R Q k-middle R Q k := by
  have all := k.divisors.sum_filter_add_sum_filter_not (fun r => Q<r) vonMangoldt
  simp only [not_lt,vonMangoldt_sum] at all
  let P := Ioc 0 Q
  have eq : k.divisors.filter (fun r => r≤Q)=P.filter (fun r => r∣k) := by
    ext r; simp only [P,mem_filter,Nat.mem_divisors,mem_Ioc]
    constructor
    · rintro ⟨⟨dv,_⟩,rq⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos dv kp,rq⟩,dv⟩
    · rintro ⟨⟨_,rq⟩,dv⟩; exact ⟨⟨dv,kp.ne'⟩,rq⟩
  have mids : (Ioc R Q).filter Nat.Prime = P.filter (fun r => R<r ∧ r.Prime) := by
    ext r; simp only [P,mem_filter,mem_Ioc]; constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃⟩
    · exact ⟨⟨(Nat.zero_le R).trans_lt h₁,h₂⟩,h₁,h₃⟩
    · exact ⟨⟨h₃.1,h₂⟩,h₃.2⟩
  have sum_split : (∑ r ∈ P.filter (fun r => r∣k),vonMangoldt r)=
      divisibilitySum P (residual R) k+middle R Q k := by
    simp only [middle,mids,divisibilitySum,sum_filter,← sum_add_distrib]
    apply sum_congr rfl; intro r _
    by_cases dv : r∣k <;> by_cases pr : r.Prime <;> by_cases cut : r≤R <;>
      simp_all [residual,not_lt,vonMangoldt_apply_prime]
  rw [eq,sum_split] at all
  unfold outerTail lowComplement
  linarith only [all]

private lemma critical_low_constants (X W : ℝ) (x2 : 2≤X) (wl : X^1999≤W) (wh : W≤X^2001) :
    let R := ⌈X^995⌉₊
    let Q := ⌊2*X^1002⌋₊
    let B := ⌊2*W⌋₊
    R≤Q ∧ 1≤B ∧ 1≤W ∧ (2*W≤(B+1:ℕ) ∧ ((B+1:ℕ):ℝ)≤3*W) ∧
    2*(2*Real.log B+Chebyshev.psi R+(Chebyshev.psi Q-Chebyshev.theta Q))≤20000*X^995 ∧
    X^999*Real.sqrt X≤Real.sqrt W := by
  intro R Q B
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have w1 := (one_le_pow₀ x1 (n:=1999)).trans wl
  have rlo := Nat.le_ceil (X^995)
  have ru : (R:ℝ)≤2*X^995 := (Nat.ceil_lt_add_one (pow_nonneg xp.le 995)).le.trans
    (by linarith only [one_le_pow₀ x1 (n:=995)])
  have rq : R≤Q := Nat.le_floor (ru.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (by decide)) (by norm_num)))
  have bb : 1≤B := Nat.le_floor (by push_cast; linarith)
  have boundB : (B:ℝ)≤X^2002 := (Nat.floor_le (by linarith : 0≤2*W)).trans
    ((mul_le_mul x2 wh (by linarith) xp.le).trans_eq (by ring))
  have lb := Real.log_le_log (by exact_mod_cast bb : 0<(B:ℝ)) boundB
  rw [Real.log_pow] at lb
  have xlog := Real.log_le_sub_one_of_pos xp
  have psi := (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg R)).trans (mul_le_mul_of_nonneg_left ru
    (by have := Real.log_nonneg (by norm_num : (1:ℝ)≤4); linarith))
  have lg4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have qb : (Q:ℝ)≤(X^502)^2 := (Nat.floor_le (by positivity : 0≤2*X^1002)).trans (calc
    _ ≤ X^2*X^1002 := mul_le_mul_of_nonneg_right (by nlinarith only [x2,sq_nonneg (X-1)]) (pow_nonneg xp.le _)
    _ = _ := by ring)
  have sq := (Real.sqrt_le_iff.mpr ⟨pow_nonneg xp.le 502,qb⟩)
  have rp : 0<R := by exact_mod_cast (pow_pos xp 995).trans_le rlo
  have qp : 1≤Q := le_trans rp rq
  have lq := Real.log_le_log (by exact_mod_cast qp : 0<(Q:ℝ)) qb
  rw [← pow_mul,Real.log_pow] at lq
  have loss := (Chebyshev.psi_sub_theta_le (by exact_mod_cast qp : (1:ℝ)≤Q)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ)≤2)) (show Real.log Q≤1004*X by push_cast at lq; linarith)
    (Real.log_nonneg (by exact_mod_cast qp)) (by positivity))
  have root := (Real.le_sqrt (mul_nonneg (pow_nonneg xp.le 999) (Real.sqrt_nonneg X)) (by linarith : 0≤W)).mpr
    (show (X^999*Real.sqrt X)^2≤W by rw [mul_pow,Real.sq_sqrt xp.le]; convert wl using 1; ring)
  have lin : X≤X^995 := by simpa using (pow_le_pow_right₀ x1 (by decide : 1≤995))
  have pw : X^502*X≤X^995 := by rw [show X^502*X=X^503 by ring]; exact pow_le_pow_right₀ x1 (by decide)
  refine ⟨rq,bb,w1,⟨?_,?_⟩,?_,root⟩
  · exact_mod_cast (Nat.lt_floor_add_one (2*W)).le
  · push_cast; linarith only [Nat.floor_le (by linarith : 0≤2*W),w1]
  · push_cast at lb
    nlinarith only [lb,xlog,psi,mul_le_mul_of_nonneg_right lg4 (pow_nonneg xp.le 995),loss,lin,pw,pow_nonneg xp.le 995]

/-- Uniform cancellation of the full long von Mangoldt row after prescribing
one divisor of the cofactor, including the critical two-class energy test. -/
theorem critical_long_divisible_mangoldt :
    ∃ C : ℝ, 0<C ∧ ∀ (N b : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 0<b → (b:ℝ)≤X^6 →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖testedCofactorSum ⌊2*W⌋₊ W {b} u g (outerTail Q vonMangoldt)-
     testedCofactorSum ⌊2*W⌋₊ W {b} v g (outerTail Q vonMangoldt)‖≤C*X^995 := by
  obtain ⟨G,gp,grid⟩ := energy_prime_grid_absolute
  refine ⟨20000+G,by linarith,?_⟩
  intro N b inst W X Q even x2 wl wh bp bx u v hu hv g h hh prim left right unit
  let R := ⌈X^995⌉₊
  let B := ⌊2*W⌋₊
  have xp : 0<X := by linarith
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  have wp := (pow_pos xp 1999).trans_le wl
  have rp : 0<R := by exact_mod_cast (pow_pos xp 995).trans_le (Nat.le_ceil _)
  obtain ⟨rq,bb,w1,edge,coeff,_⟩ := critical_low_constants X W x2 wl wh
  have low := (low_energy hn B R Q b bp bb W w1 edge u v hu hv g h hh prim right unit).trans coeff
  by_cases bc : b.Coprime N
  · have mid := grid N R Q b W x2 wl wh (Nat.le_ceil _) rq (.inr ⟨even,Nat.floor_le (by positivity)⟩)
      bp bx bc u v hu hv g h hh prim left right unit
    have split (z : ZMod N) (hz : IsUnit z) :
        testedCofactorSum B W {b} z g (outerTail Q vonMangoldt)=
        testedCofactorSum B W {b} z g (lowComplement R Q)-criticalPrimeGrid R Q b W z g := by
      rw [← middle_is_grid W wp rp bp z hz g left right]
      simp only [B,testedCofactorSum,sum_singleton,← sum_sub_distrib]
      apply sum_congr rfl; intro k hk
      rw [split_outer (R:=R) ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hk).1).1),
        Complex.ofReal_sub,mul_sub]
    rw [split u hu,split v hv,sub_sub_sub_comm]
    exact (norm_sub_le ..).trans ((add_le_add low mid).trans_eq (by ring))
  · have empty (z : ZMod N) (hz : IsUnit z) : classFactors 0 B b z=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact bc ((ZMod.isUnit_iff_coprime b N).mp (isUnit_of_mul_isUnit_left ((mem_filter.mp hk).2 ▸ hz)))
    simp [testedCofactorSum,empty u hu,empty v hv,B,mul_nonneg (show 0≤20000+G by linarith) (pow_nonneg xp.le 995)]

#print axioms critical_long_divisible_mangoldt

private lemma prime_loss_in_grid {N b : ℕ} [NeZero N] (W : ℝ) (bp : 0<b)
    (u : ZMod N) (hu : IsUnit u) (g h : ℝ → ℂ) (hh : MemLp h 2 volume)
    (prim : ∀ l r, l≤r → g r-g l=∫ x in l..r,h x) (right : ∀ x, 2≤x → g x=0)
    (energy : (∫ x, ‖h x‖^2)≤1) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    2≤X → X^1999≤W → W≤X^2001 →
    ‖testedCofactorSum ⌊2*W⌋₊ W {b} u g (outerTail Q vonMangoldt)-
      testedCofactorSum ⌊2*W⌋₊ W {b} u g (outerTail Q ordinaryMark)‖/Real.sqrt W≤2*(10000000/X^107) := by
  classical
  intro X Q x2 wl wh
  have xp : 0<X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  let B := ⌊2*W⌋₊
  let A := classFactors 0 B b u
  let V (k : ℕ) := k.divisors.filter (fun r => Q<r)
  let S := A.sigma V
  let encode (s : (k : ℕ) × ℕ) : ℕ × ℕ := (s.2,b*(s.1/s.2))
  let f (z : ℕ × ℕ) := g ((z.1:ℝ)*z.2/W)
  let loss (r : ℕ) : ℂ := ((vonMangoldt r-ordinaryMark r:ℝ):ℂ)
  have fac (s) (hs : s∈S) : (encode s).1*(encode s).2=b*s.1 := by
    obtain ⟨_,hr⟩ := mem_sigma.mp hs
    have dv := Nat.dvd_of_mem_divisors (mem_filter.mp hr).1
    dsimp only [encode]
    rw [mul_left_comm,Nat.mul_div_cancel' dv]
  have inj : Set.InjOn encode (S : Set _) := by
    intro s hs t ht eq
    have same := (fac s hs).symm.trans ((congrArg (fun a : ℕ × ℕ => a.1*a.2) eq).trans (fac t ht))
    have first := Nat.eq_of_mul_eq_mul_left bp same
    have second := congrArg Prod.fst eq
    cases s; cases t; simp_all [encode]
  have err := critical_mangoldt_tail W 2 u hu (S.image encode) f x2 wl wh (by norm_num) (by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨ak,vr⟩ := mem_sigma.mp hs
    obtain ⟨kd,cut⟩ := mem_filter.mp vr
    obtain ⟨bounds,congr⟩ := mem_filter.mp ak
    have kl := (mem_Ioc.mp bounds).1
    have ku := (mem_Ioc.mp bounds).2
    have size := (Nat.le_div_iff_mul_le bp).mp ku
    have eq := fac s hs
    have prod : (encode s).1*(encode s).2≤B := by rw [eq,mul_comm]; exact size
    have kp : 0<s.1 := (Nat.zero_le _).trans_lt kl
    have tp := Nat.div_pos (Nat.le_of_dvd kp (Nat.dvd_of_mem_divisors kd)) (Nat.pos_of_mem_divisors kd)
    refine ⟨(Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1≤X)
      (by decide : 1001≤1002)) (by norm_num : (0:ℝ)≤2))).trans_lt cut,Nat.mul_pos bp tp,?_,?_,?_⟩
    · rw [← Nat.cast_mul]; exact (by exact_mod_cast prod : (((encode s).1*(encode s).2:ℕ):ℝ)≤B).trans (Nat.floor_le (by positivity))
    · rw [← Nat.cast_mul,eq,Nat.cast_mul]; exact congr
    · apply energy_test_bound g h hh prim right energy; positivity)
  rw [sum_image inj,sum_sigma] at err
  have bound : ‖testedCofactorSum B W {b} u g (outerTail Q vonMangoldt)-
      testedCofactorSum B W {b} u g (outerTail Q ordinaryMark)‖≤
      ∑ k ∈ A, ∑ r ∈ V k,‖loss r*f (encode ⟨k,r⟩)‖ := by
    simp only [testedCofactorSum,sum_singleton,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro k hk
    rw [← mul_sub,← Complex.ofReal_sub]
    simp only [outerTail,← sum_sub_distrib,Complex.ofReal_sum,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro r hr
    have eq := fac ⟨k,r⟩ (mem_sigma.mpr ⟨hk,hr⟩)
    dsimp only [loss,f]
    have er : ((encode ⟨k,r⟩).1:ℝ)*(encode ⟨k,r⟩).2=(b:ℝ)*k := by exact_mod_cast eq
    rw [er,mul_comm (g _)]
  exact (div_le_div_of_nonneg_right bound (Real.sqrt_nonneg _)).trans err

private lemma long_prime_grid {N Q b : ℕ} [NeZero N] (W : ℝ) (wp : 0<W) (qp : 0<Q) (bp : 0<b)
    (u : ZMod N) (hu : IsUnit u) (g : ℝ → ℂ) (left : ∀ x, x≤1 → g x=0) (right : ∀ x, 2≤x → g x=0) :
    criticalPrimeGrid Q ⌊2*W⌋₊ b W u g =
      testedCofactorSum ⌊2*W⌋₊ W {b} u g (outerTail Q ordinaryMark) := by
  rw [← middle_is_grid W wp qp bp u hu g left right]
  simp only [testedCofactorSum,sum_singleton]
  apply sum_congr rfl; intro k hk
  congr 2
  have kp := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hk).1).1
  have kb := ((mem_Ioc.mp (mem_filter.mp hk).1).2).trans (Nat.div_le_self ..)
  have eq : ((Ioc Q ⌊2*W⌋₊).filter Nat.Prime).filter (fun r => r∣k) =
      (k.divisors.filter (fun r => Q<r)).filter Nat.Prime := by
    ext r; simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨lower,_⟩,p⟩,dv⟩; exact ⟨⟨⟨dv,kp.ne'⟩,lower⟩,p⟩
    · rintro ⟨⟨⟨dv,_⟩,lower⟩,p⟩; exact ⟨⟨⟨lower,(Nat.le_of_dvd kp dv).trans kb⟩,p⟩,dv⟩
  simp only [middle,divisibilitySum,eq,outerTail,ordinaryMark,sum_filter]

/-- Each long ordinary-prime row cancels uniformly after prescribing any
cofactor divisor up to X^6, even on the portion beyond the inverse-prime range. -/
theorem critical_long_prime_grid :
    ∃ C : ℝ, 0<C ∧ ∀ (N b : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 0<b → (b:ℝ)≤X^6 →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖criticalPrimeGrid Q ⌊2*W⌋₊ b W u g-criticalPrimeGrid Q ⌊2*W⌋₊ b W v g‖/Real.sqrt W≤C*(X^995/Real.sqrt W) := by
  obtain ⟨G,gp,all⟩ := critical_long_divisible_mangoldt
  refine ⟨G+40000000,by linarith,?_⟩
  intro N b inst W X Q even x2 wl wh bp bx u v hu hv g h hh prim left right unit
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  have qp : 0<Q := Nat.le_floor (by push_cast; linarith only [one_le_pow₀ x1 (n:=1002)])
  let A (z : ZMod N) := testedCofactorSum ⌊2*W⌋₊ W {b} z g (outerTail Q vonMangoldt)
  let P (z : ZMod N) := testedCofactorSum ⌊2*W⌋₊ W {b} z g (outerTail Q ordinaryMark)
  have big := all N b W even x2 wl wh bp bx u v hu hv g h hh prim left right unit
  have e (z : ZMod N) (hz : IsUnit z) := prime_loss_in_grid W bp z hz g h hh prim right unit x2 wl wh
  have height : Real.sqrt W≤X^1001 := (Real.sqrt_le_iff.mpr ⟨by positivity,
    wh.trans ((pow_le_pow_right₀ x1 (by decide : 2001≤2002)).trans_eq (by ring))⟩)
  have ec (z : ZMod N) (hz : IsUnit z) : ‖A z-P z‖/Real.sqrt W≤20000000*(X^995/Real.sqrt W) := by
    refine (e z hz).trans ?_
    rw [←mul_div_assoc,←mul_div_assoc]
    apply (div_le_div_iff₀ (pow_pos xp _) (Real.sqrt_pos.mpr wp)).mpr
    have room : Real.sqrt W≤X^995*X^107 := height.trans
      ((pow_le_pow_right₀ x1 (by decide : 1001≤1102)).trans_eq (by ring))
    nlinarith only [room]
  rw [long_prime_grid W wp qp bp u hu g left right,long_prime_grid W wp qp bp v hv g left right]
  change ‖P u-P v‖/_≤_
  have tri : ‖P u-P v‖≤‖A u-P u‖+‖A u-A v‖+‖A v-P v‖ := by
    calc
      _ = ‖((P u-A u)+(A u-A v))+(A v-P v)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le ..).trans (by rw [norm_sub_rev (A u) (P u)]; linarith only [norm_add_le (P u-A u) (A u-A v)])
  refine (div_le_div_of_nonneg_right tri (Real.sqrt_nonneg _)).trans ?_
  rw [add_div,add_div]
  change ‖A u-P u‖/_+‖A u-A v‖/_+‖A v-P v‖/_≤_
  change ‖A u-A v‖≤G*X^995 at big
  have scaled := div_le_div_of_nonneg_right big (Real.sqrt_nonneg W)
  rw [mul_div_assoc] at scaled
  linarith only [scaled,ec u hu,ec v hv]

#print axioms critical_long_prime_grid

private lemma shifted_long_grid :
    ∃ C : ℝ, 0<C ∧ ∀ (N H b : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → Q≤H → (H:ℝ)≤2*X^1046 → (H=Q ∨ 8≤X) →
    0<b → (b:ℝ)≤X^6 →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖criticalPrimeGrid H ⌊2*W⌋₊ b W u g-criticalPrimeGrid H ⌊2*W⌋₊ b W v g‖/Real.sqrt W≤C/(X^4*Real.sqrt X) := by
  obtain ⟨C,cp,tail⟩ := critical_long_prime_grid
  obtain ⟨M,mp,mid⟩ := middle_energy_prime_grid
  refine ⟨C+M,by positivity,?_⟩
  intro N H b inst W X Q even x2 wl wh qh cap alt bp bx u v hu hv g h hh prim left right unit
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have wp := (pow_pos xp _).trans_le wl
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have nn : X^1000=(N:ℝ) := by dsimp [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have ql : X^1002≤(Q:ℝ) := by
    have up : 2*X^1002<(Q:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [up,one_le_pow₀ x1 (n:=1002)]
  have room : X^995*(X^4*Real.sqrt X)≤Real.sqrt W := by
    rw [←mul_assoc,←pow_add]
    exact (critical_low_constants X W x2 wl wh).2.2.2.2.2
  have base := tail N b W even x2 wl wh bp bx u v hu hv g h hh prim left right unit
  have sz := base.trans (show C*(X^995/Real.sqrt W)≤C/(X^4*Real.sqrt X) by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left room cp.le)
  rcases alt with eq|x8
  · rw [eq]; exact sz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  by_cases bc : b.Coprime N
  · have e := mid N Q H b W even x8 wl wh ql qh cap bp bx bc u v hu hv g h hh prim left right unit
    have period (R : ℕ) (qr : Q≤R) : criticalGridEnd N R b W=N := by
      have rl := ql.trans (show (Q:ℝ)≤R by exact_mod_cast qr)
      have bound : 2*W≤(R:ℝ)*b*N := calc
        _ ≤ X*X^2001 := mul_le_mul x2 wh wp.le xp.le
        _ = X^1002*N := by rw [←nn]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (rl.trans (le_mul_of_one_le_right (by positivity)
          (by exact_mod_cast bp))) np.le
      have pos := (show 0<2*W by positivity).trans_le bound
      have ce : ⌈2*W/((R:ℝ)*b*N)⌉₊=1 :=
        le_antisymm (Nat.ceil_le.mpr (by simpa using (div_le_one pos).mpr bound)) (Nat.ceil_pos.mpr (by positivity))
      simp only [criticalGridEnd,ce,one_mul]
    have hb : H≤⌊2*W⌋₊ := Nat.le_floor (cap.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ x1 (by decide : 1046≤1999)).trans wl) (by norm_num)))
    have split (z : ZMod N) : criticalPrimeGrid Q ⌊2*W⌋₊ b W z g =
        criticalPrimeGrid Q H b W z g+criticalPrimeGrid H ⌊2*W⌋₊ b W z g := by
      simp only [criticalPrimeGrid,period Q le_rfl,period H qh,sum_filter]
      exact (sum_Ioc_consecutive _ qh hb).symm
    rw [split u,split v,add_sub_add_comm] at sz
    rw [add_div]
    apply le_trans _ (add_le_add sz e)
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have tri (a b : ℂ) : ‖b‖≤‖a+b‖+‖a‖ := by
      simpa using norm_sub_le (a+b) a
    exact tri _ _
  · rw [nonunit_grid H _ b W u g hu bc,nonunit_grid H _ b W v g hv bc,sub_self,norm_zero,zero_div]
    positivity

private lemma long_rough_rows :
    ∃ C : ℝ, 0<C ∧ ∀ (N H F n : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → Q≤H → (H:ℝ)≤2*X^1046 → (H=Q ∨ 8≤X) →
    0<F → 1<n → (n:ℝ)*F≤X^6 →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖roughDivisorGrid H ⌊2*W⌋₊ F n W u g-roughDivisorGrid H ⌊2*W⌋₊ F n W v g‖/Real.sqrt W≤F*(C/(X^4*Real.sqrt X)) := by
  obtain ⟨C,cp,grid⟩ := shifted_long_grid
  refine ⟨C,cp,?_⟩
  intro N H F n inst W X Q even x2 wl wh qh cap alt fp np nx u v hu hv g h hh prim left right unit
  have xp : 0<X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  have qp : 0<Q := Nat.le_floor (by push_cast; linarith only [one_le_pow₀ (show 1≤X by linarith) (n:=1002)])
  let A (d : ℕ) := criticalPrimeGrid H ⌊2*W⌋₊ (n.lcm d) W u g-criticalPrimeGrid H ⌊2*W⌋₊ (n.lcm d) W v g
  have each (d) (hd : d∈F.divisors) : ‖(μ d:ℂ)*A d‖/Real.sqrt W≤C/(X^4*Real.sqrt X) := by
    have dp := Nat.pos_of_mem_divisors hd
    have bnd := (Nat.le_of_dvd (Nat.mul_pos (by omega : 0<n) dp)
      (Nat.lcm_dvd (dvd_mul_right n d) (dvd_mul_left d n))).trans
      (Nat.mul_le_mul_left n (Nat.le_of_dvd fp (Nat.dvd_of_mem_divisors hd)))
    have row := grid N H (n.lcm d) W even x2 wl wh qh cap alt (Nat.lcm_pos (by omega) dp)
      ((by exact_mod_cast bnd : (n.lcm d:ℝ)≤(n:ℝ)*F).trans nx) u v hu hv g h hh prim left right unit
    have mu : ‖(μ d:ℂ)‖≤1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d)
    rw [norm_mul]
    exact (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right mu (norm_nonneg (A d))).trans_eq (one_mul _))
      (Real.sqrt_nonneg W)).trans row
  rw [rough_divisor_expand n (by omega) u g fp (qp.trans_le qh) wp (.inr np) left right,
    rough_divisor_expand n (by omega) v g fp (qp.trans_le qh) wp (.inr np) left right,← sum_sub_distrib]
  simp_rw [← mul_sub]
  have num : F.divisors.card≤F := by
    have sub : F.divisors⊆Icc 1 F := fun d hd => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd fp (Nat.dvd_of_mem_divisors hd)⟩
    simpa using card_le_card sub
  calc
    _ ≤ (∑ d ∈ F.divisors,‖(μ d:ℂ)*A d‖)/Real.sqrt W := div_le_div_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ ≤ ∑ _d ∈ F.divisors,C/(X^4*Real.sqrt X) := by rw [sum_div]; exact sum_le_sum each
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; gcongr

/-- The part of the original signed cofactor row where the input divides the
cofactor. The prime and cofactor bounds contain every nonzero test sample. -/
@[expose] noncomputable def sharedPrimeTail {N : ℕ} (Q Z n : ℕ) (D W : ℝ)
    (u : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ p ∈ (Ioc Q ⌊2*W⌋₊).filter (fun p => p.Prime ∧ p.Coprime N),(Real.log p:ℂ)*
    ∑ t ∈ (range (criticalGridEnd N Q 1 W)).filter (fun t : ℕ =>
      D<(t:ℝ) ∧ n∣t ∧ Z<(p*t).minFac ∧ (p:ZMod N)*t=u),
      (∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d => d∣t),(μ d:ℂ))*g ((p:ℝ)*t/W)

private lemma shared_expansion {N Q Z n : ℕ} {D W : ℝ} (u : ZMod N) (g : ℝ → ℂ)
    (zq : Z≤Q) (d1 : 1≤D) :
    sharedPrimeTail Q Z n D W u g=∑ d ∈ Icc 1 ⌊D⌋₊,(μ d:ℂ)*roughDivisorGrid Q ⌊2*W⌋₊ (primorial Z) (n.lcm d) W u g := by
  classical
  unfold sharedPrimeTail roughDivisorGrid
  conv_rhs => enter [2,d]; rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro p hp
  conv_rhs => enter [2,d]; rw [mul_left_comm]
  rw [← mul_sum]; congr 1
  conv_lhs => rw [sum_filter]
  conv_rhs => enter [2,d]; rw [sum_filter,mul_sum]
  rw [sum_comm (s:=Icc 1 ⌊D⌋₊)]
  apply sum_congr rfl; intro t _
  have prime := (mem_filter.mp hp).2.1
  have zp := zq.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
  have pc := prime.coprime_iff_not_dvd.mpr (fun dv => zp.not_ge (prime.dvd_primorial_iff.mp dv))
  by_cases good : 1<t ∧ n∣t ∧ t.Coprime (primorial Z) ∧ (p:ZMod N)*t=u
  · obtain ⟨ht,nt,tc,row⟩ := good
    have pt := ht.trans_le (Nat.le_mul_of_pos_left t prime.pos)
    have rough := (rough_primorial_iff _ _ pt).mp (pc.mul_left tc)
    simp only [ht,nt,rough,row,Nat.lcm_dvd_iff,true_and,and_true]
    have pass (d : ℕ) : (d∣t ∧ t.Coprime (primorial Z)) ↔ d∣t := and_iff_left tc
    simp_rw [pass]
    have rhs : (∑ d ∈ Icc 1 ⌊D⌋₊,(μ d:ℂ)*(if d∣t then g ((p:ℝ)*t/W) else 0))=
        (∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d => d∣t),(μ d:ℂ))*g ((p:ℝ)*t/W) := by
      rw [sum_mul,sum_filter]; apply sum_congr rfl; intro d _
      by_cases dv : d∣t <;> simp [dv]
    rw [rhs]
    by_cases dt : D<(t:ℝ)
    · simp [dt]
    · have z := full_short_mu ht (Nat.le_floor (le_of_not_gt dt))
      have cz : (∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d => d∣t),(μ d:ℂ))=0 := by exact_mod_cast z
      simp [dt,cz]
  · have fail (d : ℕ) : ¬(1<t ∧ n.lcm d∣t ∧ t.Coprime (primorial Z) ∧ (p:ZMod N)*t=u) :=
      fun hit => good ⟨hit.1,((Nat.lcm_dvd_iff.mp hit.2.1).1),hit.2.2⟩
    have fail' : ¬(D<(t:ℝ) ∧ n∣t ∧ Z<(p*t).minFac ∧ (p:ZMod N)*t=u) := by
      rintro ⟨dt,nt,rough,row⟩
      have ht : 1<t := by exact_mod_cast d1.trans_lt dt
      have pt := ht.trans_le (Nat.le_mul_of_pos_left t prime.pos)
      exact good ⟨ht,nt,((rough_primorial_iff _ _ pt).mpr rough).of_dvd_left (dvd_mul_left t p),row⟩
    simp [fail,fail']

/-- The prescribed-divisor discrepancy above a moving prime threshold.
The divisor range can pay for an entire Möbius sum of length X^4. -/
theorem shifted_divisor_tail :
    ∃ C : ℝ, 0<C ∧ ∀ (N H n : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    Even N → 8≤X → X^1999≤W → W≤X^2001 → Q≤H → (H:ℝ)≤2*X^1046 →
    1<n → (n:ℝ)≤X^4 →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖sharedPrimeTail H Z n 1 W u g-sharedPrimeTail H Z n 1 W v g‖/Real.sqrt W≤
      X^((1:ℝ)/100)*(C/(X^4*Real.sqrt X)) := by
  obtain ⟨C,cp,rows⟩ := long_rough_rows
  refine ⟨C,cp,?_⟩
  intro N H n inst W X Q Z even x8 wl wh qh cap np nx u v hu hv g h hh prim left right unit
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have x2 : 2≤X := by linarith
  let F := primorial Z
  have fm := (mark_sieve_parameters N W x2 wl).1
  change (F:ℝ)≤X^((1:ℝ)/100) at fm
  have fb : (F:ℝ)≤X := fm.trans (by simpa using Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (1:ℝ)/100≤1))
  have bound := (mul_le_mul nx fb (Nat.cast_nonneg _) (by positivity)).trans
    ((show X^4*X=X^5 by ring).le.trans (pow_le_pow_right₀ x1 (by decide : 5≤6)))
  have zq : Z≤H := by
    apply le_trans _ qh
    apply Nat.floor_mono
    have pos : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast pos.le]; norm_num
    exact (show Real.log N/400000≤(N:ℝ) by linarith [Real.log_le_sub_one_of_pos pos]).trans
      (scale.ge.trans (by linarith only [pow_le_pow_right₀ x1 (by decide : 1000≤1002),pow_nonneg xp.le 1002]))
  have one (z : ZMod N) : sharedPrimeTail H Z n 1 W z g =
      roughDivisorGrid H ⌊2*W⌋₊ F n W z g := by
    rw [shared_expansion z g zq le_rfl]
    simp [F]
  rw [one,one]
  exact (rows N H F n W even x2 wl wh qh cap (.inr x8) (primorial_pos _) np bound u v hu hv g h hh prim left right unit).trans
    (mul_le_mul_of_nonneg_right fm (by positivity))

#print axioms shifted_divisor_tail

/-- The real cutoff expansion with a prescribed cofactor divisor. -/
theorem shared_cutoff_divisors {N : ℕ} {Q Z a : ℕ} {D W : ℝ} (u : ZMod N) (g : ℝ → ℂ)
    (zq : Z≤Q) (d1 : 1≤D) :
    sharedPrimeTail Q Z a D W u g =
      ∑ d∈Icc 1 ⌊D⌋₊,(μ d:ℂ)*sharedPrimeTail Q Z (a.lcm d) 1 W u g := by
  have one (d : ℕ) : sharedPrimeTail Q Z d 1 W u g =
      roughDivisorGrid Q ⌊2*W⌋₊ (primorial Z) d W u g := by
    rw [shared_expansion u g zq (le_refl 1)]
    simp
  simp_rw [one]
  exact shared_expansion u g zq d1

#print axioms shared_cutoff_divisors

/-- Exact dependence on the real Möbius cutoff. Each term on the right
uses the cutoff one, so its cofactor weight is identically one. -/
theorem signed_band_divisor_expansion {N : ℕ} {Q Z : ℕ} {D W : ℝ} (u : ZMod N) (g : ℝ → ℂ)
    (zq : Z≤Q) (d1 : 1≤D) :
    signedMarkedBand Q ⌊2*W⌋₊ Z D W u g =
      ∑ d ∈ Icc 1 ⌊D⌋₊,(μ d:ℂ)*sharedPrimeTail Q Z d 1 W u g := by
  simpa [sharedPrimeTail,signedMarkedBand] using shared_cutoff_divisors (a:=1) u g zq d1

#print axioms signed_band_divisor_expansion

/-- In the original signed tail the entire part n ∣ t has a power-saving
two-class discrepancy for each small input and every real cutoff D. -/
theorem critical_shared_prime_at_height :
    ∃ C : ℝ, 0<C ∧ ∀ (N n : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    1<n → (n:ℝ)≤X^((198:ℝ)/100) →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖sharedPrimeTail Q Z n D W u g-sharedPrimeTail Q Z n D W v g‖/Real.sqrt W≤C*(X^((2:ℝ)/100)*(X^999/Real.sqrt W)) := by
  obtain ⟨C,cp,rows⟩ := long_rough_rows
  refine ⟨C,cp,?_⟩
  intro N n inst W D X Q Z even x2 wl wh d1 dx np nx u v hu hv g h hh prim left right unit
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have dp : 0≤D := by linarith
  let F := primorial Z
  have fm := (mark_sieve_parameters N W x2 wl).1
  change (F:ℝ)≤X^((1:ℝ)/100) at fm
  have npos : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [← Real.rpow_mul_natCast npos.le]; norm_num
  have zq : Z≤Q := by
    apply Nat.floor_mono
    calc
      Real.log N/400000 ≤ (N:ℝ) := by linarith [Real.log_le_sub_one_of_pos npos]
      _ = X^1000 := scale.symm
      _ ≤ 2*X^1002 := by linarith only [pow_le_pow_right₀ x1 (by decide : 1000≤1002),pow_nonneg xp.le 1002]
  have df : D*F≤X^((2:ℝ)/100) := (mul_le_mul dx fm (Nat.cast_nonneg _) (by positivity)).trans_eq
    (by rw [← Real.rpow_add xp]; norm_num)
  have len : (n:ℝ)*(D*F)≤X^2 := (mul_le_mul nx df (by positivity) (by positivity)).trans_eq
    (by rw [← Real.rpow_add xp]; norm_num)
  let H (d : ℕ) (z : ZMod N) := roughDivisorGrid Q ⌊2*W⌋₊ F (n.lcm d) W z g
  have each (d) (hd : d∈Icc 1 ⌊D⌋₊) : ‖(μ d:ℂ)*(H d u-H d v)‖/Real.sqrt W≤F*(C*(X^999/Real.sqrt W)) := by
    obtain ⟨positive,upper⟩ := mem_Icc.mp hd
    have maxb := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<n) positive)
      (Nat.lcm_dvd (dvd_mul_right n d) (dvd_mul_left d n))
    have minb := Nat.le_of_dvd (Nat.lcm_pos (by omega : 0<n) positive) (Nat.dvd_lcm_left n d)
    have db := (show (d:ℝ)≤⌊D⌋₊ by exact_mod_cast upper).trans (Nat.floor_le dp)
    have bound : (n.lcm d:ℝ)*F≤X^2 := calc
      _ ≤ ((n:ℝ)*d)*F := mul_le_mul_of_nonneg_right (by exact_mod_cast maxb) (Nat.cast_nonneg _)
      _ ≤ ((n:ℝ)*D)*F := by gcongr
      _ ≤ _ := by rwa [mul_assoc]
    have x1 : 1≤X := by linarith
    have qc := (Nat.floor_le (show 0≤2*X^1002 by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (by decide : 1002≤1046)) (by norm_num))
    have e := rows N Q F (n.lcm d) W even x2 wl wh le_rfl qc (.inl rfl) (primorial_pos _)
      (by omega) (bound.trans (pow_le_pow_right₀ x1 (by decide : 2≤6))) u v hu hv g h hh prim left right unit
    have wp := (pow_pos xp 1999).trans_le wl
    have gain : C/(X^4*Real.sqrt X)≤C*(X^999/Real.sqrt W) := by
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ cp.le
      have root : Real.sqrt W≤X^1001 := Real.sqrt_le_iff.mpr ⟨by positivity,
        wh.trans ((pow_le_pow_right₀ x1 (by decide : 2001≤2002)).trans_eq (by ring))⟩
      rw [←mul_assoc,←pow_add]
      exact root.trans ((pow_le_pow_right₀ x1 (by decide : 1001≤1003)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr x1)))
    have e' := e.trans (mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg F))
    have mu : ‖(μ d:ℂ)‖≤1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d)
    rw [norm_mul]
    exact (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right mu (norm_nonneg _)).trans_eq (one_mul _))
      (Real.sqrt_nonneg _)).trans e'
  rw [shared_expansion u g zq d1,shared_expansion v g zq d1,← sum_sub_distrib]; simp_rw [← mul_sub]
  calc
    _ ≤ (∑ d ∈ Icc 1 ⌊D⌋₊,‖(μ d:ℂ)*(H d u-H d v)‖)/Real.sqrt W := div_le_div_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ ≤ ∑ _d ∈ Icc 1 ⌊D⌋₊,F*(C*(X^999/Real.sqrt W)) := by rw [sum_div]; exact sum_le_sum each
    _ = ((⌊D⌋₊:ℝ)*F)*(C*(X^999/Real.sqrt W)) := by simp [nsmul_eq_mul,mul_assoc]
    _ ≤ X^((2:ℝ)/100)*(C*(X^999/Real.sqrt W)) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (Nat.floor_le dp) (Nat.cast_nonneg F)).trans df) (by positivity)
    _ = _ := by ring

#print axioms critical_shared_prime_at_height

/-- Uniform normalized consequence for all prescribed divisors up to the expanded cutoff. -/
theorem critical_shared_prime_cancellation :
    ∃ C : ℝ, 0<C ∧ ∀ (N n : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    1<n → (n:ℝ)≤X^((198:ℝ)/100) →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖sharedPrimeTail Q Z n D W u g-sharedPrimeTail Q Z n D W v g‖/Real.sqrt W≤C*X^((-48:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := critical_shared_prime_at_height
  refine ⟨C,cp,?_⟩
  intro N n inst W D X Q Z even x2 wl wh d1 dx hd small u v hu hv g h hh prim left right unit
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  have long := row N n W D even x2 wl wh d1 dx hd small u v hu hv g h hh prim left right unit
  have root := (critical_low_constants X W x2 wl wh).2.2.2.2.2
  have gain : X^999/Real.sqrt W≤1/Real.sqrt X := (div_le_div_iff₀ (Real.sqrt_pos.mpr wp) (Real.sqrt_pos.mpr xp)).mpr (by simpa using root)
  refine long.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left gain (Real.rpow_nonneg xp.le _)).trans_eq ?_) cp.le)
  rw [Real.sqrt_eq_rpow,mul_one_div,←Real.rpow_sub xp]; norm_num

#print axioms critical_shared_prime_cancellation

open Filter

/-- Sum a uniform critical error over the small-input window. -/
theorem sum_mixed_input_errors {C : ℝ} (cp : 0≤C) :
    ∀ᶠ N : ℕ in atTop,
    let X := (N:ℝ)^((1:ℝ)/1000)
    let A := (Real.log N)^2*(Real.log (Real.log N))^4
    ∀ E : ℕ → ℝ, (∀ n ∈ Icc 2 ⌊2*A⌋₊, 2≤X → (n:ℝ)≤X^((98:ℝ)/100) → E n≤C*X^((-48:ℝ)/100)) →
    ∑ n ∈ Icc 2 ⌊2*A⌋₊, E n≤C*X^((-47:ℝ)/100) := by
  have cut := mixed_labels_fit_power ((1:ℝ)/100000) (by norm_num)
  have grows := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [cut,grows.eventually_ge_atTop 2] with N window big
  intro X A E rows
  change 2≤X at big
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have eq : X^((1:ℝ)/100)=(N:ℝ)^((1:ℝ)/100000) := by
    dsimp only [X]; rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have ar : 2*A≤X^((1:ℝ)/100) := by
    rw [eq]; dsimp only [A]; nlinarith only [window,mul_nonneg (sq_nonneg (Real.log N)) (pow_nonneg (sq_nonneg (Real.log (Real.log N))) 2)]
  let I := Icc 2 ⌊2*A⌋₊
  have cap := Nat.floor_le (show 0≤2*A by dsimp [A]; positivity)
  have num : (I.card:ℝ)≤X^((1:ℝ)/100) := by
    have raw : I.card≤⌊2*A⌋₊ := by dsimp [I]; rw [Nat.card_Icc]; omega
    exact ((by exact_mod_cast raw : (I.card:ℝ)≤⌊2*A⌋₊).trans cap).trans ar
  calc
    _ ≤ ∑ _n ∈ I,C*X^((-48:ℝ)/100) := by
      apply sum_le_sum; intro n hn
      obtain ⟨np,nb⟩ := mem_Icc.mp hn
      have nx := (((by exact_mod_cast nb : (n:ℝ)≤⌊2*A⌋₊).trans cap).trans ar).trans
        (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (1:ℝ)/100≤98/100))
      exact rows n hn big nx
    _ = (I.card:ℝ)*(C*X^((-48:ℝ)/100)) := by simp [nsmul_eq_mul]
    _ ≤ X^((1:ℝ)/100)*(C*X^((-48:ℝ)/100)) := mul_le_mul_of_nonneg_right num (by positivity)
    _ = _ := by rw [mul_left_comm,← Real.rpow_add xp]; norm_num

#print axioms sum_mixed_input_errors

/-- Absolute sum across all labels in the actual mixed small-input window.
The two unit classes and energy test may be selected independently in each row. -/
theorem mixed_shared_rows_vanish :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let A := (Real.log N)^2*(Real.log (Real.log N))^4
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    Even N → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    ∀ (s : ℕ → ℕ) (u v : ℕ → ZMod N) (g h : ℕ → ℝ → ℂ),
    (∀ n ∈ Icc 2 ⌊2*A⌋₊, 2≤s n ∧ s n≤n ∧ IsUnit (u n) ∧ IsUnit (v n) ∧ MemLp (h n) 2 volume ∧
      (∀ l r, l≤r → g n r-g n l=∫ x in l..r,h n x) ∧
      (∀ x, x≤1 → g n x=0) ∧ (∀ x, 2≤x → g n x=0) ∧ (∫ x, ‖h n x‖^2)≤1) →
    ∑ n ∈ Icc 2 ⌊2*A⌋₊,
      ‖sharedPrimeTail Q Z (s n) D W (u n) (g n)-sharedPrimeTail Q Z (s n) D W (v n) (g n)‖/Real.sqrt W
      ≤ C*X^((-47:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := critical_shared_prime_cancellation
  refine ⟨C,cp,?_⟩
  filter_upwards [sum_mixed_input_errors cp.le] with N lift
  intro inst W D X A Q Z even wl wh d1 dx s u v g h data
  apply lift
  intro n hn big nx
  obtain ⟨sp,sn,hu,hv,hh,prim,left,right,unit⟩ := data n hn
  exact row N (s n) W D even big wl wh d1 dx sp (((by exact_mod_cast sn : (s n:ℝ)≤n).trans nx).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤X) (by norm_num : (98:ℝ)/100≤198/100)))
    (u n) (v n) hu hv (g n) (h n) hh prim left right unit

#print axioms mixed_shared_rows_vanish

/-- On a prime-power input the deleted divisor may be its prime base,
so the surviving cofactor is coprime to the entire input. -/
theorem mixed_prime_base_filter {n t : ℕ} (hn : IsPrimePow n) :
    2≤n.minFac ∧ n.minFac≤n ∧ (n.Coprime t ↔ ¬n.minFac∣t) ∧ (n.Coprime t → ¬n∣t) := by
  obtain ⟨p,i,pr,ip,rfl⟩ := (isPrimePow_nat_iff _).mp hn
  rw [pr.pow_minFac ip.ne',Nat.coprime_pow_left_iff ip]
  exact ⟨pr.two_le,Nat.le_self_pow ip.ne' p,pr.coprime_iff_not_dvd,fun ht dv =>
    (pr.coprime_iff_not_dvd.mp ht) ((dvd_pow_self p ip.ne').trans dv)⟩

#print axioms mixed_prime_base_filter

/-- Number of half-dyadic heights under the upper critical cutoff. -/
lemma critical_height_count (N : ℕ) (logpos : 1≤Real.log N) (J : Finset ℕ)
    (heights : ∀ j∈J,(2:ℝ)^((j:ℝ)/2)≤((N:ℝ)^((1:ℝ)/1000))^2001) :
    (J.card:ℝ)≤10*Real.log N+1 := by
  let X := (N:ℝ)^((1:ℝ)/1000)
  have np : 0<(N:ℝ) := by
    by_contra! hz; have eq := le_antisymm hz (Nat.cast_nonneg N); rw [eq] at logpos; norm_num at logpos
  have logX : Real.log X=Real.log N/1000 := by dsimp only [X]; rw [Real.log_rpow np]; ring
  have half : (1:ℝ)/2≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h; linarith
  have sub : J⊆range (⌊10*Real.log N⌋₊+1) := by
    intro j hj
    have log := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) (heights j hj)
    change Real.log ((2:ℝ)^((j:ℝ)/2))≤Real.log (X^2001) at log
    rw [Real.log_rpow (by norm_num),Real.log_pow,logX] at log
    have mul := mul_le_mul_of_nonneg_left half (div_nonneg (Nat.cast_nonneg j) (by norm_num : (0:ℝ)≤2))
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by push_cast at log; linarith only [log,mul,logpos])))
  have c : J.card≤⌊10*Real.log N⌋₊+1 := by simpa using card_le_card sub
  have r : (J.card:ℝ)≤(⌊10*Real.log N⌋₊:ℝ)+1 := by exact_mod_cast c
  linarith only [r,Nat.floor_le (by linarith : 0≤10*Real.log N)]

#print axioms critical_height_count

/-- Sum a uniform small-input error over the half-dyadic critical heights. -/
theorem sum_mixed_packet_errors {C : ℝ} (cp : 0≤C) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    ∀ (J : Finset ℕ) (E : ℕ → ℝ), (∀ j ∈ J, W j≤X^2001) →
    (∀ j ∈ J, E j≤C*X^((-47:ℝ)/100)) →
    ∑ j ∈ J,E j≤C*X^((-46:ℝ)/100) := by
  have pow := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : 0<(1:ℝ)/100000)).bound
    (by norm_num : 0<(1:ℝ)/20)
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [cast.eventually pow,cast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)]
    with N small logpos
  intro inst X W J E heights rows
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have xp : 0<X := Real.rpow_pos_of_pos np _
  have lc : Real.log N≤(1/20)*X^((1:ℝ)/100) := by
    change ‖Real.log N ^ (1:ℝ)‖≤1/20*‖(N:ℝ)^((1:ℝ)/100000)‖ at small
    rw [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (by linarith),Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg np.le _)] at small
    dsimp only [X]; rw [← Real.rpow_mul np.le]; norm_num at small ⊢; exact small
  have card : (J.card:ℝ)≤X^((1:ℝ)/100) := by
    linarith only [critical_height_count N logpos J heights,lc,logpos]
  calc
    _ ≤ ∑ _j ∈ J,C*X^((-47:ℝ)/100) := sum_le_sum rows
    _ = (J.card:ℝ)*(C*X^((-47:ℝ)/100)) := by simp [nsmul_eq_mul]
    _ ≤ X^((1:ℝ)/100)*(C*X^((-47:ℝ)/100)) := mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by rw [mul_left_comm,← Real.rpow_add xp]; norm_num

#print axioms sum_mixed_packet_errors

/-- Absolute errors summed across the half-dyadic critical packets in the
mixed test, with independent tests and divisor choices in every row. -/
theorem mixed_shared_critical_packets :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let A := (Real.log N)^2*(Real.log (Real.log N))^4
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (s : ℕ → ℕ → ℕ)
      (u v : ℕ → ℕ → ZMod N) (g h : ℕ → ℕ → ℝ → ℂ),
    (∀ j ∈ J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^((1:ℝ)/100)) →
    (∀ j ∈ J, ∀ n ∈ Icc 2 ⌊2*A⌋₊, 2≤s j n ∧ s j n≤n ∧ IsUnit (u j n) ∧ IsUnit (v j n) ∧
      MemLp (h j n) 2 volume ∧ (∀ l r, l≤r → g j n r-g j n l=∫ x in l..r,h j n x) ∧
      (∀ x, x≤1 → g j n x=0) ∧ (∀ x, 2≤x → g j n x=0) ∧ (∫ x, ‖h j n x‖^2)≤1) →
    (∑ j ∈ J, ∑ n ∈ Icc 2 ⌊2*A⌋₊,
      ‖sharedPrimeTail Q Z (s j n) (D j) (W j) (u j n) (g j n)-
       sharedPrimeTail Q Z (s j n) (D j) (W j) (v j n) (g j n)‖/Real.sqrt (W j))
      ≤ C*X^((-46:ℝ)/100) := by
  obtain ⟨C,cp,rows⟩ := mixed_shared_rows_vanish
  refine ⟨C,cp,?_⟩
  filter_upwards [rows,sum_mixed_packet_errors cp.le] with N main lift
  intro inst X A Q Z W even J D s u v g h packets tests
  apply lift J _ (fun j hj => (packets j hj).2.1)
  intro j hj
  obtain ⟨wl,wh,d1,dx⟩ := packets j hj
  exact main (W j) (D j) even wl wh d1 dx (s j) (u j) (v j) (g j) (h j) (tests j hj)

#print axioms mixed_shared_critical_packets

end HypothesisS
