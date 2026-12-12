module
public import WidePrimeBand
public import SparseCofactorPairs

/-! Removing ordered cofactor pairs at zero twist, including congruences
between dilated frequencies with a prescribed offset. -/
public section
open Finset Filter
open scoped ComplexConjugate Classical
namespace HypothesisS

private lemma records_mono {N Q H : ℕ} [NeZero N] (qh : Q≤H) (qp : 0<Q)
    (Z : ℕ) (D W : ℝ) (wp : 0<W) (u : ZMod N) :
    markedTailPairs H Z D W u ⊆ markedTailPairs Q Z D W u := by
  have np := Nat.pos_of_ne_zero (NeZero.ne N)
  have grid : criticalGridEnd N H 1 W≤criticalGridEnd N Q 1 W := by
    unfold criticalGridEnd
    apply Nat.mul_le_mul_right
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  intro x hx
  obtain ⟨pairs,conds⟩ := mem_filter.mp hx
  obtain ⟨pr,t⟩ := mem_product.mp pairs
  obtain ⟨bounds,p⟩ := mem_filter.mp pr
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨qh.trans_lt (mem_Ioc.mp bounds).1,(mem_Ioc.mp bounds).2⟩,p⟩,
    mem_range.mpr ((mem_range.mp t).trans_le grid)⟩,conds⟩

private lemma slice_mass {N Q H : ℕ} [NeZero N] (qh : Q≤H) (qp : 0<Q)
    (Z : ℕ) (D W : ℝ) (wp : 0<W) (I : Finset ℕ) (c : ℕ → ℂ)
    (u v : ℕ → ZMod N) (g : ℝ → ℂ) (t : ℕ) :
    ‖testedCofactor H Z D W I c u v g t‖≤cofactorRecordMass Q Z D W I c u v g t := by
  have one (z : ZMod N) :
      ‖∑ x∈(markedTailPairs H Z D W z).filter (fun x => x.2=t),markedPairWeight D W g x‖≤
        ∑ x∈(markedTailPairs Q Z D W z).filter (fun x => x.2=t),‖markedPairWeight D W g x‖ := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨records_mono qh qp Z D W wp z mem,eq⟩
  apply (norm_sum_le ..).trans; apply sum_le_sum; intro n _
  rw [norm_mul]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le ..).trans (add_le_add (one _) (one _))

/-- The bound counts absolute weights before cancellation within a cofactor.
Using the lower cutoff Q here also dominates all later prime cutoffs. -/
theorem joint_sparse_mass :
    ∃ K : ℝ, 0<K ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    2≤X → X^1999≤W → W≤X^2001 →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (E : ℕ → Finset ℕ),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n)) →
    (∀ t∈Icc 1 B, ((E t).card:ℝ)≤4*r^2*X^2) → ∀ g, packetEnergyTest g →
    let A := cofactorRecordMass Q Z (X^4) W I c u v g
    (∑ t∈Icc 1 B, A t * ∑ s∈E t,A s)/W≤K/r^92 := by
  obtain ⟨K,kp,est⟩ := bounded_cofactor_mass
  refine ⟨4*K^2,by positivity,?_⟩
  intro N inst W X r Q Z B x2 wl wh I c u v E coeff units count g test A
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have xp : 0<X := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have wp := (pow_pos xp _).trans_le wl
  have nx : X^1000=(N:ℝ) := by dsimp [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have rx : r^100=X := by dsimp [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
  have cap : W≤(N:ℝ)^2*X := wh.trans_eq (by rw [←nx]; ring)
  obtain ⟨h,hh,prim,_,right,energy⟩ := test
  obtain ⟨total,each⟩ := est N (X^4) W x2 wl wh (one_le_pow₀ (by linarith : 1≤X))
    I c u v coeff units g (energy_test_bound g h hh prim right energy)
  let M := K*r^3*W/(N*X^4)
  have mp : 0≤M := by dsimp only [M]; positivity
  have pos (t) : 0≤A t := by dsimp only [A,cofactorRecordMass]; positivity
  have per (t) (ht : t∈Icc 1 B) : (∑ s∈E t,A s)≤4*r^2*X^2*M := calc
    _ ≤ ∑ _s∈E t,M := sum_le_sum (fun s _ => each s)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (count t ht) mp
  calc
    _ ≤ (∑ t∈Icc 1 B,A t*(4*r^2*X^2*M))/W := by
      apply div_le_div_of_nonneg_right _ wp.le
      exact sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (per t ht) (pos t))
    _ ≤ (K*r^3*W/N)*(4*r^2*X^2*M)/W := by rw [←sum_mul]; gcongr
    _ = 4*K^2*r^8*W/((N:ℝ)^2*X^2) := by dsimp only [M]; field_simp
    _ ≤ 4*K^2*r^8*((N:ℝ)^2*X)/((N:ℝ)^2*X^2) := by gcongr
    _ = _ := by field_simp; rw [←rx]

#print axioms joint_sparse_mass

/-- Keep exactly the ordered pairs outside the specified sets. -/
@[expose] noncomputable def remainingForm (B : ℕ) (E : ℕ → Finset ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ t∈Icc 1 B, ∑ s∈(Icc 1 B).filter (fun s => s∉E t), a t*conj (a s)

@[expose] noncomputable def remainingNorm {N : ℕ} (H Z : ℕ) (D W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (E : ℕ → Finset ℕ) : ℝ :=
  sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=Real.sqrt
    (‖remainingForm ⌊2*W⌋₊ E (testedCofactor H Z D W I c u v g)‖/W)}

private lemma pair_deletion (B : ℕ) (E : ℕ → Finset ℕ) (a : ℕ → ℂ) (A : ℕ → ℝ)
    (mass : ∀ t, ‖a t‖≤A t) :
    ‖(∑ t∈Icc 1 B,a t)*conj (∑ t∈Icc 1 B,a t)-remainingForm B E a‖ ≤
      ∑ t∈Icc 1 B,A t * ∑ s∈E t,A s := by
  have pos (t) := (norm_nonneg _).trans (mass t)
  unfold remainingForm
  rw [map_sum,sum_mul,←sum_sub_distrib]
  apply (norm_sum_le ..).trans; apply sum_le_sum; intro t _
  rw [mul_sum,←sum_filter_add_sum_filter_not (Icc 1 B) (fun s => s∈E t)
    (fun s => a t*conj (a s)),add_sub_cancel_right]
  apply (norm_sum_le ..).trans
  rw [mul_sum]
  refine le_trans (sum_le_sum (g:=fun s => A t*A s) ?_) ?_
  · intro s _
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (mass t) (mass s) (norm_nonneg _) (pos t)
  · exact sum_le_sum_of_subset_of_nonneg (fun _ hs => (mem_filter.mp hs).2)
      (fun s _ _ => mul_nonneg (pos t) (pos s))

private lemma remaining_at_height :
    ∃ K : ℝ, 0<K ∧ ∀ (N H : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    2≤X → X^1999≤W → W≤X^2001 → Q≤H →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (E : ℕ → Finset ℕ),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n)) →
    (∀ t∈Icc 1 B, ((E t).card:ℝ)≤4*r^2*X^2) →
    |signedPacketNorm H B Z (X^4) W I c u v-remainingNorm H Z (X^4) W I c u v E|≤K/r^46 := by
  obtain ⟨K,kp,est⟩ := joint_sparse_mass
  refine ⟨Real.sqrt K,Real.sqrt_pos.mpr kp,?_⟩
  intro N H inst W X r Q Z B x2 wl wh qh I c u v E coeff units count
  have xp : 0<X := by linarith
  have wp := (pow_pos xp _).trans_le wl
  have sp := Real.sqrt_pos.mpr wp
  have qp : 0<Q := Nat.le_floor (by push_cast; linarith only [one_le_pow₀ (by linarith : 1≤X) (n:=1002)])
  have large : B≤H^2 := (critical_tail_cutoff x2 wp wh).trans (Nat.pow_le_pow_left qh _)
  let F := rawPacket H Z (X^4) W I c u v
  let a := testedCofactor H Z (X^4) W I c u v
  let P g := remainingForm B E (a g)
  let M (z : ZMod N) := ((markedTailPairs H Z (X^4) W z).card:ℝ)*(2*X^4*Real.log B)
  apply test_sup_distance (fun g => ‖F g‖/Real.sqrt W) (fun g => Real.sqrt (‖P g‖/W))
    (M:=(∑ n∈I,‖c n‖*(M (u n)+M (v n)))/Real.sqrt W)
  · intro g hg
    have full : F g=∑ t∈Icc 1 B,a g t := by
      have eq := tested_divisor_as_slices (d:=1) (Z:=Z) (D:=X^4) (by positivity) wp
        large I c u v g hg.choose_spec.2.2.2.1
      simpa [testedDivisor,sharedPrimeTail,signedMarkedBand,rawPacket,F,B,a] using eq
    let A := cofactorRecordMass Q Z (X^4) W I c u v g
    have near : ‖F g*conj (F g)-P g‖/W≤K/r^92 := by
      rw [full]
      exact (div_le_div_of_nonneg_right (pair_deletion B E (a g) A
        (slice_mass qh qp Z (X^4) W wp I c u v g)) wp.le).trans
          (est N W x2 wl wh I c u v E coeff units count g hg)
    have rp : 0<r := Real.rpow_pos_of_pos xp _
    apply sqrt_distance (by positivity) (Real.sqrt_nonneg _) (by positivity)
    rw [div_pow,Real.sq_sqrt wp.le,Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt kp.le,
      ←pow_mul,show 46*2=92 by decide,←sub_div,abs_div,abs_of_pos wp]
    have d := abs_norm_sub_norm_le (F g*conj (F g)) (P g)
    rw [norm_mul,Complex.norm_conj,←sq] at d
    exact (div_le_div_of_nonneg_right d wp.le).trans near
  · exact signed_test_mass H Z (X^4) W wp (by positivity) I c u v

/-- The deletions are directed and need no bound on column degrees. -/
theorem mixed_pair_deletion :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (H : ℕ → ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ)
      (c : ℕ → ℕ → ℂ) (u v : ℕ → ℕ → ZMod N) (E : ℕ → ℕ → Finset ℕ),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^4 ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, Q≤H j ∧ (H j:ℝ)≤2*X^1046) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n)) →
    (∀ j∈J, ∀ t∈Icc 1 ⌊2*W j⌋₊, ((E j t).card:ℝ)≤4*r^2*X^2) →
    (∑ j∈J,|signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      remainingNorm (H j) Z (X^4) (W j) (I j) (c j) (u j) (v j) (E j)|) ≤ C/r^45 := by
  obtain ⟨L,lp,cutoff⟩ := mixed_joint_cutoffs
  obtain ⟨K,kp,rows⟩ := remaining_at_height
  refine ⟨L+1000001*K,by positivity,?_⟩
  filter_upwards [cutoff,critical_window_sizes] with N cut sizes
  intro inst X r Q Z Y W even J H D I c u v E data rangeH items count
  obtain ⟨x2,yc,heights⟩ := @sizes inst
  change 2≤X at x2
  change (Y:ℝ)≤r at yc
  have x1 : 1≤X := by linarith
  have r1 : 1≤r := Real.one_le_rpow x1 (by norm_num)
  have rp : 0<r := by linarith
  have card := heights J (fun j hj => (data j hj).2.1)
  change (J.card:ℝ)≤1000001*r at card
  have base := cut even J H D (fun _ => X^4) I c u v (by
    intro j hj
    obtain ⟨wl,wh,d1,dx,sub⟩ := data j hj
    exact ⟨wl,wh,d1,dx,one_le_pow₀ x1,le_rfl,sub⟩) rangeH items
  let M (j : ℕ) := signedPacketNorm (H j) ⌊2*W j⌋₊ Z (X^4) (W j) (I j) (c j) (u j) (v j)
  have tail : (∑ j∈J,|M j-remainingNorm (H j) Z (X^4) (W j) (I j) (c j) (u j) (v j) (E j)|)
      ≤ 1000001*K/r^45 := calc
    _ ≤ ∑ _j∈J,K/r^46 := by
      apply sum_le_sum; intro j hj
      obtain ⟨wl,wh,_,_,sub⟩ := data j hj
      have len := card_le_card sub
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at len
      have coeff : (∑ n∈I j,‖c j n‖)≤r := calc
        _ ≤ ∑ _n∈I j,(1:ℝ) := sum_le_sum (fun n hn => (items j hj n hn).1)
        _ = ((I j).card:ℝ) := by simp
        _ ≤ (Y:ℝ) := by exact_mod_cast len
        _ ≤ r := yc
      exact rows N (H j) (W j) x2 wl wh (rangeH j hj).1 (I j) (c j) (u j) (v j)
        (E j) coeff (fun n hn => (items j hj n hn).2) (count j hj)
    _ ≤ (1000001*r)*(K/r^46) := by
      rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by field_simp
  have weak : L/r^46≤L/r^45 :=
    div_le_div_of_nonneg_left lp.le (by positivity) (pow_le_pow_right₀ r1 (by decide))
  refine le_trans ?_ ((add_le_add (base.trans weak) tail).trans_eq (add_div ..).symm)
  rw [←sum_add_distrib]
  exact sum_le_sum (fun j _ => abs_sub_le _ (M j) _)

#print axioms mixed_pair_deletion

/-- A target (e,y) for the left frequency x excludes e*q=y for the right
prime q. The finite list can depend arbitrarily on x. -/
@[expose] noncomputable def frequencyPartners {N : ℕ} (X : ℝ) (B : ℕ)
    (C : Finset (ZMod N)) (T : ZMod N → Finset (ℕ × ZMod N)) (t : ℕ) : Finset ℕ :=
  (C ×ˢ C).biUnion fun zw =>
    (T (zw.1*(t:ZMod N)⁻¹)).biUnion fun ey =>
      (Icc 1 B).filter (fun s : ℕ => (s:ℝ)<X^955 ∧ ey.2*s=ey.1*zw.2)

private lemma target_unique {N : ℕ} [NeZero N] {X : ℝ} (xp : 0<X)
    (nx : X^1000=(N:ℝ)) (w y : ZMod N) (unit : IsUnit w) (e : ℕ)
    (ep : 0<e) (ex : (e:ℝ)≤X^45) (B : ℕ) :
    ((Icc 1 B).filter (fun s : ℕ => (s:ℝ)<X^955 ∧ y*s=e*w)).card≤1 := by
  have small (s : ℕ) (sx : (s:ℝ)<X^955) : e*s<N := by
    have lt : (e:ℝ)*s<N := calc
      _ < (e:ℝ)*X^955 := mul_lt_mul_of_pos_left sx (by positivity)
      _ ≤ X^45*X^955 := mul_le_mul_of_nonneg_right ex (by positivity)
      _ = _ := by rw [←pow_add]; exact nx
    exact_mod_cast lt
  apply card_le_one.mpr
  intro s hs t ht
  obtain ⟨_,sx,es⟩ := mem_filter.mp hs
  obtain ⟨_,tx,et⟩ := mem_filter.mp ht
  have eq : ((e*s:ℕ):ZMod N)=((e*t:ℕ):ZMod N) := by
    apply unit.mul_left_cancel
    push_cast
    calc
      _ = ((e:ZMod N)*w)*s := by ring
      _ = ((e:ZMod N)*w)*t := by rw [←et,show y*t*s=y*s*t by ring,es,et]
      _ = _ := by ring
  have eq' := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (small s sx),ZMod.val_natCast_of_lt (small t tx)] at eq'
  exact Nat.eq_of_mul_eq_mul_left ep eq'

theorem frequency_partner_count {N : ℕ} [NeZero N] (B : ℕ)
    (C : Finset (ZMod N)) (T : ZMod N → Finset (ℕ × ZMod N)) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    (C.card:ℝ)≤2*r → (∀ w∈C, IsUnit w) →
    (∀ x, ((T x).card:ℝ)≤X^2 ∧ ∀ a∈T x, 0<a.1 ∧ (a.1:ℝ)≤X^45) →
    ∀ t : ℕ, ((frequencyPartners X B C T t).card:ℝ)≤4*r^2*X^2 := by
  intro X r size units budget t
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have xp : 0<X := Real.rpow_pos_of_pos np _
  have nx : X^1000=(N:ℝ) := by dsimp [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  let F (zw : ZMod N × ZMod N) := T (zw.1*(t:ZMod N)⁻¹)
  have bd : (frequencyPartners X B C T t).card≤∑ zw∈C ×ˢ C,(F zw).card := by
    apply card_biUnion_le.trans; apply sum_le_sum; intro zw hzw
    apply card_biUnion_le.trans
    refine le_trans (sum_le_sum (g:=fun _ => (1:ℕ)) ?_) (by simp [F])
    intro ey he
    obtain ⟨ep,ex⟩ := (budget _).2 ey he
    exact target_unique xp nx _ _ (units _ (mem_product.mp hzw).2) _ ep ex B
  calc
    _ ≤ (∑ zw∈C ×ˢ C,((F zw).card:ℝ)) := by exact_mod_cast bd
    _ ≤ ∑ _zw∈C ×ˢ C,X^2 := sum_le_sum (fun zw _ => (budget (zw.1*(t:ZMod N)⁻¹)).1)
    _ = (C.card:ℝ)*C.card*X^2 := by rw [sum_const,nsmul_eq_mul,card_product]; push_cast; rfl
    _ ≤ (2*r)*(2*r)*X^2 := by gcongr
    _ = _ := by ring

#print axioms frequency_partner_count

/-- Any surviving ordered pair avoids every target on the list for its
left frequency. The comparison holds simultaneously across unit classes. -/
theorem remaining_frequencies {N : ℕ} [NeZero N] (W : ℝ) (C : Finset (ZMod N))
    (T : ZMod N → Finset (ℕ × ZMod N)) (z w : ZMod N) (p t q s : ℕ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let H := ⌊2*X^1046⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    0<W → W≤X^2001 → z∈C → w∈C → IsUnit z →
    (p,t)∈markedTailPairs H Z (X^4) W z → (q,s)∈markedTailPairs H Z (X^4) W w →
    s∉frequencyPartners X B C T t → ∀ a∈T p, (a.1:ZMod N)*q≠a.2 := by
  intro X H Z B wp wh zc wc uz left right stay a ha eq
  have sx : (s:ℝ)<X^955 := (joint_tail_support W w (q,s) wp wh right).2.2.2
  obtain ⟨_,_,_,pt,_⟩ := mem_filter.mp left
  obtain ⟨m,lo,_,qs,cap⟩ := mem_filter.mp right
  change (p:ZMod N)*t=z at pt
  change (q:ZMod N)*s=w at qs
  have tc := (ZMod.isUnit_iff_coprime t N).mp (isUnit_of_mul_isUnit_right (pt ▸ uz))
  have px : z*(t:ZMod N)⁻¹=p := by rw [←pt,mul_assoc,ZMod.coe_mul_inv_eq_one _ tc,mul_one]
  have prime : q.Prime := (mem_filter.mp (mem_product.mp m).1).2.1
  have sp : 0<s := by exact_mod_cast (pow_nonneg (by dsimp [X]; positivity : 0≤X) 4).trans_lt lo
  apply stay
  refine mem_biUnion.mpr ⟨(z,w),mem_product.mpr ⟨zc,wc⟩,mem_biUnion.mpr ⟨a,?_,?_⟩⟩
  · change a∈T (z*(t:ZMod N)⁻¹); rwa [px]
  · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨sp,(Nat.le_mul_of_pos_left _ prime.pos).trans cap⟩,sx,?_⟩
    change a.2*s=(a.1:ZMod N)*w
    rw [←eq,mul_assoc,qs]

#print axioms remaining_frequencies

/-- A box of two dilations and an interval of offsets. -/
@[expose] noncomputable def dilationTargets {N : ℕ} (L K : ℕ)
    (x : ZMod N) : Finset (ℕ × ZMod N) :=
  ((Icc 1 L ×ˢ Icc 1 L) ×ˢ Icc (-(K:ℤ)) (K:ℤ)).image
    (fun a => (a.1.2,(a.1.1:ZMod N)*x+a.2))

theorem dilation_targets {N : ℕ} (X : ℝ) (hx : 1≤X) (L K : ℕ)
    (budget : (L:ℝ)^2*(2*K+1)≤X^2) (x : ZMod N) :
    ((dilationTargets L K x).card:ℝ)≤X^2 ∧
    (∀ a∈dilationTargets L K x, 0<a.1 ∧ (a.1:ℝ)≤X^45) ∧
    ∀ d e : ℕ, 0<d → d≤L → 0<e → e≤L → ∀ h : ℤ, |h|≤K →
      (e,(d:ZMod N)*x+h)∈dilationTargets L K x := by
  have lx : (L:ℝ)≤X := by
    apply le_of_sq_le_sq _ (by linarith)
    exact (le_mul_of_one_le_right (sq_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) K])).trans budget
  refine ⟨?_,?_,?_⟩
  · have le : (dilationTargets L K x).card≤L^2*(2*K+1) := by
      apply card_image_le.trans
      have size : (Icc (-(K:ℤ)) (K:ℤ)).card=2*K+1 := by rw [Int.card_Icc]; omega
      simp [card_product,Nat.card_Icc,size,sq]
    exact le_trans (by exact_mod_cast le) budget
  · intro a ha
    obtain ⟨⟨⟨d,e⟩,h⟩,mem,rfl⟩ := mem_image.mp ha
    obtain ⟨ep,ex⟩ := mem_Icc.mp (mem_product.mp (mem_product.mp mem).1).2
    exact ⟨ep, ((Nat.cast_le (α:=ℝ)).mpr ex).trans (lx.trans (le_self_pow₀ hx (by decide)))⟩
  · intro d e dp dx ep ex h hk
    exact mem_image.mpr ⟨((d,e),h),mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨dp,dx⟩,
      mem_Icc.mpr ⟨ep,ex⟩⟩,mem_Icc.mpr (abs_le.mp hk)⟩,rfl⟩

#print axioms dilation_targets

@[expose] def packetClasses {N : ℕ} (I : Finset ℕ) (u v : ℕ → ZMod N) : Finset (ZMod N) :=
  I.image u ∪ I.image v

/-- At the joint cutoff, all left residues can specify different lists.
This is a comparison at zero twist with the original norm at Q. -/
theorem mixed_frequency_exclusion :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let H := ⌊2*X^1046⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ)
      (c : ℕ → ℕ → ℂ) (u v : ℕ → ℕ → ZMod N) (T : ℕ → ZMod N → Finset (ℕ × ZMod N)),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^4 ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n)) →
    (∀ j∈J, ∀ x, ((T j x).card:ℝ)≤X^2 ∧ ∀ a∈T j x, 0<a.1 ∧ (a.1:ℝ)≤X^45) →
    let E j := frequencyPartners X ⌊2*W j⌋₊ (packetClasses (I j) (u j) (v j)) (T j)
    (∑ j∈J,|signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      remainingNorm H Z (X^4) (W j) (I j) (c j) (u j) (v j) (E j)|) ≤ C/r^45 := by
  obtain ⟨K,kp,est⟩ := mixed_pair_deletion
  refine ⟨K,kp,?_⟩
  filter_upwards [est,critical_window_sizes] with N main sizes
  intro inst X r Q H Z Y W even J D I c u v T data items budget E
  obtain ⟨x2,yc,_⟩ := @sizes inst
  change 2≤X at x2
  change (Y:ℝ)≤r at yc
  have x1 : 1≤X := by linarith
  have qh : Q≤H := Nat.floor_mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ x1 (by decide : 1002≤1046)) (by norm_num))
  apply main even J (fun _ => H) D I c u v E data (fun _ _ =>
    ⟨qh,Nat.floor_le (by positivity)⟩) items
  intro j hj t _
  let A := packetClasses (I j) (u j) (v j)
  have len := card_le_card (data j hj).2.2.2.2
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at len
  have size : (A.card:ℝ)≤2*r := by
    have bound : A.card≤Y+Y := (card_union_le ..).trans
      (Nat.add_le_add (card_image_le.trans len) (card_image_le.trans len))
    exact (show (A.card:ℝ)≤(Y:ℝ)+Y by exact_mod_cast bound).trans (by linarith only [yc])
  have units (w : ZMod N) (hw : w∈A) : IsUnit w := by
    rcases mem_union.mp hw with l|r'
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp l
      exact (items j hj n hn).2.1
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp r'
      exact (items j hj n hn).2.2
  exact frequency_partner_count _ A (T j) size units (budget j hj) t

#print axioms mixed_frequency_exclusion

/-- Rational separation for every ordered pair outside the deletion sets. -/
theorem remaining_dilations {N : ℕ} [NeZero N] (W : ℝ) (C : Finset (ZMod N))
    (L K : ℕ) (z w : ZMod N) (p t q s : ℕ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let H := ⌊2*X^1046⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    1≤X → (L:ℝ)^2*(2*K+1)≤X^2 → 0<W → W≤X^2001 → z∈C → w∈C → IsUnit z →
    (p,t)∈markedTailPairs H Z (X^4) W z → (q,s)∈markedTailPairs H Z (X^4) W w →
    s∉frequencyPartners X B C (dilationTargets L K) t →
    ∀ d e b : ℕ, 0<d → 0<e → 0<b → b*d≤L → b*e≤L →
      ∀ a : ℤ, (K:ℤ) < |(b:ℤ)*(e*q-d*p)-a*N| := by
  intro X H Z B x1 budget wp wh zc wc uz left right stay d e b dp ep bp bd be a
  by_contra! close
  let h : ℤ := (b:ℤ)*(e*q-d*p)-a*N
  have target := (dilation_targets X x1 L K budget (p:ZMod N)).2.2
    (b*d) (b*e) (Nat.mul_pos bp dp) bd (Nat.mul_pos bp ep) be h close
  apply remaining_frequencies W C (dilationTargets L K) z w p t q s wp wh zc wc uz left right
    stay _ target
  change ((b*e:ℕ):ZMod N)*q=((b*d:ℕ):ZMod N)*p+(h:ZMod N)
  dsimp only [h]
  push_cast
  rw [ZMod.natCast_self]
  ring

#print axioms remaining_dilations

theorem mixed_dilation_exclusion :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let H := ⌊2*X^1046⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ)
      (c : ℕ → ℕ → ℂ) (u v : ℕ → ℕ → ZMod N) (L K : ℕ → ℕ),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^4 ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n)) →
    (∀ j∈J, (L j:ℝ)^2*(2*K j+1)≤X^2) →
    let E j := frequencyPartners X ⌊2*W j⌋₊ (packetClasses (I j) (u j) (v j)) (dilationTargets (L j) (K j))
    (∑ j∈J,|signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      remainingNorm H Z (X^4) (W j) (I j) (c j) (u j) (v j) (E j)|) ≤ C/r^45 := by
  obtain ⟨C,cp,est⟩ := mixed_frequency_exclusion
  refine ⟨C,cp,?_⟩
  filter_upwards [est,critical_window_sizes] with N main sizes
  intro inst X r Q H Z Y W even J D I c u v L K data items budget E
  have x2 : 2≤X := (@sizes inst).1
  apply main even J D I c u v (fun j => dilationTargets (L j) (K j)) data items
  intro j hj x
  have bound := dilation_targets X (by linarith) (L j) (K j) (budget j hj) x
  exact ⟨bound.1,bound.2.1⟩

#print axioms mixed_dilation_exclusion

theorem remaining_zero_offset {N : ℕ} [NeZero N] (W : ℝ) (C : Finset (ZMod N))
    (z w : ZMod N) (p t q s : ℕ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let H := ⌊2*X^1046⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    1≤X → 0<W → W≤X^2001 → z∈C → w∈C → IsUnit z →
    (p,t)∈markedTailPairs H Z (X^4) W z → (q,s)∈markedTailPairs H Z (X^4) W w →
    s∉frequencyPartners X B C (dilationTargets ⌊X⌋₊ 0) t →
    ∀ d e : ℕ, 0<d → (d:ℝ)≤X → 0<e → (e:ℝ)≤X → (d:ZMod N)*p≠e*q := by
  intro X H Z B x1 wp wh zc wc uz left right stay d e dp dx ep ex eq
  have budget : (⌊X⌋₊:ℝ)^2*(2*((0:ℕ):ℝ)+1)≤X^2 := by
    simp only [Nat.cast_zero,mul_zero,zero_add,mul_one]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) _
  have target := (dilation_targets X x1 ⌊X⌋₊ 0 budget (p:ZMod N)).2.2
    d e dp (Nat.le_floor dx) ep (Nat.le_floor ex) 0 (by simp)
  apply remaining_frequencies W C (dilationTargets ⌊X⌋₊ 0) z w p t q s wp wh zc wc uz left right
    stay _ target
  change (e:ZMod N)*q=(d:ZMod N)*p+((0:ℤ):ZMod N)
  simpa using eq.symm

#print axioms remaining_zero_offset

end HypothesisS
