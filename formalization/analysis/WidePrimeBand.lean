module
public import CoprimePacket

/-! Untwisted norm comparison for the additional prime band. -/
public section
open Finset Filter
namespace HypothesisS

private lemma one_period {N : ℕ} [NeZero N] (W X : ℝ) (x2 : 2≤X)
    (nn : X^1000=(N:ℝ)) (wp : 0<W) (wh : W≤X^2001) (R : ℕ) (rl : X^1002≤R) :
    criticalGridEnd N R 1 W=N := by
  have xp : 0<X := by linarith
  have nr : 2*W≤(R:ℝ)*N := calc
    _ ≤ X*X^2001 := mul_le_mul x2 wh wp.le xp.le
    _ = X^1002*N := by rw [←nn]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right rl (Nat.cast_nonneg _)
  have pos := (show (0:ℝ)<2*W by positivity).trans_le nr
  have h : 2*W/((R:ℝ)*N)≤1 := (div_le_one pos).mpr nr
  have ce : ⌈2*W/((R:ℝ)*N)⌉₊=1 :=
    le_antisymm (Nat.ceil_le.mpr (by simpa using h)) (Nat.ceil_pos.mpr (by positivity))
  simp only [criticalGridEnd,Nat.cast_one,mul_one,ce,one_mul]

private lemma band_partition {N Q H B : ℕ} (Z : ℕ) (D W : ℝ) (q : Q≤H) (h : H≤B)
    (same : criticalGridEnd N Q 1 W=criticalGridEnd N H 1 W) (z : ZMod N) (g : ℝ → ℂ) :
    signedMarkedBand Q B Z D W z g =
      signedMarkedBand Q H Z D W z g + signedMarkedBand H B Z D W z g := by
  simp only [signedMarkedBand,same,sum_filter]
  exact (sum_Ioc_consecutive _ q h).symm

/-- The upper endpoint of the removed interval may vary with height.
Each norm is taken at the original test positions before summing the errors. -/
theorem mixed_wide_prime_cutoff :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (H : ℕ → ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ)
      (c : ℕ → ℕ → ℂ) (u v : ℕ → ℕ → ZMod N),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤r ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, Q≤H j ∧ (H j:ℝ)≤2*X^1064) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n)) →
    (∑ j∈J,|signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      signedPacketNorm (H j) ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j)|) ≤ C/r^46 := by
  obtain ⟨L,lp,band⟩ := wide_signed_mark_band
  refine ⟨1000001*L,by positivity,?_⟩
  have xt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [critical_window_sizes,xt.eventually_ge_atTop 8] with N sizes x8
  intro inst X r Q Z Y W even J H D I c u v data cut items
  obtain ⟨x2,yc,count⟩ := @sizes inst
  change (Y:ℝ)≤r at yc
  change 8≤X at x8
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have nn : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have ql : X^1002≤(Q:ℝ) := by
    have up : 2*X^1002<(Q:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [up,one_le_pow₀ x1 (n:=1002)]
  have scale : L*X^((-48:ℝ)/100)=L/r^48 := by
    dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le,div_eq_mul_inv L,←Real.rpow_neg xp.le]; norm_num
  have heights := count J (fun j hj => (data j hj).2.1)
  change (J.card:ℝ)≤1000001*r at heights
  calc
    _ ≤ ∑ _j∈J,L/r^47 := by
      apply sum_le_sum; intro j hj
      obtain ⟨wl,wh,d1,dr,sub⟩ := data j hj
      obtain ⟨qh,cap⟩ := cut j hj
      have wp := (pow_pos xp _).trans_le wl
      have sp := Real.sqrt_pos.mpr wp
      have len := card_le_card sub
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at len
      have coeff : (∑ n∈I j, ‖c j n‖)≤r := calc
        _ ≤ ∑ _n∈I j,(1:ℝ) := sum_le_sum (fun n hn => (items j hj n hn).1)
        _ = ((I j).card:ℝ) := by simp
        _ ≤ (Y:ℝ) := by exact_mod_cast len
        _ ≤ r := yc
      let B := ⌊2*W j⌋₊
      have hb : H j≤B := Nat.le_floor (cap.trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ x1 (by decide : 1064≤1999)).trans wl) (by norm_num)))
      have same := (one_period (W j) X x2 nn wp wh Q ql).trans
        (one_period (W j) X x2 nn wp wh (H j) (ql.trans (by exact_mod_cast qh))).symm
      let F (A : ℕ) (g : ℝ → ℂ) := ∑ n∈I j,c j n*(signedMarkedBand A B Z (D j) (W j) (u j n) g -
        signedMarkedBand A B Z (D j) (W j) (v j n) g)
      let M z := ((markedTailPairs Q Z (D j) (W j) (N:=N) z).card:ℝ)*(2*D j*Real.log B)
      apply test_sup_distance (fun g => ‖F Q g‖/Real.sqrt (W j)) (fun g => ‖F (H j) g‖/Real.sqrt (W j))
        (M:=(∑ n∈I j, ‖c j n‖*(M (u j n)+M (v j n)))/Real.sqrt (W j))
      · intro g hg
        obtain ⟨h,hh,prim,left,right,unit⟩ := hg
        rw [←sub_div,abs_div,abs_of_pos sp]
        apply (div_le_div_of_nonneg_right (abs_norm_sub_norm_le ..) sp.le).trans
        dsimp only [F]; rw [←sum_sub_distrib]
        apply (div_le_iff₀ sp).mpr
        calc
          _ ≤ ∑ n∈I j, ‖c j n‖*((L/r^48)*Real.sqrt (W j)) := by
            apply (norm_sum_le ..).trans; apply sum_le_sum; intro n hn
            have e := band N Q (H j) (W j) (D j) even x8 wl wh d1 dr ql qh cap
              _ _ (items j hj n hn).2.1 (items j hj n hn).2.2 g h hh prim left right unit
            rw [scale] at e
            rw [←mul_sub,norm_mul,band_partition Z (D j) (W j) qh hb same (u j n) g,
              band_partition Z (D j) (W j) qh hb same (v j n) g,add_sub_add_comm,add_sub_cancel_right]
            exact mul_le_mul_of_nonneg_left ((div_le_iff₀ sp).mp e) (norm_nonneg _)
          _ ≤ r*((L/r^48)*Real.sqrt (W j)) := by rw [←sum_mul]; gcongr
          _ = _ := by field_simp
      · exact signed_test_mass Q Z (D j) (W j) wp (by linarith) (I j) (c j) (u j) (v j)
    _ ≤ (1000001*r)*(L/r^47) := by rw [sum_const,nsmul_eq_mul]; gcongr
    _ = _ := by field_simp

#print axioms mixed_wide_prime_cutoff

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- At each admissible prime threshold the term d = 1 is independent
of the Möbius cutoff. Bound the other rows before summing them. -/
theorem shifted_cutoff_row :
    ∃ C : ℝ, 0<C ∧ ∀ (N H : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 8≤X → X^1999≤W → W≤X^2001 → Q≤H → (H:ℝ)≤2*X^1046 →
    1≤D → D≤X^4 → ∀ (u v : ZMod N), IsUnit u → IsUnit v →
    ∀ g : ℝ → ℂ, packetEnergyTest g →
    let F (d : ℝ) := signedMarkedBand H B Z d W u g-signedMarkedBand H B Z d W v g
    ‖F D-F 1‖/Real.sqrt W≤C/r^49 := by
  obtain ⟨C,cp,rows⟩ := shifted_divisor_tail
  refine ⟨C,cp,?_⟩
  intro N H inst W D X r Q Z B even x8 wl wh qh cap d1 dx u v hu hv g test F
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have zq : Z≤H := by
    apply le_trans _ qh
    apply Nat.floor_mono
    have pos : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast pos.le]; norm_num
    exact (show Real.log N/400000≤(N:ℝ) by linarith [Real.log_le_sub_one_of_pos pos]).trans
      (scale.ge.trans (by linarith only [pow_le_pow_right₀ x1 (by decide : 1000≤1002),pow_nonneg xp.le 1002]))
  let A (a : ℕ) := sharedPrimeTail H Z a 1 W u g-sharedPrimeTail H Z a 1 W v g
  let S := Icc 1 ⌊D⌋₊
  have expand := congrArg₂ (·-·) (signed_band_divisor_expansion u g zq d1 (W:=W))
    (signed_band_divisor_expansion v g zq d1 (W:=W))
  simp only [←sum_sub_distrib,←mul_sub] at expand
  change F D=∑ d∈S,(μ d:ℂ)*A d at expand
  have mem : 1∈S := mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by exact_mod_cast d1)⟩
  have main : (μ 1:ℂ)*A 1=F 1 := by simp [A,F,sharedPrimeTail,signedMarkedBand,B]
  rw [expand,←sum_erase_add S _ mem,main,add_sub_cancel_right]
  have size := (Nat.floor_le (show 0≤D by linarith)).trans dx
  have count : ((S.erase 1).card:ℝ)≤X^4 :=
    (show ((S.erase 1).card:ℝ)≤⌊D⌋₊ by exact_mod_cast (card_le_card (erase_subset 1 S)).trans_eq (by simp [S])).trans size
  have root : Real.sqrt X=r^50 := by
    dsimp only [r]; rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast xp.le]; norm_num
  obtain ⟨h,hh,prim,left,right,energy⟩ := test
  calc
    _ ≤ (∑ d∈S.erase 1,‖(μ d:ℂ)*A d‖)/Real.sqrt W := div_le_div_of_nonneg_right (norm_sum_le ..) (Real.sqrt_nonneg _)
    _ ≤ ∑ _d∈S.erase 1,r*(C/(X^4*Real.sqrt X)) := by
      rw [sum_div]; apply sum_le_sum; intro d hd
      obtain ⟨ne,sd⟩ := mem_erase.mp hd
      obtain ⟨dp,hi⟩ := mem_Icc.mp sd
      have up := (by exact_mod_cast hi : (d:ℝ)≤⌊D⌋₊).trans size
      have e := rows N H d W even x8 wl wh qh cap (by omega) up u v hu hv g h hh prim left right energy
      have mu : ‖(μ d:ℂ)‖≤1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d)
      rw [norm_mul,mul_div_assoc]
      exact (mul_le_mul_of_nonneg_right mu (by positivity)).trans ((one_mul _).le.trans e)
    _ ≤ X^4*(r*(C/(X^4*Real.sqrt X))) := by
      rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right count (by positivity)
    _ = C/r^49 := by rw [root]; field_simp

#print axioms shifted_cutoff_row

theorem mixed_mobius_cutoffs :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (H : ℕ → ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ)
      (c : ℕ → ℕ → ℂ) (u v : ℕ → ℕ → ZMod N),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^4 ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, Q≤H j ∧ (H j:ℝ)≤2*X^1046) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n)) →
    (∑ j∈J,|signedPacketNorm (H j) ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      signedPacketNorm (H j) ⌊2*W j⌋₊ Z 1 (W j) (I j) (c j) (u j) (v j)|) ≤ C/r^47 := by
  obtain ⟨L,lp,band⟩ := shifted_cutoff_row
  refine ⟨1000001*L,by positivity,?_⟩
  have xt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [critical_window_sizes,xt.eventually_ge_atTop 8] with N sizes x8
  intro inst X r Q Z Y W even J H D I c u v data cut items
  obtain ⟨x2,yc,count⟩ := @sizes inst
  change (Y:ℝ)≤r at yc
  change 8≤X at x8
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have heights := count J (fun j hj => (data j hj).2.1)
  change (J.card:ℝ)≤1000001*r at heights
  calc
    _ ≤ ∑ _j∈J,L/r^48 := by
      apply sum_le_sum; intro j hj
      obtain ⟨wl,wh,d1,dr,sub⟩ := data j hj
      obtain ⟨qh,cap⟩ := cut j hj
      have wp := (pow_pos xp _).trans_le wl
      have sp := Real.sqrt_pos.mpr wp
      have len := card_le_card sub
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at len
      have coeff : (∑ n∈I j, ‖c j n‖)≤r := calc
        _ ≤ ∑ _n∈I j,(1:ℝ) := sum_le_sum (fun n hn => (items j hj n hn).1)
        _ = ((I j).card:ℝ) := by simp
        _ ≤ (Y:ℝ) := by exact_mod_cast len
        _ ≤ r := yc
      let B := ⌊2*W j⌋₊
      let F (d : ℝ) (g : ℝ → ℂ) := ∑ n∈I j,c j n*(signedMarkedBand (H j) B Z d (W j) (u j n) g -
        signedMarkedBand (H j) B Z d (W j) (v j n) g)
      let M z := ((markedTailPairs (H j) Z (D j) (W j) (N:=N) z).card:ℝ)*(2*D j*Real.log B)
      apply test_sup_distance (fun g => ‖F (D j) g‖/Real.sqrt (W j)) (fun g => ‖F 1 g‖/Real.sqrt (W j))
        (M:=(∑ n∈I j, ‖c j n‖*(M (u j n)+M (v j n)))/Real.sqrt (W j))
      · intro g hg
        rw [←sub_div,abs_div,abs_of_pos sp]
        apply (div_le_div_of_nonneg_right (abs_norm_sub_norm_le ..) sp.le).trans
        dsimp only [F]; rw [←sum_sub_distrib]
        apply (div_le_iff₀ sp).mpr
        calc
          _ ≤ ∑ n∈I j, ‖c j n‖*((L/r^49)*Real.sqrt (W j)) := by
            apply (norm_sum_le ..).trans; apply sum_le_sum; intro n hn
            have e := band N (H j) (W j) (D j) even x8 wl wh qh cap d1 dr
              _ _ (items j hj n hn).2.1 (items j hj n hn).2.2 g hg
            rw [←mul_sub,norm_mul]
            exact mul_le_mul_of_nonneg_left ((div_le_iff₀ sp).mp e) (norm_nonneg _)
          _ ≤ r*((L/r^49)*Real.sqrt (W j)) := by rw [←sum_mul]; gcongr
          _ = _ := by field_simp
      · exact signed_test_mass (H j) Z (D j) (W j) wp (by linarith) (I j) (c j) (u j) (v j)
    _ ≤ (1000001*r)*(L/r^48) := by rw [sum_const,nsmul_eq_mul]; gcongr
    _ = _ := by field_simp

#print axioms mixed_mobius_cutoffs

theorem mixed_joint_cutoffs :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (H : ℕ → ℕ) (D V : ℕ → ℝ) (I : ℕ → Finset ℕ)
      (c : ℕ → ℕ → ℂ) (u v : ℕ → ℕ → ZMod N),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^4 ∧ 1≤V j ∧ V j≤X^4 ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, Q≤H j ∧ (H j:ℝ)≤2*X^1046) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n)) →
    (∑ j∈J,|signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      signedPacketNorm (H j) ⌊2*W j⌋₊ Z (V j) (W j) (I j) (c j) (u j) (v j)|) ≤ C/r^46 := by
  obtain ⟨C,cp,mu⟩ := mixed_mobius_cutoffs
  obtain ⟨L,lp,wide⟩ := mixed_wide_prime_cutoff
  refine ⟨C+L+C,by positivity,?_⟩
  filter_upwards [mu,wide,critical_window_sizes] with N row band sizes
  intro inst X r Q Z Y W even J H D V I c u v data cut items
  have x2 : 2≤X := (@sizes inst).1
  have x1 : 1≤X := by linarith
  have r1 : 1≤r := Real.one_le_rpow x1 (by norm_num)
  have rp : 0<r := by linarith
  have low := row even J (fun _ => Q) D I c u v (by
    intro j hj
    obtain ⟨wl,wh,d1,dx,_,_,sub⟩ := data j hj
    exact ⟨wl,wh,d1,dx,sub⟩) (fun j hj => ⟨le_rfl,
      (show (Q:ℝ)≤H j by exact_mod_cast (cut j hj).1).trans (cut j hj).2⟩) items
  have high := row even J H V I c u v (by
    intro j hj
    obtain ⟨wl,wh,_,_,v1,vx,sub⟩ := data j hj
    exact ⟨wl,wh,v1,vx,sub⟩) cut items
  have mid := band even J H (fun _ => 1) I c u v (by
    intro j hj
    obtain ⟨wl,wh,_,_,_,_,sub⟩ := data j hj
    exact ⟨wl,wh,le_rfl,r1,sub⟩) (fun j hj => ⟨(cut j hj).1,(cut j hj).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (by decide : 1046≤1064)) (by norm_num))⟩) items
  have weaken : C/r^47≤C/r^46 :=
    div_le_div_of_nonneg_left cp.le (by positivity) (pow_le_pow_right₀ r1 (by decide))
  have tri (a b c d : ℝ) : |a-d|≤|a-b|+|b-c|+|d-c| := by
    rw [abs_sub_comm d c]
    exact (abs_sub_le a c d).trans (add_le_add (abs_sub_le a b c) le_rfl)
  refine le_trans ?_ (((add_le_add (add_le_add (low.trans weaken) mid) (high.trans weaken))).trans_eq
    (show C/r^46+L/r^46+C/r^46=(C+L+C)/r^46 by ring))
  rw [←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun j _ => tri _ _ _ _

#print axioms mixed_joint_cutoffs

/-- Simultaneous control of both endpoints for records in the new packet. -/
theorem joint_tail_support {N : ℕ} [NeZero N] (W : ℝ) (u : ZMod N) (x : ℕ × ℕ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let H := ⌊2*X^1046⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    0<W → W≤X^2001 → x∈markedTailPairs H Z (X^4) W u →
    2*X^1046<(x.1:ℝ) ∧ (x.1:ℝ)<2*X^1997 ∧ X^4<(x.2:ℝ) ∧ (x.2:ℝ)<X^955 := by
  intro X H Z wp wh hx
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have xp : 0<X := by dsimp [X]; positivity
  obtain ⟨m,dt,_,_,cap⟩ := mem_filter.mp hx
  have pl : 2*X^1046<(x.1:ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp (mem_product.mp m).1).1).1
  have maxprod := ((show (x.1:ℝ)*x.2≤⌊2*W⌋₊ by exact_mod_cast cap).trans
    (Nat.floor_le (by positivity))).trans (mul_le_mul_of_nonneg_left wh (by norm_num))
  refine ⟨pl,?_,dt,?_⟩
  · apply lt_of_mul_lt_mul_right _ (show 0≤X^4 by positivity)
    exact ((mul_lt_mul_of_pos_left dt (lt_trans (by positivity) pl)).trans_le maxprod).trans_eq (by ring)
  · apply lt_of_mul_lt_mul_left _ (show 0≤2*X^1046 by positivity)
    exact ((mul_lt_mul_of_pos_right pl (lt_trans (by positivity) dt)).trans_le maxprod).trans_eq (by ring)

#print axioms joint_tail_support

/-- Once the longer prime band has been removed, all remaining cofactors
lie in a short initial interval. -/
theorem residual_cofactor_bound (X W : ℝ) (p t : ℕ) (xp : 0<X)
    (wh : W≤X^2001) (hp : ⌊2*X^1064⌋₊<p) (cap : (p:ℝ)*t≤2*W) :
    (t:ℝ)<X^937 := by
  have pl : 2*X^1064<(p:ℝ) := Nat.lt_of_floor_lt hp
  by_contra! large
  have lt := mul_lt_mul_of_pos_right pl (pow_pos xp 937)
  have up := (mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α:=ℝ) p)).trans cap
  rw [mul_assoc,←pow_add] at lt
  exact lt.not_ge (up.trans (mul_le_mul_of_nonneg_left wh (by norm_num)))

#print axioms residual_cofactor_bound

/-- Exact collision criterion for two dilations of the prime marks.
The dilations need not be units, and the two heights may differ. -/
theorem residual_mark_collision {N : ℕ} [NeZero N] (W V : ℝ) (p q t s a b d e : ℕ)
    (z σ : ZMod N) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let H := ⌊2*X^1064⌋₊
    W≤X^2001 → V≤X^2001 → H<p → H<q → (p:ℝ)*t≤2*W → (q:ℝ)*s≤2*V →
    0<t → 0<s → 0<a → 0<b → 0<d → 0<e → (d:ℝ)*a+e*b≤X^63 →
    IsUnit z → IsUnit (a:ZMod N) → IsUnit (b:ZMod N) → (σ=1 ∨ σ= -1) →
    (p:ZMod N)*t=a*z → (q:ZMod N)*s=σ*(b*z) →
    ((d:ZMod N)*p=e*q ↔ σ=1 ∧ d*a*s=e*b*t) := by
  intro X H wh vh hp hq pt qs tp sp ap bp dp ep short uz ua ub sign rx ry
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have xp : 0<X := by dsimp [X]; positivity
  have exactN : X^1000=(N:ℝ) := by dsimp [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have tx := residual_cofactor_bound X W p t xp wh hp pt
  have sx := residual_cofactor_bound X V q s xp vh hq qs
  have small : d*a*s+e*b*t<N := by
    have bd : (d:ℝ)*a*s+e*b*t<N := calc
      _ < (d:ℝ)*a*X^937+e*b*X^937 :=
        add_lt_add (mul_lt_mul_of_pos_left sx (by positivity)) (mul_lt_mul_of_pos_left tx (by positivity))
      _ ≤ X^63*X^937 := by rw [←add_mul]; gcongr
      _ = _ := by rw [←pow_add]; exact exactN
    exact_mod_cast bd
  have us : IsUnit σ := by rcases sign with h|h <;> simp [h]
  have ut := isUnit_of_mul_isUnit_right (show IsUnit ((p:ZMod N)*t) by rw [rx]; exact ua.mul uz)
  have uv := isUnit_of_mul_isUnit_right (show IsUnit ((q:ZMod N)*s) by rw [ry]; exact us.mul (ub.mul uz))
  have left : (t:ZMod N)*s*(d*p)=z*((d*a*s:ℕ):ZMod N) := by
    push_cast
    calc
      _ = (d:ZMod N)*s*(p*t) := by ring
      _ = _ := by rw [rx]; ring
  have right : (t:ZMod N)*s*(e*q)=z*(σ*((e*b*t:ℕ):ZMod N)) := by
    push_cast
    calc
      _ = (e:ZMod N)*t*(q*s) := by ring
      _ = _ := by rw [ry]; ring
  constructor
  · intro eq
    have same := uz.mul_left_cancel (left.symm.trans ((congrArg (fun w : ZMod N => (t:ZMod N)*s*w) eq).trans right))
    rcases sign with plus|minus
    · rw [plus,one_mul] at same
      have l : d*a*s<N := by omega
      have r : e*b*t<N := by omega
      exact ⟨plus,by simpa only [ZMod.val_natCast_of_lt l,ZMod.val_natCast_of_lt r] using congrArg ZMod.val same⟩
    · have zero : ((d*a*s+e*b*t:ℕ):ZMod N)=0 := by
        rw [Nat.cast_add,same,minus,neg_one_mul,neg_add_cancel]
      exact False.elim (small.not_ge (Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).mp zero)))
  · rintro ⟨plus,same⟩
    apply (ut.mul uv).mul_left_cancel
    rw [left,right,plus,one_mul,same]

#print axioms residual_mark_collision

end HypothesisS
