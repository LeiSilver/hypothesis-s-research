module
public import PacketVariance

/-! Freeze the true signed prime tail in intervals of whole products. -/
public section
open Finset MeasureTheory
open scoped Interval Classical
namespace HypothesisS

private def prodNat (x : ℕ × ℕ) := x.1*x.2

private def cell (N H j : ℕ) (E : Finset (ℕ × ℕ)) :=
  E.filter (fun x => prodNat x/(H*N)=j)

private lemma occupancy {N Q Z H : ℕ} [NeZero N] {D W : ℝ} {u : ZMod N}
    (dp : 0≤D) (large : ⌊2*W⌋₊≤Q^2) (hp : 0<H)
    (E : Finset (ℕ × ℕ)) (sub : E⊆markedTailPairs Q Z D W u) (j : ℕ) :
    (cell N H j E).card≤H := by
  let f (x : ℕ × ℕ) := prodNat x/N%H
  refine (card_le_card_of_injOn (s:=cell N H j E) (t:=range H) f
      (fun x _ => mem_range.mpr (Nat.mod_lt _ hp)) ?_).trans_eq (card_range H)
  intro x hx y hy eq
  obtain ⟨xe,xb⟩ := mem_filter.mp hx
  obtain ⟨ye,yb⟩ := mem_filter.mp hy
  apply marked_product_injective u dp large (sub xe) (sub ye)
  have upper : prodNat x/N/H=prodNat y/N/H := by
    simpa only [Nat.div_div_eq_div_mul,Nat.mul_comm N H] using xb.trans yb.symm
  have quot : prodNat x/N=prodNat y/N := by
    calc
      _ = f x+H*(prodNat x/N/H) := (Nat.mod_add_div ..).symm
      _ = f y+H*(prodNat y/N/H) := by rw [eq,upper]
      _ = _ := Nat.mod_add_div ..
  have res (z) (hz : z∈E) : (prodNat z:ZMod N)=u := by
    simpa only [prodNat,Nat.cast_mul] using (mem_filter.mp (sub hz)).2.2.2.1
  have rem := congrArg ZMod.val ((res x xe).trans (res y ye).symm)
  simp only [ZMod.val_natCast] at rem
  change prodNat x=prodNat y
  calc
    _ = prodNat x%N+N*(prodNat x/N) := (Nat.mod_add_div ..).symm
    _ = prodNat y%N+N*(prodNat y/N) := by rw [rem,quot]
    _ = _ := Nat.mod_add_div ..

private noncomputable def mark (D : ℝ) (x : ℕ × ℕ) : ℂ := (Real.log x.1:ℂ)*cofactorMu D x.2

/-- Signed physical mass of one half-open product cell, before testing. -/
@[expose] noncomputable def productCellMass (N H j : ℕ) (D : ℝ) (E : Finset (ℕ × ℕ)) : ℂ :=
  ∑ x ∈ E.filter (fun x => x.1*x.2/(H*N)=j), (Real.log x.1:ℂ)*cofactorMu D x.2

private lemma mark_le {N Q Z : ℕ} {D W : ℝ} {u : ZMod N} (dp : 0≤D)
    {x : ℕ × ℕ} (hx : x∈markedTailPairs Q Z D W u) :
    ‖mark D x‖≤D*Real.log ⌊2*W⌋₊ := by
  obtain ⟨rect,_,_,_,_⟩ := mem_filter.mp hx
  obtain ⟨bd,pr,_⟩ := mem_filter.mp (mem_product.mp rect).1
  have logs := Real.log_le_log (by exact_mod_cast pr.pos : 0<(x.1:ℝ)) (by exact_mod_cast (mem_Ioc.mp bd).2 : (x.1:ℝ)≤⌊2*W⌋₊)
  rw [mark,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pr.pos)),mul_comm D]
  exact mul_le_mul logs (cofactorMu_bound dp _) (norm_nonneg _) (Real.log_natCast_nonneg _)

/-- Any subcollection of a physical prime row can be sampled once per product cell. -/
theorem product_cell_freezing {N Q Z H : ℕ} [NeZero N] {D W : ℝ} (u : ZMod N)
    (wp : 0<W) (dp : 0≤D) (large : ⌊2*W⌋₊≤Q^2) (hp : 0<H)
    (E : Finset (ℕ × ℕ)) (sub : E⊆markedTailPairs Q Z D W u)
    (g : ℝ → ℂ) (test : packetEnergyTest g) :
    let B := ⌊2*W⌋₊
    let b := H*N
    ‖(∑ x∈E,markedPairWeight D W g x) -
      ∑ j∈range (B/b+1),productCellMass N H j D E*g (((j*b:ℕ):ℝ)/W)‖ ≤
      2*H*(D*Real.log B) := by
  intro B b
  obtain ⟨h,hh,prim,_,_,unit⟩ := test
  let J := B/b+1
  let M := D*Real.log B
  let f (k : ℕ) := g ((k:ℝ)/W)
  let V := gridVariation f
  let z (j : ℕ) := min (j*b) B
  have mp : 0≤M := mul_nonneg dp (Real.log_natCast_nonneg _)
  have bp : 0<b := Nat.mul_pos hp (Nat.pos_of_ne_zero (NeZero.ne N))
  have mono : Monotone V := fun _ _ le => sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => norm_nonneg _)
  have zm : Monotone z := fun _ _ le => min_le_min_right _ (Nat.mul_le_mul_right _ le)
  have cap (x) (hx : x∈E) : prodNat x≤B := (mem_filter.mp (sub hx)).2.2.2.2
  have maps (x) (hx : x∈E) : prodNat x/b∈range J :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (cap x hx)))
  have localBounds (j x) (hx : x∈cell N H j E) :
      j*b≤prodNat x ∧ prodNat x≤z (j+1) := by
    obtain ⟨he,eq⟩ := mem_filter.mp hx
    change prodNat x/b=j at eq
    rw [←eq]
    refine ⟨Nat.div_mul_le_self ..,le_min ?_ (cap x he)⟩
    exact (Nat.lt_mul_div_succ (prodNat x) bp).le.trans_eq (Nat.mul_comm ..)
  have one (j : ℕ) :
      ‖(∑ x∈cell N H j E,markedPairWeight D W g x)-
        productCellMass N H j D E*f (j*b)‖≤(H:ℝ)*M*(V (z (j+1))-V (z j)) := by
    change ‖(∑ x∈cell N H j E,markedPairWeight D W g x)-
      (∑ x∈cell N H j E,mark D x)*f (j*b)‖≤_
    rw [sum_mul,←sum_sub_distrib]
    have dpos := sub_nonneg.mpr (mono (zm (Nat.le_succ j)))
    calc
      _ ≤ ∑ x∈cell N H j E,‖markedPairWeight D W g x-mark D x*f (j*b)‖ := norm_sum_le ..
      _ ≤ ∑ _x∈cell N H j E,M*(V (z (j+1))-V (z j)) := by
        apply sum_le_sum; intro x hx
        have ⟨lo,hi⟩ := localBounds j x hx
        have xe := (mem_filter.mp hx).1
        have start : z j=j*b := min_eq_left (lo.trans (cap x xe))
        have path := (grid_variation_path f lo).trans (sub_le_sub_right (mono hi) _)
        rw [show markedPairWeight D W g x=mark D x*f (prodNat x) by
          simp only [markedPairWeight,mark,f,prodNat,Nat.cast_mul,mul_assoc],←mul_sub,norm_mul,start]
        exact mul_le_mul (mark_le dp (sub xe)) path (norm_nonneg _) mp
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul, mul_assoc (H:ℝ) M]
        have cnt : ((cell N H j E).card:ℝ)≤H := by exact_mod_cast occupancy dp large hp E sub j
        exact mul_le_mul_of_nonneg_right cnt (mul_nonneg mp dpos)
  have vcap : V B≤2 := by
    have size : (B:ℝ)*W⁻¹≤4 := by
      rw [←div_eq_mul_inv,div_le_iff₀ wp]; exact (Nat.floor_le (by positivity : 0≤2*W)).trans (by linarith)
    simpa only [V,f,div_eq_mul_inv] using grid_variation_of_energy g h hh prim unit W⁻¹ (inv_nonneg.mpr wp.le) B size
  have tel (n : ℕ) : (∑ j∈range n,(V (z (j+1))-V (z j)))=V (z n) := by
    induction n with
    | zero => simp [z,V,gridVariation]
    | succ n ih => rw [sum_range_succ,ih]; ring
  rw [←sum_fiberwise_of_maps_to maps (markedPairWeight D W g),←sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun j _ => one j)).trans ?_)
  rw [←mul_sum,tel]
  exact (mul_le_mul_of_nonneg_left ((mono (min_le_right ..)).trans vcap) (mul_nonneg (Nat.cast_nonneg _) mp)).trans_eq (by ring)

#print axioms product_cell_freezing

/-- Coefficients of the combined physical rows on the same product cells. -/
@[expose] noncomputable def signedCellMass {N : ℕ} (Q Z H : ℕ) (D W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (j : ℕ) : ℂ :=
  ∑ n∈I,c n*(productCellMass N H j D (markedTailPairs Q Z D W (u n))-
    productCellMass N H j D (markedTailPairs Q Z D W (v n)))

private lemma signed_cell_comparison {N Q Z H : ℕ} [NeZero N] {D W : ℝ}
    (wp : 0<W) (dp : 0≤D) (large : ⌊2*W⌋₊≤Q^2) (hp : 0<H)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) :
    let B := ⌊2*W⌋₊
    let b := H*N
    let J := range (B/b+1)
    let x (j : ℕ) := ((j*b:ℕ):ℝ)/W
    let w := signedCellMass Q Z H D W I c u v
    |signedPacketNorm Q B Z D W I c u v-
      Real.sqrt (∫ y,‖packetProfile J x w y‖^2)/Real.sqrt W|≤
      (∑ n∈I,‖c n‖)*(4*H*(D*Real.log B)/Real.sqrt W) := by
  intro B b J x w
  let A (g : ℝ → ℂ) := ∑ n∈I,c n*(
    signedMarkedBand Q B Z D W (u n) g-signedMarkedBand Q B Z D W (v n) g)
  let T (g : ℝ → ℂ) := ∑ j∈J,w j*g (x j)
  obtain ⟨upper,attain⟩ := packet_profile_duality J x w
  apply packet_norm_comparison A T (Real.sqrt_pos.mpr wp) _ upper attain
  intro g hg
  let S (z : ZMod N) := signedMarkedBand Q B Z D W z g
  let F (z : ZMod N) := ∑ j∈J,productCellMass N H j D (markedTailPairs Q Z D W z)*g (x j)
  have one (z : ZMod N) : ‖S z-F z‖≤2*H*(D*Real.log B) := by
    dsimp only [S]; rw [signed_tail_as_pairs Q Z D W z g wp hg.choose_spec.2.2.2.1]
    exact product_cell_freezing z wp dp large hp _ Subset.rfl g hg
  have two (n : ℕ) : ‖(S (u n)-S (v n))-(F (u n)-F (v n))‖≤4*H*(D*Real.log B) := by
    rw [show (S (u n)-S (v n))-(F (u n)-F (v n))=(S (u n)-F (u n))-(S (v n)-F (v n)) by abel]
    exact (norm_sub_le ..).trans ((add_le_add (one _) (one _)).trans_eq (by ring))
  have unfoldT : T g=∑ n∈I,c n*(F (u n)-F (v n)) := by
    dsimp only [T,w,signedCellMass,F]
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro n _
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intro j _; ring
  rw [unfoldT]
  change ‖(∑ n∈I,c n*(S (u n)-S (v n)))-_‖/Real.sqrt W≤_
  rw [←sum_sub_distrib]; simp_rw [←mul_sub]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr wp)).mpr
  rw [mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr wp).ne',sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum (fun n _ => ?_))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (two n) (norm_nonneg _)

/-- The original mixed packet norm is approximated by one weighted mass per
product cell. The resolution parameter controls both cell count and norm error. -/
theorem signed_product_cell_variance {N Q Z : ℕ} [NeZero N] {D W G : ℝ}
    (wp : 0<W) (dp : 0≤D) (large : ⌊2*W⌋₊≤Q^2) (gp : 0<G) (scale : 2*G≤Real.sqrt W)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) :
    let B := ⌊2*W⌋₊
    let H := ⌊Real.sqrt W/G⌋₊
    let b := H*N
    let J := B/b+1
    let x (j : ℕ) := ((j*b:ℕ):ℝ)/W
    let w := signedCellMass Q Z H D W I c u v
    0<H ∧ (J:ℝ)≤1+4*G*Real.sqrt W/N ∧
    |signedPacketNorm Q B Z D W I c u v-
      Real.sqrt (∫ y,‖packetProfile (range J) x w y‖^2)/Real.sqrt W|≤
      (∑ n∈I,‖c n‖)*(4*(D*Real.log B)/G) := by
  intro B H b J x w
  have rp := Real.sqrt_pos.mpr wp
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have two : 2≤Real.sqrt W/G := (le_div_iff₀ gp).mpr scale
  have hp : 0<H := Nat.floor_pos.mpr (by linarith)
  have hr : 0<(H:ℝ) := by exact_mod_cast hp
  have floor : Real.sqrt W/G<(H:ℝ)+1 := Nat.lt_floor_add_one _
  have lower : Real.sqrt W≤2*(H:ℝ)*G := (div_le_iff₀ gp).mp (by linarith)
  have upper : (H:ℝ)*G≤Real.sqrt W := (le_div_iff₀ gp).mp (Nat.floor_le (by positivity))
  have count : (B/b:ℕ)*((b:ℕ):ℝ)≤2*W := by
    have raw := Nat.div_mul_le_self B b
    exact (by exact_mod_cast raw : ((B/b:ℕ):ℝ)*(b:ℝ)≤B).trans (Nat.floor_le (by positivity))
  refine ⟨hp,?_,?_⟩
  · change (((B/b+1:ℕ):ℝ))≤_
    push_cast
    suffices ((B/b:ℕ):ℝ)≤4*G*Real.sqrt W/N by linarith
    apply (le_div_iff₀ np).mpr
    apply le_of_mul_le_mul_left (a:=(H:ℝ)) _ hr
    have base : ((B/b:ℕ):ℝ)*((H:ℝ)*N)≤2*W := by simpa only [b,Nat.cast_mul] using count
    nlinarith only [base,Real.sq_sqrt wp.le,mul_le_mul_of_nonneg_right lower rp.le]
  · refine (signed_cell_comparison wp dp large hp I c u v).trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg (fun _ _ => norm_nonneg _)))
    apply (div_le_div_iff₀ rp gp).mpr
    have m := mul_le_mul_of_nonneg_left upper (mul_nonneg dp (Real.log_natCast_nonneg B))
    nlinarith only [m]

#print axioms signed_product_cell_variance

/-- Normalized variance norm of the physical product-cell masses. -/
@[expose] noncomputable def productCellNorm {N : ℕ} (Q Z H : ℕ) (D W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) : ℝ :=
  Real.sqrt (∫ y,‖packetProfile (range (⌊2*W⌋₊/(H*N)+1))
    (fun j => (((j*(H*N):ℕ):ℝ)/W)) (signedCellMass Q Z H D W I c u v) y‖^2)/Real.sqrt W

open Filter

/-- For the positive cofactor choice the total compression error on all critical
heights and the full small-input window tends to zero with logarithmic resolution. -/
theorem mixed_product_cell_packets (cutoff : ℕ → ℕ := fun N => ⌊Real.log N/400000⌋₊) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let L := Real.log N
    let I := Icc 2 ⌊2*(L^2*(Real.log L)^4)⌋₊
    let Q := ⌊2*X^1002⌋₊
    let Z := cutoff N
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    let H (j : ℕ) := ⌊Real.sqrt (W j)/L^12⌋₊
    let K (j : ℕ) := ⌊2*W j⌋₊/(H j*N)+1
    ∀ (J : Finset ℕ) (c : ℕ → ℕ → ℂ) (u v : ℕ → ℕ → ZMod N),
    (∀ j∈J,X^1999≤W j ∧ W j≤X^2001) → (∀ j∈J,∀ n∈I,‖c j n‖≤1) →
    (∀ j∈J,0<H j ∧ (K j:ℝ)≤1+4*L^12*Real.sqrt (W j)/N ∧
      (W j≤(N:ℝ)^2 → (K j:ℝ)≤1+4*L^12)) ∧
    (∑ j∈J,|signedPacketNorm Q ⌊2*W j⌋₊ Z 1 (W j) I (c j) (u j) (v j)-
      productCellNorm Q Z (H j) 1 (W j) I (c j) (u j) (v j)|)≤352/L^4 := by
  let cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have small := (isLittleO_log_rpow_rpow_atTop (12:ℝ) (by norm_num : 0<(1:ℝ)/1000)).bound
    (by norm_num : 0<(1:ℝ)/2)
  filter_upwards [cast.eventually small,cast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp cast).eventually_ge_atTop 2] with N sm l1 x2
  intro inst X L I Q Z W H K J c u v heights coeff
  change 1≤L at l1
  change 2≤X at x2
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have lp : 0<L := by linarith
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  change ‖L^(12:ℝ)‖≤1/2*‖X‖ at sm
  rw [show (12:ℝ)=((12:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg lp.le _),Real.norm_eq_abs,abs_of_pos xp] at sm
  have logX : Real.log X=L/1000 := by dsimp only [X,L]; rw [Real.log_rpow np]; ring
  have labels : (I.card:ℝ)≤2*L^6 := by
    have raw : I.card≤⌊2*(L^2*(Real.log L)^4)⌋₊ := by dsimp only [I]; rw [Nat.card_Icc]; omega
    have ll : Real.log L≤L := (Real.log_le_sub_one_of_pos lp).trans (by linarith)
    have a := pow_le_pow_left₀ (Real.log_nonneg l1) ll 4
    refine (by exact_mod_cast raw : (I.card:ℝ)≤⌊2*(L^2*(Real.log L)^4)⌋₊).trans ((Nat.floor_le (by positivity)).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg L)]
  let E (j : ℕ) := |signedPacketNorm Q ⌊2*W j⌋₊ Z 1 (W j) I (c j) (u j) (v j)-
      productCellNorm Q Z (H j) 1 (W j) I (c j) (u j) (v j)|
  have each (j) (hj : j∈J) : (0<H j ∧ (K j:ℝ)≤1+4*L^12*Real.sqrt (W j)/N) ∧ E j≤32/L^5 := by
    obtain ⟨wl,wh⟩ := heights j hj
    have wp := (pow_pos xp 1999).trans_le wl
    have low : X≤Real.sqrt (W j) := (Real.le_sqrt xp.le wp.le).mpr ((pow_le_pow_right₀ x1 (by decide : 2≤1999)).trans wl)
    obtain ⟨hpos,num,err⟩ := signed_product_cell_variance (Q:=Q) (Z:=Z) wp (by norm_num : (0:ℝ)≤1)
      (critical_tail_cutoff x2 wp wh) (pow_pos lp 12) (by linarith only [sm,low])
      I (c j) (u j) (v j)
    refine ⟨⟨hpos,num⟩,?_⟩
    have bl : 1≤⌊2*W j⌋₊ := Nat.le_floor (by push_cast; linarith only [wl,one_le_pow₀ x1 (n:=1999)])
    have bc : (⌊2*W j⌋₊:ℝ)≤X^2002 := (Nat.floor_le (by positivity : 0≤2*W j)).trans
      ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring))
    have lr := Real.log_le_log (by exact_mod_cast bl : 0<(⌊2*W j⌋₊:ℝ)) bc
    rw [Real.log_pow,logX] at lr
    have logcap : Real.log ⌊2*W j⌋₊≤4*L := by push_cast at lr; linarith
    have wt : (∑ n∈I,‖c j n‖)≤2*L^6 :=
      (sum_le_sum (s:=I) (g:=fun _ => (1:ℝ)) (fun n hn => coeff j hj n hn)).trans (by simpa using labels)
    change E j≤_ at err
    refine err.trans ?_
    rw [one_mul]
    calc
      _ ≤ 2*L^6*(4*(4*L)/L^12) := mul_le_mul wt (by gcongr) (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  constructor
  · intro j hj; obtain ⟨h,num⟩ := (each j hj).1
    refine ⟨h,num,fun w => num.trans ?_⟩
    have r := (Real.sqrt_le_iff.mpr ⟨np.le,w⟩)
    have m := mul_le_mul_of_nonneg_left r (show 0≤4*L^12 by positivity)
    exact add_le_add_right ((div_le_iff₀ np).mpr m) _
  have card : (J.card:ℝ)≤11*L := (critical_height_count N l1 J (fun j hj => (heights j hj).2)).trans (by linarith)
  change (∑ j∈J,E j)≤_
  calc
    _ ≤ ∑ _j∈J,32/L^5 := sum_le_sum (fun j hj => (each j hj).2)
    _ ≤ (11*L)*(32/L^5) := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by field_simp; ring

#print axioms mixed_product_cell_packets

end HypothesisS
