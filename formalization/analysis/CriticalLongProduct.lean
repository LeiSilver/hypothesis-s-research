module
public import AdditiveTwistPacket
public import VaughanPacket

/-! Untwisted long-product comparison throughout the critical height window. -/
public section
open Finset ArithmeticFunction Filter MeasureTheory
open scoped Classical
namespace HypothesisS

/-- At every critical height the variation in the ordinary-prime replacement
costs a negative power even before cofactor weights and labels are summed. -/
theorem critical_long_product_variation {N : ℕ} [NeZero N] (W : ℝ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let T := heightCofactorCutoff N W
    let Q := ⌊2*X^1002⌋₊
    let B := ⌊2*W⌋₊
    let U := ⌊r^8⌋₊
    let K := ⌊Real.sqrt W/r^32⌋₊
    2≤X → 2≤r → X^1999≤W → W≤X^2001 →
    ∀ (S : Finset ℕ), S⊆Ioc T (B/(Q+1)) →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ g, packetEnergyTest g →
    (∑ t∈S, ‖testedLongProductError B U Q K W {t} u g -
      testedLongProductError B U Q K W {t} v g‖)/Real.sqrt W ≤ 12000000/r^15 := by
  intro X r T Q B U K x2 r2 wl wh S sector u v hu hv g test
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have rp : 0<r := by linarith
  have r1 : 1≤r := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have nn : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have rx : r^100=X := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
  have xw : X≤W := (le_self_pow₀ x1 (by decide : 1999≠0)).trans wl
  have w1 : 1≤W := x1.trans xw
  have wp : 0<W := xp.trans_le xw
  have sp := Real.sqrt_pos.mpr wp
  have sqw := Real.sq_sqrt wp.le
  have bval : (B:ℝ)≤2*W := Nat.floor_le (by positivity)
  have wb : W≤(B:ℝ) := by linarith only [Nat.lt_floor_add_one (2*W),w1]
  have bp : 1≤B := by exact_mod_cast w1.trans wb
  have edge : 2*W≤(B+1:ℕ) ∧ ((B+1:ℕ):ℝ)≤3*W := by
    push_cast; exact ⟨(Nat.lt_floor_add_one _).le,by linarith⟩
  have ur : (U:ℝ)≤r^8 := Nat.floor_le (by positivity)
  have u1 : 1≤U := Nat.le_floor (by simpa using one_le_pow₀ r1 (n:=8))
  have qr : 2*X^1002<(Q:ℝ)+1 := Nat.lt_floor_add_one _
  have uq : U≤Q := Nat.le_floor (ur.trans ((pow_le_pow_right₀ r1 (by decide : 8≤100)).trans (by
    rw [rx]; linarith only [le_self_pow₀ x1 (by decide : 1002≠0),xp])))
  have ub : U*U≤B := by
    have uu := mul_le_mul ur ur (Nat.cast_nonneg U) (pow_nonneg rp.le 8)
    rw [←pow_add] at uu
    exact_mod_cast uu.trans ((pow_le_pow_right₀ r1 (by decide : 8+8≤100)).trans (rx.le.trans (xw.trans wb)))
  have kr : (K:ℝ)*r^32≤Real.sqrt W := (le_div_iff₀ (pow_pos rp _)).mp (Nat.floor_le (by positivity))
  have kb : K≤B := by
    have ksqrt : (K:ℝ)≤Real.sqrt W := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ r1)).trans kr
    exact_mod_cast ksqrt.trans ((Real.sqrt_le_self_iff.mpr (Or.inr w1)).trans wb)
  -- All proper prime powers are counted up to this common ceiling.
  let P := max 1 (B/(T+1))
  have p1 : 1≤P := le_max_left ..
  have pb : P≤B := max_le bp (Nat.div_le_self ..)
  have tmin : r^32≤(T:ℝ)+1 := by
    have pow32 : r^32=X^((32:ℝ)/100) := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
    rw [pow32]; exact (le_mul_of_one_le_right (by positivity) (le_max_left 1 (W/(N:ℝ)^2))).trans (Nat.lt_floor_add_one _).le
  have pcap : (P:ℝ)*r^32≤2*W := by
    rcases le_total (B/(T+1)) 1 with small|large
    · rw [show P=1 from max_eq_left small]; push_cast; rw [one_mul]
      exact ((pow_le_pow_right₀ r1 (by decide : 32≤100)).trans (rx.le.trans xw)).trans (by linarith)
    · rw [show P=B/(T+1) from max_eq_right large]
      have prod : ((B/(T+1):ℕ):ℝ)*((T:ℝ)+1)≤B := by exact_mod_cast Nat.div_mul_le_self B (T+1)
      exact (mul_le_mul_of_nonneg_left tmin (by positivity)).trans (prod.trans bval)
  have root : Real.sqrt P*r^16≤2*Real.sqrt W := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),sqw,←pow_mul]
    norm_num only [Nat.reduceMul, Nat.reducePow, show (2:ℝ)^2=4 by norm_num]
    linarith only [pcap,wp]
  -- The large-mark cutoff limits how many cofactor rows can occur.
  let M := B/(Q+1)
  have top : (M:ℝ)*X^1002≤W := by
    have cap : (M:ℝ)*((Q:ℝ)+1)≤B := by exact_mod_cast Nat.div_mul_le_self B (Q+1)
    have bound := mul_le_mul_of_nonneg_left qr.le (Nat.cast_nonneg M)
    linarith only [bound,cap,bval]
  have mn : M<N := by
    have lim : (M:ℝ)≤X^999 := le_of_mul_le_mul_right (show (M:ℝ)*X^1002≤X^999*X^1002 by
      rw [←pow_add]; exact top.trans wh) (pow_pos xp _)
    exact_mod_cast lim.trans_lt ((pow_lt_pow_right₀ (by linarith : 1<X) (by decide : 999<1000)).trans_eq nn)
  have sc : S.card≤M := (card_le_card sector).trans (by simp [M])
  have sw : Real.sqrt W≤X^1001 := (Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [←pow_mul]; exact wh.trans (pow_le_pow_right₀ x1 (by decide))⟩)
  have count : (S.card:ℝ)*r^100≤Real.sqrt W := by
    rw [rx]
    apply le_of_mul_le_mul_right _ (pow_pos xp 1001)
    calc
      _ = (S.card:ℝ)*X^1002 := by ring
      _ ≤ W := (mul_le_mul_of_nonneg_right (by exact_mod_cast sc) (by positivity)).trans top
      _ ≤ Real.sqrt W*X^1001 := by nlinarith only [mul_le_mul_of_nonneg_left sw sp.le,sqw]
  have small (a : ℝ) (ha : a≤r^16) : (S.card:ℝ)*a*r^16≤Real.sqrt W := calc
    _ ≤ (S.card:ℝ)*(r^16*r^16) := by rw [mul_assoc]; gcongr
    _ ≤ _ := by rw [←pow_add]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by decide)) (Nat.cast_nonneg _)).trans count
  have band : (U:ℝ)*K*r^16≤Real.sqrt W := calc
    _ ≤ (K:ℝ)*(r^8*r^16) := by rw [mul_comm (U:ℝ),mul_assoc]; gcongr
    _ ≤ _ := by rw [←pow_add]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by decide)) (Nat.cast_nonneg _)).trans kr
  have logB : Real.log B≤200200*r := by
    have bc : (B:ℝ)≤X^2002 := bval.trans ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring))
    have l := Real.log_le_log (by exact_mod_cast bp : 0<(B:ℝ)) bc
    rw [Real.log_pow] at l; push_cast at l
    have h := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/100)
    change Real.log X≤r/(1/100) at h; linarith
  obtain ⟨h,hh,prim,_,supp,unit⟩ := test
  have raw := long_product_row_variation (Nat.pos_of_ne_zero (NeZero.ne N)) B U Q K P u1 uq ub p1 pb kb W w1 edge S
    (fun q hq => by
      obtain ⟨lo,hi⟩ := mem_Ioc.mp (sector hq)
      exact ⟨(Nat.zero_le _).trans_lt lo,hi.trans_lt mn,(Nat.div_le_div_left lo (Nat.succ_pos T)).trans (le_max_right ..)⟩) u v hu hv g h hh prim supp unit
  -- Each cost is measured against the same physical normalization.
  let A := 2*Real.sqrt P + S.card*(U:ℝ) + S.card*(U:ℝ)^2 + U*(K:ℝ)
  have size : A*r^16≤7*Real.sqrt W := by
    have a := small _ (ur.trans (pow_le_pow_right₀ r1 (by decide : 8≤16)))
    have b := small _ ((pow_le_pow_left₀ (Nat.cast_nonneg U) ur 2).trans_eq (by rw [←pow_mul]))
    dsimp only [A]; linarith only [a,b,band,root]
  change _≤8*A*Real.log B at raw
  apply (div_le_div_iff₀ sp (pow_pos rp _)).mpr
  calc
    _ ≤ (8*A*(200200*r))*r^15 := mul_le_mul_of_nonneg_right
      (raw.trans (mul_le_mul_of_nonneg_left logB (by dsimp [A]; positivity))) (by positivity)
    _ = 1601600*(A*r^16) := by ring
    _ ≤ _ := by linarith only [size,sp]

#print axioms critical_long_product_variation

/-- The cofactor restrictions depend only on the row once the ordinary prime exceeds Q. -/
@[expose] noncomputable def longProductCofactors (N Q Z T a : ℕ) (W : ℝ) : Finset ℕ :=
  (Ioc T (⌊2*W⌋₊/(Q+1))).filter (fun t =>
    t∈range (criticalGridEnd N Q 1 W) ∧ t.Coprime (primorial Z) ∧ ¬a∣t)

private lemma prime_row_coordinates {N : ℕ} [NeZero N] (Q Z T a : ℕ) (W : ℝ)
    (zq : Z≤Q) (u : ZMod N) (hu : IsUnit u) (g : ℝ → ℂ) :
    markTwistedSum (survivingPairs Q Z a T W u) T W 1 (0:ZMod N) g =
      ∑ t∈longProductCofactors N Q Z T a W, cofactorMu T t *
        testedCofactorSum ⌊2*W⌋₊ W {t} u g (fun p => if Q<p then ordinaryMark p else 0) := by
  let B := ⌊2*W⌋₊
  let S := longProductCofactors N Q Z T a W
  let E := survivingPairs Q Z a T W u
  let F t := (classFactors 0 B t u).filter (fun p => Q<p ∧ p.Prime)
  have char (p t : ℕ) : (p,t)∈E ↔ t∈S ∧ p∈F t := by
    constructor
    · intro hx
      obtain ⟨hx,base⟩ := mem_filter.mp hx
      obtain ⟨rect,dt,rough,eq,cap⟩ := mem_filter.mp hx
      obtain ⟨hp,grid⟩ := mem_product.mp rect
      obtain ⟨cut,pr,_⟩ := mem_filter.mp hp
      have qt := (mem_Ioc.mp cut).1
      have tt : T<t := by exact_mod_cast dt
      have tp := (Nat.zero_le _).trans_lt tt
      have pt := pr.one_lt.trans_le (Nat.le_mul_of_pos_right _ tp)
      have cop := Nat.coprime_mul_iff_left.mp ((rough_primorial_iff (p*t) Z pt).mpr rough)
      have up : t≤B/(Q+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
        (by simpa [Nat.mul_comm] using (Nat.mul_le_mul_right t qt).trans cap)
      exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨tt,up⟩,grid,cop.2,base⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by simpa using pr.pos,(Nat.le_div_iff_mul_le tp).mpr cap⟩,
          by simpa [mul_comm] using eq⟩,qt,pr⟩⟩
    · rintro ⟨ht,hp⟩
      obtain ⟨ht,grid,cop,base⟩ := mem_filter.mp ht
      obtain ⟨hp,cut,pr⟩ := mem_filter.mp hp
      obtain ⟨bounds,eq⟩ := mem_filter.mp hp
      have tt := (mem_Ioc.mp ht).1
      have tp := (Nat.zero_le _).trans_lt tt
      have cap := (Nat.le_div_iff_mul_le tp).mp (mem_Ioc.mp bounds).2
      have pt := pr.one_lt.trans_le (Nat.le_mul_of_pos_right _ tp)
      have pc := pr.coprime_iff_not_dvd.mpr (fun dv => (zq.trans_lt cut).not_ge (pr.dvd_primorial_iff.mp dv))
      have pn : p.Coprime N := (ZMod.isUnit_iff_coprime p N).mp (isUnit_of_mul_isUnit_right (eq ▸ hu))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨cut,(Nat.le_mul_of_pos_right _ tp).trans cap⟩,pr,pn⟩,grid⟩,
        by exact_mod_cast tt,(rough_primorial_iff (p*t) Z pt).mp (Nat.coprime_mul_iff_left.mpr ⟨pc,cop⟩),
        by simpa [mul_comm] using eq,cap⟩,base⟩
  have group : (∑ t∈S, ∑ x∈E.filter (fun x => x.2=t), markedPairWeight T W g x) =
      ∑ x∈E, markedPairWeight T W g x := sum_fiberwise_of_maps_to (fun x hx => ((char x.1 x.2).mp hx).1) _
  simp only [markTwistedSum,mul_zero,AddChar.map_zero_eq_one,mul_one]
  change (∑ x∈E, _) = _
  rw [←group]
  apply sum_congr rfl; intro t ht
  have coord : (∑ x∈E.filter (fun x => x.2=t), markedPairWeight T W g x) =
      ∑ p∈F t, markedPairWeight T W g (p,t) := by
    refine sum_bij' (fun x _ => x.1) (fun p _ => (p,t)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨p,s⟩ hx; obtain ⟨h,e⟩ := mem_filter.mp hx
      change s=t at e; subst s; exact ((char p t).mp h).2
    · intro p hp; exact mem_filter.mpr ⟨(char p t).mpr ⟨ht,hp⟩,rfl⟩
    · rintro ⟨p,s⟩ hx; exact Prod.ext rfl (mem_filter.mp hx).2.symm
    · intros; rfl
    · rintro ⟨p,s⟩ hx; obtain ⟨_,e⟩ := mem_filter.mp hx; change s=t at e; subst s; rfl
  rw [coord]
  simp only [testedCofactorSum,sum_singleton,mul_sum,F,sum_filter]
  apply sum_congr rfl; intro p _
  by_cases cut : Q<p <;> by_cases pr : p.Prime <;> simp [cut,pr,ordinaryMark,markedPairWeight,mul_comm,mul_left_comm]

/-- Signed all-integer long-product packet at the physical locations t*m/W. -/
@[expose] noncomputable def longProductPacket {N : ℕ} (Q Z T U K : ℕ) (W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (a : ℕ → ℕ) (g : ℝ → ℂ) : ℂ :=
  let row t z := testedCofactorSum ⌊2*W⌋₊ W {t} z g
    (fun m => if Q<m then longProductMark U K t m else 0)
  ∑ n∈I,c n*∑ t∈longProductCofactors N Q Z T (a n) W, cofactorMu T t*(row t (u n)-row t (v n))

private lemma long_test_sub {N : ℕ} (B U Q K t : ℕ) (W : ℝ) (z : ZMod N) (g : ℝ → ℂ) :
    testedCofactorSum B W {t} z g (fun p => if Q<p then ordinaryMark p else 0) -
      testedCofactorSum B W {t} z g (fun m => if Q<m then longProductMark U K t m else 0) =
      testedLongProductError B U Q K W {t} z g := by
  simp only [testedLongProductError,testedCofactorSum,sum_singleton,←sum_sub_distrib]
  apply sum_congr rfl; intro m _
  by_cases cut : Q<m <;> simp [cut,mul_sub]

private lemma zero_long_product_error :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let T := heightCofactorCutoff N W
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let U := ⌊r^8⌋₊
    let K := ⌊Real.sqrt W/r^32⌋₊
    2≤X → 2≤r → X^1999≤W → W≤X^2001 →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (a : ℕ → ℕ),
    (∑ n∈I, ‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n)) →
    ∀ g, packetEnergyTest g →
    ‖twistedPacketSum Q Z T W I c u v a (fun _ => 1) 0 g -
      longProductPacket Q Z T U K W I c u v a g‖/Real.sqrt W≤C/r^13 := by
  obtain ⟨L,lp,tau⟩ := partner_divisor_count 3
  refine ⟨12000000*L,by positivity,?_⟩
  intro N inst W X r T Q Z U K x2 r2 wl wh I c u v a coeff units g test
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have rp : 0<r := by linarith
  have wp := (pow_pos xp _).trans_le wl
  have sp := Real.sqrt_pos.mpr wp
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have nn : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have nq : N≤Q := Nat.le_floor (by rw [←nn]; linarith only [pow_le_pow_right₀ x1 (by decide : 1000≤1002),pow_nonneg xp.le 1002])
  have zq : Z≤Q := (show Z≤N from by
    apply Nat.floor_le_of_le; exact (div_le_self (Real.log_natCast_nonneg _) (by norm_num)).trans (by linarith [Real.log_le_sub_one_of_pos np])).trans nq
  let B := ⌊2*W⌋₊
  let S n := longProductCofactors N Q Z T (a n) W
  let E t (z : ZMod N) := testedLongProductError B U Q K W {t} z g
  let er n := ∑ t∈S n, cofactorMu T t*(E t (u n)-E t (v n))
  have mu (n t : ℕ) (ht : t∈S n) : ‖cofactorMu T t‖≤L*r := by
    have bounds := mem_Ioc.mp (mem_filter.mp ht).1
    have tp := (Nat.zero_le _).trans_lt bounds.1
    exact (cofactor_mu_divisors T tp).trans (tau N t tp
      (bounds.2.trans ((Nat.div_le_self ..).trans (critical_product_cap wp wh x2))))
  have normrow n (hn : n∈I) : ‖er n‖≤L*r*((12000000/r^15)*Real.sqrt W) := by
    have variation := critical_long_product_variation W x2 r2 wl wh (S n) (filter_subset ..) (u n) (v n) (units n hn).1 (units n hn).2 g test
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ t∈S n,(L*r)*‖E t (u n)-E t (v n)‖ := sum_le_sum (fun t ht => by rw [norm_mul]; gcongr; exact mu n t ht)
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left ((div_le_iff₀ sp).mp variation) (by positivity)
  have eq : twistedPacketSum Q Z T W I c u v a (fun _ => 1) 0 g -
      longProductPacket Q Z T U K W I c u v a g = ∑ n∈I,c n*er n := by
    simp only [twistedPacketSum,longProductPacket,←sum_sub_distrib,←mul_sub]
    apply sum_congr rfl; intro n hn; congr 1
    rw [prime_row_coordinates Q Z T (a n) W zq _ (units n hn).1,prime_row_coordinates Q Z T (a n) W zq _ (units n hn).2]
    simp only [er,S,←sum_sub_distrib,←mul_sub]
    apply sum_congr rfl; intro t _; congr 1
    rw [sub_sub_sub_comm,long_test_sub,long_test_sub]
  rw [eq]
  apply (div_le_iff₀ sp).mpr
  calc
    _ ≤ ∑ n∈I, ‖c n‖*(L*r*((12000000/r^15)*Real.sqrt W)) := (norm_sum_le ..).trans (sum_le_sum (fun n hn => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (normrow n hn) (norm_nonneg _)))
    _ ≤ r*(L*r*((12000000/r^15)*Real.sqrt W)) := by rw [←sum_mul]; gcongr
    _ = _ := by field_simp

/-- The original critical norms at zero twist can be replaced at all heights
by complementary Vaughan products, retaining an absolute power saving after
independent energy suprema and the sum over heights. -/
theorem mixed_long_product_norm :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ)
      (u v : ℕ → ℕ → ZMod N) (a : ℕ → ℕ → ℕ),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤r ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n) ∧ (a j n).Prime ∧ a j n≤Y) →
    let G j := longProductPacket Q Z (heightCofactorCutoff N (W j)) ⌊r^8⌋₊
      ⌊Real.sqrt (W j)/r^32⌋₊ (W j) (I j) (c j) (u j) (v j) (a j)
    (∑ j∈J,|signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=‖G j g‖/Real.sqrt (W j)}|)≤C/r^12 := by
  obtain ⟨K,kp,cutoff⟩ := critical_filtered_cutoff_comparison
  obtain ⟨L,lp,model⟩ := zero_long_product_error
  refine ⟨1000001*(K+L),by positivity,?_⟩
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have xt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp nt
  have rt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/100)).comp xt
  filter_upwards [critical_window_sizes,rt.eventually_ge_atTop 2] with N sizes r2
  intro inst X r Q Z Y W even J D I c u v a data items G
  obtain ⟨x2,yc,count⟩ := @sizes inst
  change (Y:ℝ)≤r at yc
  change 2≤r at r2
  have r1 : 1≤r := by linarith
  have rp : 0<r := by linarith
  have heights := count J (fun j hj => (data j hj).2.1)
  change (J.card:ℝ)≤1000001*r at heights
  calc
    _ ≤ ∑ _j∈J,(K+L)/r^13 := by
      apply sum_le_sum; intro j hj
      obtain ⟨wl,wh,d1,dr,sub⟩ := data j hj
      have len := card_le_card sub
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at len
      have coeff : (∑ n∈I j, ‖c j n‖)≤r := calc
        _ ≤ ∑ _n∈I j,(1:ℝ) := sum_le_sum (fun n hn => (items j hj n hn).1)
        _ = ((I j).card:ℝ) := by simp
        _ ≤ (Y:ℝ) := by exact_mod_cast len
        _ ≤ r := yc
      let T := heightCofactorCutoff N (W j)
      have rt' : r≤(T:ℝ) := (critical_scales x2 r2 wl wh).1
      have xp : 0<X := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) x2
      have wp := (pow_pos xp _).trans_le wl
      let F := rawPacket Q Z (D j) (W j) (I j) (c j) (u j) (v j)
      let H := twistedPacketSum Q Z T (W j) (I j) (c j) (u j) (v j) (a j) (fun _ => 1) (0:ZMod N)
      let M (z : ZMod N) := ((markedTailPairs Q Z (D j) (W j) z).card:ℝ)*(2*D j*Real.log ⌊2*W j⌋₊)
      apply test_sup_distance (fun g => ‖F g‖/Real.sqrt (W j)) (fun g => ‖G j g‖/Real.sqrt (W j))
        (M:=(∑ n∈I j,‖c j n‖*(M (u j n)+M (v j n)))/Real.sqrt (W j))
      · intro g test
        have e := cutoff N (D j) T (W j) even x2 r2 wl wh d1 (dr.trans rt') (r1.trans rt') le_rfl
          (I j) (c j) (u j) (v j) (a j) coeff (fun n hn => ⟨(items j hj n hn).2.1,
            (items j hj n hn).2.2.1,(items j hj n hn).2.2.2.1,(by exact_mod_cast (items j hj n hn).2.2.2.2 : (a j n:ℝ)≤Y).trans yc⟩) g test
        rw [←zero_twist_sum (by linarith : 0≤(T:ℝ)) (critical_tail_cutoff x2 wp wh) (I j) (c j) (u j) (v j) (a j) (fun _ => 1) g] at e
        have m := model N (W j) x2 r2 wl wh (I j) (c j) (u j) (v j) (a j) coeff
          (fun n hn => ⟨(items j hj n hn).2.1,(items j hj n hn).2.2.1⟩) g test
        rw [←sub_div,abs_div,abs_of_pos (Real.sqrt_pos.mpr wp)]
        calc
          _ ≤ (‖F g-H g‖+‖H g-G j g‖)/Real.sqrt (W j) := div_le_div_of_nonneg_right
            ((abs_norm_sub_norm_le ..).trans (by simpa only [dist_eq_norm] using dist_triangle (F g) (H g) (G j g))) (Real.sqrt_nonneg _)
          _ ≤ K/r^15+L/r^13 := by rw [add_div]; exact add_le_add e m
          _ ≤ _ := by
            rw [add_div]; exact add_le_add (div_le_div_of_nonneg_left kp.le (pow_pos rp 13)
              (pow_le_pow_right₀ r1 (by decide : 13≤15))) le_rfl
      · exact signed_test_mass Q Z (D j) (W j) wp (by linarith) (I j) (c j) (u j) (v j)
    _ ≤ (1000001*r)*((K+L)/r^13) := by rw [sum_const,nsmul_eq_mul]; gcongr
    _ = _ := by field_simp

#print axioms mixed_long_product_norm

end HypothesisS
