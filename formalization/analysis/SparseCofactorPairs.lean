module
public import ConditionalCofactor

/-! Height-dependent cofactor cutoff on one side of the critical pair form. -/
public section
open Finset ArithmeticFunction Filter MeasureTheory
open scoped ArithmeticFunction.Moebius ComplexConjugate Classical
namespace HypothesisS

@[expose] noncomputable def heightCofactorCutoff (N : ℕ) (W : ℝ) : ℕ :=
  ⌊((N:ℝ)^((1:ℝ)/1000))^((32:ℝ)/100)*max 1 (W/(N:ℝ)^2)⌋₊

lemma critical_scales {N : ℕ} [NeZero N] {W : ℝ} :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let T := heightCofactorCutoff N W
    2≤X → 2≤r → X^1999≤W → W≤X^2001 →
      r≤(T:ℝ) ∧ (T:ℝ)≤r^132 ∧
      (T:ℝ)*(X^((2:ℝ)/100)*(X^999/Real.sqrt W))≤1/r^16 ∧
      W/((N:ℝ)^2*T)≤4/r^32 := by
  intro X r T x2 r2 wl wh
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have xp : 0<X := by linarith
  have rp : 0<r := by linarith
  have wp := (pow_pos xp _).trans_le wl
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  obtain ⟨tp,cap,sm,lg⟩ := adaptive_roughness_level X W N x2 scale wl wh
  change 0<T at tp
  change (T:ℝ)≤_ at cap
  change (T:ℝ)*_≤_ at sm
  change Real.sqrt W/N*r/Real.sqrt T≤_ at lg
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  have pw (e : ℕ) : r^e=X^((e:ℝ)/100) := by
    dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; congr 1; ring
  have negpow (e : ℕ) : X^(-((e:ℝ)/100))=1/r^e := by rw [Real.rpow_neg xp.le,←pw,one_div]
  have u : r^32≤X^((32:ℝ)/100)*max 1 (W/(N:ℝ)^2) := by
    rw [pw]; norm_num; exact le_mul_of_one_le_right (by positivity) (le_max_left ..)
  have big : r+1≤r^32 := (by nlinarith only [r2] : r+1≤r^2).trans (pow_le_pow_right₀ (by linarith) (by decide))
  have floor := Nat.lt_floor_add_one (X^((32:ℝ)/100)*max 1 (W/(N:ℝ)^2))
  change _ < (T:ℝ)+1 at floor
  refine ⟨by linarith,by simpa only [pw,Nat.cast_ofNat] using cap,?_,?_⟩
  · rw [←negpow]; simpa only [Nat.cast_ofNat,neg_div] using sm
  · have pow15 : X^((-15:ℝ)/100)=1/r^15 := by convert negpow 15 using 2; norm_num
    rw [pow15] at lg
    have sqb := pow_le_pow_left₀ (by positivity : 0≤Real.sqrt W/N*r/Real.sqrt T) lg 2
    rw [div_pow,mul_pow,div_pow,Real.sq_sqrt wp.le,Real.sq_sqrt tr.le] at sqb
    calc
      _ = (W/(N:ℝ)^2*r^2/T)/r^2 := by field_simp
      _ ≤ (2*(1/r^15))^2/r^2 := div_le_div_of_nonneg_right sqb (sq_nonneg _)
      _ = _ := by field_simp; norm_num

#print axioms critical_scales

/-- Single-label error for changing to the height cutoff, with or without
a prescribed prime base excluded. The estimates compare to the cutoff-one row. -/
private lemma height_row_comparison :
    ∃ K : ℝ, 0<K ∧ ∀ (N b : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → 2≤r → X^1999≤W → W≤X^2001 → 1≤D → D≤heightCofactorCutoff N W →
    1<b → (b:ℝ)≤r → ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ g, packetEnergyTest g →
    let F (d : ℝ) := signedMarkedBand Q B Z d W u g-signedMarkedBand Q B Z d W v g
    let R := sharedPrimeTail Q Z b D W u g-sharedPrimeTail Q Z b D W v g
    ‖F D-F 1‖/Real.sqrt W≤K/r^16 ∧ ‖R‖/Real.sqrt W≤K/r^16 := by
  obtain ⟨K,kp,row⟩ := critical_shared_prime_at_height
  refine ⟨K,kp,?_⟩
  intro N b inst D W X r Q Z B even x2 r2 wl wh d1 dt bp br u v hu hv g test F R
  let T := heightCofactorCutoff N W
  let M := X^((2:ℝ)/100)*(X^999/Real.sqrt W)
  obtain ⟨_,tc,tm,_⟩ := critical_scales x2 r2 wl wh
  change (T:ℝ)≤r^132 at tc
  change (T:ℝ)*M≤1/r^16 at tm
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have r1 : 1≤r := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have zq : Z≤Q := by
    apply Nat.floor_mono
    calc
      Real.log N/400000 ≤ (N:ℝ) := by linarith only [Real.log_le_sub_one_of_pos np,np]
      _ = X^1000 := scale.symm
      _ ≤ 2*X^1002 := by linarith only [pow_le_pow_right₀ x1 (by decide : 1000≤1002),pow_nonneg xp.le 1002]
  let H (a : ℕ) := sharedPrimeTail Q Z a 1 W u g-sharedPrimeTail Q Z a 1 W v g
  let S := Icc 1 ⌊D⌋₊
  have bd (d) (hd : d∈S) : (d:ℝ)≤r^132 :=
    (by exact_mod_cast (mem_Icc.mp hd).2 : (d:ℝ)≤⌊D⌋₊).trans ((Nat.floor_le (by linarith : 0≤D)).trans (dt.trans tc))
  have exp198 : r^198=X^((198:ℝ)/100) := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
  obtain ⟨h,hh,prim,left,right,energy⟩ := test
  have one (a d : ℕ) (ap : 1<a) (ac : (a:ℝ)≤r^198) : ‖(μ d:ℂ)*H a‖/Real.sqrt W≤K*M := by
    have e := row N a W 1 even x2 wl wh le_rfl r1 ap (ac.trans_eq exp198) u v hu hv g h hh prim left right energy
    have mu : ‖(μ d:ℂ)‖≤1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d)
    rw [norm_mul,mul_div_assoc]; exact (mul_le_mul_of_nonneg_right mu (by positivity)).trans ((one_mul _).le.trans e)
  have budget (E : Finset ℕ) (sub : E⊆S) (f : ℕ → ℂ) (e : ∀ d∈E, ‖f d‖/Real.sqrt W≤K*M) :
      ‖∑ d∈E,f d‖/Real.sqrt W≤K/r^16 := by
    have count : (E.card:ℝ)≤T := (by exact_mod_cast (card_le_card sub).trans_eq (by simp [S]) : (E.card:ℝ)≤⌊D⌋₊).trans
      ((Nat.floor_le (by linarith : 0≤D)).trans dt)
    calc
      _ ≤ (∑ d∈E,‖f d‖)/Real.sqrt W := div_le_div_of_nonneg_right (norm_sum_le ..) (Real.sqrt_nonneg _)
      _ ≤ ∑ _d∈E,K*M := by rw [sum_div]; exact sum_le_sum e
      _ ≤ (T:ℝ)*(K*M) := by simp only [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right count (by dsimp only [M]; positivity)
      _ = K*((T:ℝ)*M) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left tm kp.le).trans_eq (by ring)
  constructor
  · have expand := congrArg₂ (·-·) (signed_band_divisor_expansion u g zq d1 (W:=W)) (signed_band_divisor_expansion v g zq d1 (W:=W))
    simp only [←sum_sub_distrib,←mul_sub] at expand
    change F D=∑ d∈S,(μ d:ℂ)*H d at expand
    have mem : 1∈S := mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by exact_mod_cast d1)⟩
    have main : (μ 1:ℂ)*H 1=F 1 := by simp [H,F,sharedPrimeTail,signedMarkedBand,B]
    rw [expand,←sum_erase_add S _ mem,main,add_sub_cancel_right]
    apply budget _ (erase_subset _ _) _
    intro d hd
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    exact one _ _ (by have := (mem_Icc.mp mem).1; omega) ((bd _ mem).trans (pow_le_pow_right₀ r1 (by decide)))
  · have expand := congrArg₂ (·-·) (shared_cutoff_divisors (a:=b) u g zq d1 (W:=W)) (shared_cutoff_divisors (a:=b) v g zq d1 (W:=W))
    simp only [←sum_sub_distrib,←mul_sub] at expand
    change R=∑ d∈S,(μ d:ℂ)*H (b.lcm d) at expand
    rw [expand]; apply budget S (Subset.rfl) _
    intro d hd
    have dp := (mem_Icc.mp hd).1
    have lp := Nat.lcm_pos (by omega : 0<b) dp
    refine one _ _ (bp.trans_le (Nat.le_of_dvd lp (Nat.dvd_lcm_left ..))) ?_
    calc
        ((b.lcm d:ℕ):ℝ) ≤ (b:ℝ)*d := by exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos (by omega : 0<b) dp) (Nat.lcm_dvd (dvd_mul_right b d) (dvd_mul_left d b)))
        _ ≤ r*r^132 := mul_le_mul br (bd d hd) (Nat.cast_nonneg _) (by linarith)
        _ = r^133 := by ring
        _ ≤ _ := pow_le_pow_right₀ r1 (by decide)

/-- Absolute mass before combining the records at one cofactor or subtracting
the two unit classes. Prime-base exclusions can only lower this mass. -/
@[expose] noncomputable def cofactorRecordMass {N : ℕ} (Q Z : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (u v : ℕ → ZMod N) (g : ℝ → ℂ) (t : ℕ) : ℝ :=
  let f (z : ZMod N) := ∑ x∈(markedTailPairs Q Z D W z).filter (fun x => x.2=t), ‖markedPairWeight D W g x‖
  ∑ n∈I, ‖c n‖*(f (u n)+f (v n))

private lemma filtered_le_record_mass {N : ℕ} (Q Z : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b : ℕ → ℕ) (g : ℝ → ℂ) (t : ℕ) :
    ‖baseFilteredCofactor Q Z D W I c u v b g t‖≤cofactorRecordMass Q Z D W I c u v g t := by
  apply (norm_sum_le ..).trans; apply sum_le_sum; intro n _
  rw [norm_mul]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  split_ifs
  · rw [norm_zero]; positivity
  · simp only [testedCofactor,sum_singleton,one_mul]
    exact (norm_sub_le ..).trans (add_le_add (norm_sum_le ..) (norm_sum_le ..))

lemma cofactor_mu_divisors (D : ℝ) {t : ℕ} (tp : 0<t) :
    ‖cofactorMu D t‖≤(t.divisors.card:ℝ) := by
  let S := (Icc 1 ⌊D⌋₊).filter (fun k => k∣t)
  have sub : S⊆t.divisors := fun k hk => Nat.mem_divisors.mpr ⟨(mem_filter.mp hk).2,tp.ne'⟩
  calc
    _ ≤ ∑ d∈S, ‖(μ d:ℂ)‖ := norm_sum_le ..
    _ ≤ ∑ _d∈S,(1:ℝ) := sum_le_sum (fun d _ => by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d))
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast card_le_card sub

#print axioms cofactor_mu_divisors

/-- Total record mass and the largest single cofactor mass after a real cutoff.
The divisor bound for the truncated Möbius sum makes the constant independent of D. -/
lemma bounded_cofactor_mass :
    ∃ K : ℝ, 0<K ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    2≤X → X^1999≤W → W≤X^2001 → 1≤D →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n)) → ∀ g : ℝ → ℂ, (∀ x, 0≤x → ‖g x‖≤2) →
    let A := cofactorRecordMass Q Z D W I c u v g
    (∑ t∈Icc 1 B,A t)≤K*r^3*W/N ∧ ∀ t, A t≤K*r^3*W/(N*D) := by
  obtain ⟨L,lp,tau⟩ := partner_divisor_count 3
  let K := 8*(2*L*200200)
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro N inst D W X r Q Z B x2 wl wh d1 I c u v coeff units g test A
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have dp : 0<D := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have wp := (pow_pos xp _).trans_le wl
  have large := critical_tail_cutoff x2 wp wh
  have nval : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have nq : N≤Q := Nat.le_floor (by rw [←nval]; linarith only [pow_le_pow_right₀ x1 (by decide : 1000≤1002),pow_nonneg xp.le 1002])
  have bc : (B:ℝ)≤X^2002 := (Nat.floor_le (by positivity : 0≤2*W)).trans
    ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring))
  have bp : 1≤B := Nat.le_floor (by push_cast; linarith only [wl,one_le_pow₀ x1 (n:=1999)])
  have logs : Real.log B≤200200*r := by
    have le := Real.log_le_log (by exact_mod_cast bp : 0<(B:ℝ)) bc
    rw [Real.log_pow] at le; push_cast at le
    have lr := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/100)
    change Real.log X≤r/(1/100) at lr; linarith
  let E (z : ZMod N) := markedTailPairs Q Z D W z
  let w := markedPairWeight D W g
  let G := 2*L*200200*r^2
  let U := 4*G*W/N
  have gp : 0<G := by dsimp only [G]; positivity
  have up : 0≤U := by dsimp only [U]; positivity
  have bt (z) (x) (hx : x∈E z) : 0<x.2 ∧ x.2≤B := by
    obtain ⟨_,pr,tp,_,_,cap⟩ := marked_pair_properties dp.le large x hx
    exact ⟨tp,(Nat.le_mul_of_pos_left _ pr.pos).trans cap⟩
  have weight (z) (x) (hx : x∈E z) : ‖w x‖≤G := by
    obtain ⟨_,pr,_,_,_,cap⟩ := marked_pair_properties dp.le large x hx
    obtain ⟨tp,tb⟩ := bt z x hx
    have pm : (x.1:ℝ)≤B := by exact_mod_cast (Nat.le_mul_of_pos_right _ tp).trans cap
    have pp : 0<(x.1:ℝ) := by exact_mod_cast pr.pos
    have logp := (Real.log_le_log pp pm).trans logs
    have wt := (cofactor_mu_divisors D tp).trans (tau N x.2 tp (tb.trans (critical_product_cap wp wh x2)))
    have gg := test ((x.1:ℝ)*x.2/W) (by positivity)
    change ‖markedPairWeight D W g x‖≤G
    rw [markedPairWeight,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pr.pos))]
    exact (mul_le_mul logp (mul_le_mul wt gg (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq (by dsimp only [G,r,X]; ring)
  have row (z) (hz : IsUnit z) (S : Finset (ℕ × ℕ)) (sub : S⊆E z) (d : ℕ) (pos : 0<d)
      (divs : ∀ x∈S,d∣x.2) : (∑ x∈S,‖w x‖)≤U/d := by
    by_cases ne : S.Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨qp,_,tp,_,_,cap⟩ := marked_pair_properties dp.le large x (sub hx)
      have db := (Nat.mul_le_mul (nq.trans qp.le) (Nat.le_of_dvd tp (divs x hx))).trans cap
      have dr : 0<(d:ℝ) := by exact_mod_cast pos
      have one : (1:ℝ)≤B/((N:ℝ)*d) := (one_le_div (mul_pos np dr)).mpr (by exact_mod_cast db)
      have count := power_row_card z hz dp.le pos large S sub divs
      change (S.card:ℝ)≤(B:ℝ)/(N*d)+1 at count
      calc
        _ ≤ ∑ _x∈S,G := sum_le_sum (fun x hx => weight z x (sub hx))
        _ = (S.card:ℝ)*G := by simp [nsmul_eq_mul]
        _ ≤ (2*((B:ℝ)/(N*d)))*G := mul_le_mul_of_nonneg_right (by linarith) gp.le
        _ ≤ (2*((2*W)/(N*d)))*G := by gcongr; exact Nat.floor_le (by positivity)
        _ = _ := by dsimp only [U]; ring
    · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]; positivity
  let M (z : ZMod N) t := ∑ x∈(E z).filter (fun x => x.2=t), ‖w x‖
  have total (z) (hz : IsUnit z) : (∑ t∈Icc 1 B,M z t)≤U := by
    have eq : (∑ t∈Icc 1 B,M z t)=∑ x∈E z,‖w x‖ := sum_fiberwise_of_maps_to (fun x hx => mem_Icc.mpr (bt z x hx)) _
    rw [eq]; simpa using row z hz (E z) (Subset.rfl) 1 one_pos (fun _ _ => one_dvd _)
  have single (z) (hz : IsUnit z) (t : ℕ) : M z t≤U/D := by
    by_cases hit : ((E z).filter (fun x => x.2=t)).Nonempty
    · obtain ⟨x,hx⟩ := hit
      obtain ⟨mem,eq⟩ := mem_filter.mp hx
      have lt : D<(t:ℝ) := eq ▸ (mem_filter.mp mem).2.1
      have tp : 0<t := eq ▸ (bt z x mem).1
      exact (row z hz ((E z).filter (fun x => x.2=t)) (filter_subset ..) t tp (fun y hy => by rw [(mem_filter.mp hy).2])).trans
        (div_le_div_of_nonneg_left up dp lt.le)
    · change (∑ x∈(E z).filter _,_)≤_; rw [not_nonempty_iff_eq_empty.mp hit,sum_empty]; positivity
  change (∑ t∈Icc 1 B,∑ n∈I,‖c n‖*(M (u n) t+M (v n) t))≤_ ∧
    ∀ t, (∑ n∈I,‖c n‖*(M (u n) t+M (v n) t))≤_
  constructor
  · rw [sum_comm]; simp_rw [←mul_sum,sum_add_distrib]
    calc
      _ ≤ ∑ n∈I,‖c n‖*(U+U) := sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
        (add_le_add (total _ (units n hn).1) (total _ (units n hn).2)) (norm_nonneg _))
      _ ≤ r*(U+U) := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = _ := by dsimp only [U,G,K]; ring
  · intro t
    calc
      _ ≤ ∑ n∈I,‖c n‖*(U/D+U/D) := sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
        (add_le_add (single _ (units n hn).1 t) (single _ (units n hn).2 t)) (norm_nonneg _))
      _ ≤ r*(U/D+U/D) := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = _ := by dsimp only [U,G,K]; ring

#print axioms bounded_cofactor_mass

private lemma fiber_mass_bounds :
    ∃ K : ℝ, 0<K ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    2≤X → X^1999≤W → W≤X^2001 → 1≤D →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n)) → ∀ g, packetEnergyTest g →
    let A := cofactorRecordMass Q Z D W I c u v g
    (∑ t∈Icc 1 B,A t)≤K*r^3*W/N ∧ ∀ t, A t≤K*r^3*W/(N*D) := by
  obtain ⟨K,kp,mass⟩ := bounded_cofactor_mass
  refine ⟨K,kp,?_⟩
  intro N inst D W X r Q Z B x2 wl wh d1 I c u v coeff units g test A
  obtain ⟨h,hh,prim,_,right,energy⟩ := test
  exact mass N D W x2 wl wh d1 I c u v coeff units g (energy_test_bound g h hh prim right energy)

/-- Any left cofactor may select up to 3 r^8 right cofactors, with no column
degree condition. The sum of absolute record masses is small at every height. -/
theorem sparse_cofactor_record_mass :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    let T := heightCofactorCutoff N W
    2≤X → 2≤r → X^1999≤W → W≤X^2001 →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (E : ℕ → Finset ℕ),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n)) →
    (∀ t∈Icc 1 B, ((E t).card:ℝ)≤3*r^8) → ∀ g, packetEnergyTest g →
    let A := cofactorRecordMass Q Z r W I c u v g
    let V := cofactorRecordMass Q Z T W I c u v g
    (∑ t∈Icc 1 B, A t * ∑ s∈E t,V s)/W≤C/r^18 := by
  obtain ⟨K,kp,est⟩ := fiber_mass_bounds
  refine ⟨12*K^2,by positivity,?_⟩
  intro N inst W X r Q Z B T x2 r2 wl wh I c u v E coeff units count g test A V
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have xp : 0<X := by linarith
  have rp : 0<r := by linarith
  have wp := (pow_pos xp _).trans_le wl
  obtain ⟨rt,_,_,ratio⟩ := critical_scales x2 r2 wl wh
  change r≤(T:ℝ) at rt
  change W/((N:ℝ)^2*T)≤4/r^32 at ratio
  have tp : 0<(T:ℝ) := by linarith
  let M := K*r^3*W/(N*T)
  have mp : 0≤M := by dsimp only [M]; positivity
  have total := (est N r W x2 wl wh (by linarith) I c u v coeff units g test).1
  have each : ∀ s,V s≤M := (est N T W x2 wl wh (by linarith) I c u v coeff units g test).2
  have pos (t) : 0≤A t := by dsimp only [A,cofactorRecordMass]; positivity
  have per (t) (ht : t∈Icc 1 B) : (∑ s∈E t,V s)≤3*r^8*M := calc
    _ ≤ ∑ _s∈E t,M := sum_le_sum (fun s _ => each s)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (count t ht) mp
  calc
    _ ≤ (∑ t∈Icc 1 B,A t*(3*r^8*M))/W := by
      apply div_le_div_of_nonneg_right _ wp.le; exact sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (per t ht) (pos t))
    _ ≤ (K*r^3*W/N)*(3*r^8*M)/W := by rw [←sum_mul]; gcongr
    _ = (3*K^2*r^14)*(W/((N:ℝ)^2*T)) := by dsimp only [M]; field_simp
    _ ≤ (3*K^2*r^14)*(4/r^32) := mul_le_mul_of_nonneg_left ratio (by positivity)
    _ = _ := by field_simp; norm_num

#print axioms sparse_cofactor_record_mass

/-- The cofactor window at distance at most floor(r^8), clipped at the endpoints. -/
@[expose] def cofactorNeighbors (B H t : ℕ) := Icc (max 1 (t-H)) (min B (t+H))

lemma cofactor_neighbors_card (B H t : ℕ) :
    (cofactorNeighbors B H t).card≤2*H+1 ∧
    ∀ s, s∈cofactorNeighbors B H t ↔ s∈Icc 1 B ∧ t≤s+H ∧ s≤t+H := by
  constructor
  · simp only [cofactorNeighbors,Nat.card_Icc]; omega
  · intro s; simp only [cofactorNeighbors,mem_Icc]; omega

#print axioms cofactor_neighbors_card

@[expose] noncomputable def rawPacket {N : ℕ} (Q Z : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (u v : ℕ → ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ n∈I,c n*(signedMarkedBand Q ⌊2*W⌋₊ Z D W (u n) g-signedMarkedBand Q ⌊2*W⌋₊ Z D W (v n) g)

private lemma filtered_total {N Q Z : ℕ} {D W : ℝ} (dp : 0≤D) (wp : 0<W)
    (big : ⌊2*W⌋₊≤Q^2) (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b : ℕ → ℕ)
    (prime : ∀ n∈I,(b n).Prime) (g : ℝ → ℂ) (right : ∀ x,2≤x → g x=0) :
    let B := ⌊2*W⌋₊
    let F n := signedMarkedBand Q B Z D W (u n) g-signedMarkedBand Q B Z D W (v n) g
    let H n := sharedPrimeTail Q Z (b n) D W (u n) g-sharedPrimeTail Q Z (b n) D W (v n) g
    (∑ t∈Icc 1 B,baseFilteredCofactor Q Z D W I c u v b g t) = ∑ n∈I,c n*(F n-H n) := by
  intro B F H
  let a n := testedCofactor Q Z D W {n} (fun _ => 1) u v g
  let R d n := sharedPrimeTail Q Z d D W (u n) g-sharedPrimeTail Q Z d D W (v n) g
  have row (n d) : divisorSlice B d (a n)=R d n := by
    have eq := tested_divisor_as_slices (d:=d) (Z:=Z) dp wp big {n} (fun _ => (1:ℂ)) u v g right
    simpa only [divisorSlice,B,a,R,testedDivisor,sum_singleton,one_mul] using eq.symm
  change (∑ t∈Icc 1 B,∑ n∈I,c n*(if b n∣t then 0 else a n t))=_
  rw [sum_comm]; apply sum_congr rfl; intro n hn
  rw [←mul_sum]; congr 1
  have simpRow := slice_filtered_prime B 1 (b n) (prime n hn) (a n)
  rw [ite_eq_right (by simpa only [Nat.dvd_one] using (prime n hn).ne_one),Nat.mul_one,row,row] at simpRow
  simpa [divisorSlice,R,F,H,B,sharedPrimeTail,signedMarkedBand] using simpRow

/-- Tests of the original signed packet and the filtered sum may use independent
cutoffs up to the height cutoff. The error is uniform on the unit ball. -/
theorem critical_filtered_cutoff_comparison :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (D V W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    let T := heightCofactorCutoff N W
    Even N → 2≤X → 2≤r → X^1999≤W → W≤X^2001 → 1≤D → D≤T → 1≤V → V≤T →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b : ℕ → ℕ),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n) ∧ (b n).Prime ∧ (b n:ℝ)≤r) →
    ∀ g, packetEnergyTest g → ‖rawPacket Q Z D W I c u v g -
      ∑ t∈Icc 1 B,baseFilteredCofactor Q Z V W I c u v b g t‖/Real.sqrt W≤C/r^15 := by
  obtain ⟨K,kp,rows⟩ := height_row_comparison
  refine ⟨3*K,by positivity,?_⟩
  intro N inst D V W X r Q Z B T even x2 r2 wl wh d1 dt v1 vt I c u v b coeff items g test
  have xp : 0<X := by linarith
  have rp : 0<r := by linarith
  have wp := (pow_pos xp _).trans_le wl
  let F d n := signedMarkedBand Q B Z d W (u n) g-signedMarkedBand Q B Z d W (v n) g
  let H n := sharedPrimeTail Q Z (b n) V W (u n) g-sharedPrimeTail Q Z (b n) V W (v n) g
  let L := K/r^16*Real.sqrt W
  have lp : 0≤L := by dsimp only [L]; positivity
  have er (n) (hn : n∈I) : ‖F D n-(F V n-H n)‖≤3*L := by
    obtain ⟨hu,hv,pr,br⟩ := items n hn
    have e (d : ℝ) (h1 : 1≤d) (hd : d≤T) := rows N (b n) d W even x2 r2 wl wh h1 hd pr.one_lt br (u n) (v n) hu hv g test
    have ed : ‖F D n-F 1 n‖≤L := (div_le_iff₀ (Real.sqrt_pos.mpr wp)).mp (e D d1 dt).1
    have ev : ‖F V n-F 1 n‖≤L := (div_le_iff₀ (Real.sqrt_pos.mpr wp)).mp (e V v1 vt).1
    have eb : ‖H n‖≤L := (div_le_iff₀ (Real.sqrt_pos.mpr wp)).mp (e V v1 vt).2
    rw [norm_sub_rev] at ev
    have eq : F D n-(F V n-H n)=(F D n-F 1 n)+(F 1 n-F V n)+H n := by abel
    rw [eq]; exact (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans (by linarith))
  have ident := filtered_total (Q:=Q) (Z:=Z) (by linarith : 0≤V) wp (critical_tail_cutoff x2 wp wh)
    I c u v b (fun n hn => (items n hn).2.2.1) g test.choose_spec.2.2.2.1
  change (∑ t∈Icc 1 B,_) = ∑ n∈I,c n*(F V n-H n) at ident
  rw [ident]; change ‖(∑ n∈I,c n*F D n)-_‖/Real.sqrt W≤_
  rw [←sum_sub_distrib]; simp only [←mul_sub]
  calc
    _ ≤ (∑ n∈I,‖c n‖*(3*L))/Real.sqrt W := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (norm_sum_le ..).trans (sum_le_sum (fun n hn => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (er n hn) (norm_nonneg _)))
    _ ≤ r*(3*L)/Real.sqrt W := by rw [←sum_mul]; gcongr
    _ = _ := by dsimp only [L]; have := Real.sqrt_pos.mpr wp; field_simp

#print axioms critical_filtered_cutoff_comparison

/-- Each right cofactor chooses a coprimality condition on the left. Each
left cofactor also omits its prescribed set of right cofactors. -/
@[expose] noncomputable def sparsePartnerForm (B : ℕ) (k : ℕ → ℕ) (E : ℕ → Finset ℕ)
    (a b : ℕ → ℂ) : ℂ :=
  ∑ s∈Icc 1 B,(∑ t∈(Icc 1 B).filter (fun t => t.Coprime (k s) ∧ s∉E t),a t)*conj (b s)

private lemma sparse_form_identity (B : ℕ) (k : ℕ → ℕ) (E : ℕ → Finset ℕ) (a b : ℕ → ℂ) :
    sparsePartnerForm B k E a b =
      (∑ s∈Icc 1 B,partnerSlice B (k s) a*conj (b s)) -
      ∑ t∈Icc 1 B, ∑ s∈(Icc 1 B).filter (fun s => t.Coprime (k s) ∧ s∈E t), a t*conj (b s) := by
  unfold sparsePartnerForm partnerSlice
  simp only [sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=Icc 1 B) (t:=Icc 1 B) (f:=fun t s => if t.Coprime (k s) ∧ s∈E t then a t*conj (b s) else 0)]
  rw [←sum_sub_distrib]; apply sum_congr rfl; intro s _
  rw [←sum_sub_distrib]; apply sum_congr rfl; intro t _
  by_cases cop : t.Coprime (k s) <;> by_cases hit : s∈E t <;> simp [cop,hit]

private lemma sparse_form_error (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let T := heightCofactorCutoff N W
    let B := ⌊2*W⌋₊
    Even N → 2≤X → 2≤r → X^1999≤W → W≤X^2001 →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b k : ℕ → ℕ) (E : ℕ → Finset ℕ),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n) ∧ (b n).Prime) →
    (∀ s∈Icc 1 B, 0<k s ∧ k s≤N^m) → (∀ t∈Icc 1 B, ((E t).card:ℝ)≤3*r^8) →
    ∀ g, packetEnergyTest g →
    let a := baseFilteredCofactor Q Z r W I c u v b g
    let h := baseFilteredCofactor Q Z T W I c u v b g
    ‖sparsePartnerForm B k E a h-(∑ t∈Icc 1 B,a t)*conj (∑ s∈Icc 1 B,h s)‖/W≤C/r^18 := by
  obtain ⟨K,kp,sparse⟩ := sparse_cofactor_record_mass
  obtain ⟨L,lp,conditional⟩ := conditional_cofactor_discrepancy m
  obtain ⟨U,up,fibers⟩ := fiber_mass_bounds
  refine ⟨K+L*U,by positivity,?_⟩
  intro N inst W X r Q Z T B even x2 r2 wl wh I c u v b k E coeff data ks count g test a h
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have xp : 0<X := by linarith
  have r1 : 1≤r := by linarith
  have rp : 0<r := by linarith
  have wp := (pow_pos xp _).trans_le wl
  have t1 : (1:ℝ)≤T := r1.trans (critical_scales x2 r2 wl wh).1
  let S := Icc 1 B
  let A := cofactorRecordMass Q Z r W I c u v g
  let V := cofactorRecordMass Q Z T W I c u v g
  let P := ∑ s∈S,partnerSlice B (k s) a*conj (h s)
  let Z0 := (∑ t∈S,a t)*conj (∑ s∈S,h s)
  let L0 := ∑ t∈S,a t
  have units n hn := And.intro (data n hn).1 (data n hn).2.1
  have ca (t) : ‖a t‖≤A t := filtered_le_record_mass ..
  have ch (s) : ‖h s‖≤V s := filtered_le_record_mass ..
  have vp (s) : 0≤V s := (norm_nonneg _).trans (ch s)
  have near : ‖sparsePartnerForm B k E a h-P‖/W≤K/r^18 := by
    have bound := sparse N W x2 r2 wl wh I c u v E coeff units count g test
    change (∑ t∈S,A t*∑ s∈E t,V s)/W≤K/r^18 at bound
    rw [sparse_form_identity]; change ‖(P-_)-P‖/W≤_
    rw [sub_sub_cancel_left,norm_neg]; refine le_trans (div_le_div_of_nonneg_right (norm_sum_le ..) wp.le) (le_trans (div_le_div_of_nonneg_right (sum_le_sum ?_) wp.le) bound)
    intro t _
    let R := S.filter (fun s => t.Coprime (k s) ∧ s∈E t)
    have sub : R⊆E t := fun s hs => (mem_filter.mp hs).2.2
    calc
      _ ≤ ∑ s∈R,‖a t*conj (h s)‖ := norm_sum_le ..
      _ ≤ ∑ s∈R,A t*V s := sum_le_sum (fun s _ => by rw [norm_mul,Complex.norm_conj]; exact mul_le_mul (ca t) (ch s) (norm_nonneg _) ((norm_nonneg _).trans (ca t)))
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => vp s)) ((norm_nonneg _).trans (ca t))
  have far : ‖P-Z0‖/W≤L*U/r^90 := by
    let M := L*N/r^93
    have mp : 0≤M := by dsimp only [M]; positivity
    have each (s) (hs : s∈S) : ‖partnerSlice B (k s) a-L0‖≤M := by
      have e := conditional N r W even x2 wl wh r1 le_rfl I c u v b coeff data g test (k s)
        (ks s hs).1 (ks s hs).2 (1:ArithmeticFunction ℂ) (by intro d _; rw [one_apply]; split_ifs <;> simp)
      change ‖(∑ t∈Icc 1 B,(1:ArithmeticFunction ℂ) (t.gcd (k s))*a t)-(1:ArithmeticFunction ℂ) 1*L0‖≤M at e
      rwa [partner_one_weight,one_one,one_mul] at e
    have total : (∑ s∈S,V s)≤U*r^3*W/N := (fibers N T W x2 wl wh t1 I c u v coeff units g test).1
    change ‖(∑ s∈S,partnerSlice B (k s) a*conj (h s))-L0*conj (∑ s∈S,h s)‖/W≤_
    rw [map_sum,mul_sum,←sum_sub_distrib]
    calc
      _ ≤ (∑ s∈S,M*V s)/W := by
        apply div_le_div_of_nonneg_right _ wp.le
        exact (norm_sum_le ..).trans (sum_le_sum (fun s hs => by rw [←sub_mul,norm_mul,Complex.norm_conj]; exact mul_le_mul (each s hs) (ch s) (norm_nonneg _) mp))
      _ ≤ M*(U*r^3*W/N)/W := by rw [←mul_sum]; gcongr
      _ = _ := by dsimp only [M]; field_simp
  change ‖sparsePartnerForm B k E a h-Z0‖/W≤_
  calc
    _ ≤ (‖sparsePartnerForm B k E a h-P‖+‖P-Z0‖)/W := div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ P _) wp.le
    _ ≤ K/r^18+L*U/r^90 := by rw [add_div]; exact add_le_add near far
    _ ≤ K/r^18+L*U/r^18 := add_le_add_right (div_le_div_of_nonneg_left (by positivity) (pow_pos rp _) (pow_le_pow_right₀ r1 (by decide : 18≤90))) _
    _ = _ := (add_div ..).symm

@[expose] noncomputable def sparsePartnerNorm {N : ℕ} (Q Z : ℕ) (D V W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b k : ℕ → ℕ) (E : ℕ → Finset ℕ) : ℝ :=
  sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=Real.sqrt
    (‖sparsePartnerForm ⌊2*W⌋₊ k E (baseFilteredCofactor Q Z D W I c u v b g)
        (baseFilteredCofactor Q Z V W I c u v b g)‖/W)}

private lemma geometric_comparison {f a b e : ℝ} (ap : 0≤a) (bp : 0≤b)
    (ea : |f-a|≤e) (eb : |f-b|≤e) : |f-Real.sqrt (a*b)|≤e := by
  have mn : 0≤min a b := le_min ap bp
  have mx : 0≤max a b := ap.trans (le_max_left ..)
  have lo : min a b≤Real.sqrt (a*b) := (Real.le_sqrt mn (mul_nonneg ap bp)).mpr
    (by rw [sq]; exact mul_le_mul (min_le_left ..) (min_le_right ..) mn ap)
  have hi : Real.sqrt (a*b)≤max a b := Real.sqrt_le_iff.mpr
    ⟨mx,by rw [sq]; exact mul_le_mul (le_max_left ..) (le_max_right ..) bp mx⟩
  rw [abs_le] at ea eb ⊢
  rcases le_total a b with hab|hba
  · rw [min_eq_left hab] at lo; rw [max_eq_right hab] at hi; constructor <;> linarith
  · rw [min_eq_right hba] at lo; rw [max_eq_left hba] at hi; constructor <;> linarith

private lemma sparse_norm_at_height (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let T := heightCofactorCutoff N W
    let B := ⌊2*W⌋₊
    Even N → 2≤X → 2≤r → X^1999≤W → W≤X^2001 → 1≤D → D≤r →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b k : ℕ → ℕ) (E : ℕ → Finset ℕ),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n) ∧ (b n).Prime ∧ (b n:ℝ)≤r) →
    (∀ s∈Icc 1 B, 0<k s ∧ k s≤N^m) → (∀ t∈Icc 1 B, ((E t).card:ℝ)≤3*r^8) →
    |signedPacketNorm Q B Z D W I c u v-sparsePartnerNorm Q Z r T W I c u v b k E|≤C/r^9 := by
  obtain ⟨K,kp,forms⟩ := sparse_form_error m
  obtain ⟨L,lp,sums⟩ := critical_filtered_cutoff_comparison
  refine ⟨L+Real.sqrt K,by positivity,?_⟩
  intro N inst D W X r Q Z T B even x2 r2 wl wh d1 dr I c u v b k E coeff items ks count
  have xp : 0<X := by linarith
  have wp := (pow_pos xp _).trans_le wl
  have sp := Real.sqrt_pos.mpr wp
  have rp : 0<r := by linarith
  have r1 : 1≤r := by linarith
  have rt : r≤(T:ℝ) := (critical_scales x2 r2 wl wh).1
  let F := rawPacket Q Z D W I c u v
  let a (d : ℝ) g := baseFilteredCofactor Q Z d W I c u v b g
  let H (d : ℝ) g := ∑ t∈Icc 1 B,a d g t
  let P g := sparsePartnerForm B k E (a r g) (a T g)
  let M (z : ZMod N) := ((markedTailPairs Q Z D W z).card:ℝ)*(2*D*Real.log B)
  apply test_sup_distance (fun g => ‖F g‖/Real.sqrt W) (fun g => Real.sqrt (‖P g‖/W))
    (M:=(∑ n∈I,‖c n‖*(M (u n)+M (v n)))/Real.sqrt W)
  · intro g hg
    have raw : ‖P g-H r g*conj (H T g)‖/W≤K/r^18 := forms N W even x2 r2 wl wh I c u v b k E coeff
      (fun n hn => ⟨(items n hn).1,(items n hn).2.1,(items n hn).2.2.1⟩) ks count g hg
    have norms (d : ℝ) (hd : 1≤d) (dt : d≤T) : |‖F g‖/Real.sqrt W-‖H d g‖/Real.sqrt W|≤L/r^15 := by
      rw [←sub_div,abs_div,abs_of_pos sp]
      exact (div_le_div_of_nonneg_right (abs_norm_sub_norm_le (F g) (H d g)) sp.le).trans
        (sums N D d W even x2 r2 wl wh d1 (dr.trans rt) hd dt I c u v b coeff items g hg)
    let G := Real.sqrt (‖H r g*conj (H T g)‖/W)
    have gm : |‖F g‖/Real.sqrt W-G|≤L/r^15 := by
      have e := geometric_comparison (by positivity) (by positivity) (norms r r1 rt) (norms T (r1.trans rt) le_rfl)
      dsimp only [G]; rw [norm_mul,Complex.norm_conj]
      simpa only [div_mul_div_comm,←sq,Real.sq_sqrt wp.le] using e
    have qe : |G-Real.sqrt (‖P g‖/W)|≤Real.sqrt K/r^9 := by
      dsimp only [G]; apply sqrt_distance (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity)
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt kp.le,
        ←pow_mul,show 9*2=18 by decide,←sub_div,abs_div,abs_of_pos wp,abs_sub_comm]
      exact (div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) wp.le).trans raw
    apply (abs_sub_le _ G _).trans
    exact ((add_le_add gm qe).trans (add_le_add_left (div_le_div_of_nonneg_left lp.le (pow_pos rp _) (pow_le_pow_right₀ r1 (by decide : 9≤15))) _)).trans_eq (add_div ..).symm
  · exact signed_test_mass Q Z D W wp (by linarith) I c u v

/-- The original critical norm is recovered after separately masking the
coprime partners and deleting arbitrary sparse sets of actual cofactor pairs. -/
theorem mixed_sparse_cofactor_packets (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ)
      (u v : ℕ → ℕ → ZMod N) (b k : ℕ → ℕ → ℕ) (E : ℕ → ℕ → Finset ℕ),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤r ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n) ∧ (b j n).Prime ∧ b j n≤Y) →
    (∀ j∈J, ∀ s∈Icc 1 ⌊2*W j⌋₊, 0<k j s ∧ k j s≤N^m) →
    (∀ j∈J, ∀ t∈Icc 1 ⌊2*W j⌋₊, ((E j t).card:ℝ)≤3*r^8) →
    (∑ j∈J, |signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      sparsePartnerNorm Q Z r (heightCofactorCutoff N (W j)) (W j) (I j) (c j) (u j) (v j) (b j) (k j) (E j)|) ≤ C/r^8 := by
  obtain ⟨K,kp,rows⟩ := sparse_norm_at_height m
  refine ⟨1000001*K,by positivity,?_⟩
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have xt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp nt
  have rt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/100)).comp xt
  filter_upwards [critical_window_sizes,rt.eventually_ge_atTop 2] with N sizes r2
  intro inst X r Q Z Y W even J D I c u v b k E data items ks count
  obtain ⟨x2,yc,heights⟩ := @sizes inst
  change 2≤r at r2
  change (Y:ℝ)≤r at yc
  have rp : 0<r := by linarith
  have card := heights J (fun j hj => (data j hj).2.1)
  change (J.card:ℝ)≤1000001*r at card
  calc
    _ ≤ ∑ _j∈J,K/r^9 := by
      apply sum_le_sum; intro j hj
      obtain ⟨wl,wh,d1,dr,sub⟩ := data j hj
      have len := card_le_card sub
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at len
      have coeff : (∑ n∈I j,‖c j n‖)≤r := calc
        _ ≤ ∑ _n∈I j,(1:ℝ) := sum_le_sum (fun n hn => (items j hj n hn).1)
        _ = ((I j).card:ℝ) := by simp
        _ ≤ (Y:ℝ) := by exact_mod_cast len
        _ ≤ r := yc
      exact rows N (D j) (W j) even x2 r2 wl wh d1 dr (I j) (c j) (u j) (v j) (b j) (k j) (E j) coeff
        (fun n hn => ⟨(items j hj n hn).2.1,(items j hj n hn).2.2.1,(items j hj n hn).2.2.2.1,
          (by exact_mod_cast (items j hj n hn).2.2.2.2 : (b j n:ℝ)≤Y).trans yc⟩) (ks j hj) (count j hj)
    _ ≤ (1000001*r)*(K/r^9) := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by field_simp

#print axioms mixed_sparse_cofactor_packets

/-- The height cutoff preserves the sign-independent mark separation geometry
and caps every right prime at a power below the square of the modulus. -/
theorem height_cutoff_mark_cap {N : ℕ} [NeZero N] (W : ℝ) (a : ℕ) (u : ZMod N) (x : ℕ × ℕ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let T := heightCofactorCutoff N W
    2≤X → 2≤r → X^1999≤W → W≤X^2001 →
    x∈survivingPairs Q Z a T W u →
    x∈survivingPairs Q Z a r W u ∧ (x.1:ℝ)<2*(N:ℝ)^2/r^32 := by
  intro X r Q Z T x2 r2 wl wh hit
  have xp : 0<X := by linarith
  have rp : 0<r := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have wp := (pow_pos xp _).trans_le wl
  have rt : r≤(T:ℝ) := (critical_scales x2 r2 wl wh).1
  obtain ⟨mem,clean⟩ := mem_filter.mp hit
  obtain ⟨rect,ts,props⟩ := mem_filter.mp mem
  constructor
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨rect,rt.trans_lt ts,props⟩,clean⟩
  · obtain ⟨_,pr,_,_,_,bound⟩ := marked_pair_properties (by linarith : 0≤(T:ℝ)) (critical_tail_cutoff x2 wp wh) x mem
    have pp : 0<(x.1:ℝ) := by exact_mod_cast pr.pos
    have lt : T<x.2 := by exact_mod_cast ts
    have lower := Nat.lt_of_floor_lt lt
    change X^((32:ℝ)/100)*max 1 (W/(N:ℝ)^2)<(x.2:ℝ) at lower
    have scale : r^32=X^((32:ℝ)/100) := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
    have fewer : r^32*(W/(N:ℝ)^2)<(x.2:ℝ) := by rw [scale]; exact (mul_le_mul_of_nonneg_left (le_max_right ..) (Real.rpow_nonneg xp.le _)).trans_lt lower
    have upper : (x.1:ℝ)*x.2≤2*W := (by exact_mod_cast bound : (x.1:ℝ)*x.2≤⌊2*W⌋₊).trans (Nat.floor_le (by positivity))
    have strict := (mul_lt_mul_of_pos_left fewer pp).trans_le upper
    apply (lt_div_iff₀ (pow_pos rp _)).mpr
    apply (mul_lt_mul_iff_left₀ (by positivity : 0<W/(N:ℝ)^2)).mp
    calc
      _ = (x.1:ℝ)*(r^32*(W/(N:ℝ)^2)) := by ring
      _ < 2*W := strict
      _ = _ := by field_simp

#print axioms height_cutoff_mark_cap

/-- The power-width window meets the row-degree hypothesis of the packet bound. -/
lemma critical_neighbor_degree (B t : ℕ) {r : ℝ} (r1 : 1≤r) :
    ((cofactorNeighbors B ⌊r^8⌋₊ t).card:ℝ)≤3*r^8 := by
  have c := (cofactor_neighbors_card B ⌊r^8⌋₊ t).1
  have bound : ((cofactorNeighbors B ⌊r^8⌋₊ t).card:ℝ)≤2*(⌊r^8⌋₊:ℝ)+1 := by exact_mod_cast c
  have pos := one_le_pow₀ r1 (n:=8)
  linarith only [bound,Nat.floor_le (by linarith : 0≤r^8),pos]

#print axioms critical_neighbor_degree

end HypothesisS
