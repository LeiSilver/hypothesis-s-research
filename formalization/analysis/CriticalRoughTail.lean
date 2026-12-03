module
public import ProductCellVariance
public import CutSieve

/-! Resieving the original signed prime tail at all critical product heights. -/
public section
open Finset ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction.Moebius Interval Classical
namespace HypothesisS

/-- Actual signed tail after screening the product and excluding cofactors divisible by a. -/
@[expose] noncomputable def roughPrimeTail {N : ℕ} (Q Z a y : ℕ) (D W : ℝ)
    (u : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ x ∈ (survivingPairs Q Z a D W u).filter (fun x => ∀ p ∈ Nat.primesLE y, ¬p∣x.1*x.2),
    markedPairWeight D W g x

private def ScreenFits (X : ℝ) (y : ℕ) : Prop :=
  (y:ℝ)≤X^2 ∧ ∀ T : ℕ, 0<T → (T:ℝ)≤X^((132:ℝ)/100) →
    ∀ S ⊆ (Nat.primesLE y).powerset, (∀ t∈S, T<sieveProduct t) →
      (∑ t∈S,1/(sieveProduct t:ℝ))≤X^((1:ℝ)/100)/Real.sqrt T

private lemma squared_log_screen {X : ℝ} (x2 : 2≤X) :
    ScreenFits X ⌊(Real.log X/200)^2⌋₊ := by
  let y := ⌊(Real.log X/200)^2⌋₊
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have lg : 0≤Real.log X/200 := div_nonneg (Real.log_nonneg x1) (by norm_num)
  have sr : Real.sqrt (y:ℝ)≤Real.log X/200 := Real.sqrt_le_iff.mpr ⟨lg,Nat.floor_le (sq_nonneg _)⟩
  refine ⟨(Nat.floor_le (sq_nonneg _)).trans (pow_le_pow_left₀ lg (by linarith only [Real.log_le_sub_one_of_pos xp,xp]) 2),?_⟩
  intro T tp _ S sub large
  have b := square_root_sieve_mass T y tp (Nat.primesLE y) (fun _ hp => (Nat.mem_primesLE.mp hp).symm) S sub large
  apply b.trans; apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Real.rpow_def_of_pos xp]; exact Real.exp_le_exp.mpr (by linarith)

lemma adaptive_roughness_level (X W : ℝ) (N : ℕ) (x2 : 2≤X) (scale : X^1000=(N:ℝ))
    (wl : X^1999≤W) (wh : W≤X^2001) :
    let T := ⌊X^((32:ℝ)/100)*max 1 (W/(N:ℝ)^2)⌋₊
    0<T ∧ (T:ℝ)≤X^((132:ℝ)/100) ∧
    (T:ℝ)*(X^((2:ℝ)/100)*(X^999/Real.sqrt W))≤X^((-16:ℝ)/100) ∧
    Real.sqrt W/N*X^((1:ℝ)/100)/Real.sqrt T≤2*X^((-15:ℝ)/100) := by
  intro T
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have np : 0<(N:ℝ) := scale ▸ pow_pos xp _
  have wp := (pow_pos xp 1999).trans_le wl
  let r := Real.sqrt W
  have rp : 0<r := Real.sqrt_pos.mpr wp
  have rs : r^2=W := Real.sq_sqrt wp.le
  have low : X^((1999:ℝ)/2)≤r := (Real.le_sqrt (by positivity) wp.le).mpr (by
    rw [←Real.rpow_mul_natCast xp.le]; norm_num; exact wl)
  have high : r≤X^((2001:ℝ)/2) := Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [←Real.rpow_mul_natCast xp.le]; norm_num; exact wh⟩
  let U := X^((32:ℝ)/100)*max 1 (W/(N:ℝ)^2)
  have u1 : 1≤U := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow x1 (by norm_num)) (le_max_left ..)
  have tp : 0<T := Nat.floor_pos.mpr u1
  have t1 : (1:ℝ)≤T := by exact_mod_cast tp
  have tu : (T:ℝ)≤U := Nat.floor_le (by linarith : 0≤U)
  have ut : U≤2*(T:ℝ) := by linarith only [Nat.lt_floor_add_one U,t1]
  have mcap : max 1 (W/(N:ℝ)^2)≤X := max_le x1 ((div_le_iff₀ (sq_pos_of_pos np)).mpr (by
    rw [←scale]; exact wh.trans_eq (by ring)))
  have tc : (T:ℝ)≤X^((132:ℝ)/100) := tu.trans ((mul_le_mul_of_nonneg_left mcap (Real.rpow_nonneg xp.le _)).trans_eq (by
    nth_rw 2 [←Real.rpow_one X]; rw [←Real.rpow_add xp]; norm_num))
  let M := X^((2:ℝ)/100)*(X^999/r)
  have mp : 0≤M := by dsimp only [M]; positivity
  refine ⟨tp,tc,(mul_le_mul_of_nonneg_right tu mp).trans ?_,?_⟩
  · dsimp only [U]; rw [mul_assoc, max_mul_of_nonneg _ _ mp,one_mul, mul_max_of_nonneg _ _ (Real.rpow_nonneg xp.le _)]
    apply max_le
    · dsimp only [M]; rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ rp]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left low (Real.rpow_nonneg xp.le _))
      rw [← Real.rpow_natCast X 999,←Real.rpow_add xp,←Real.rpow_add xp,←Real.rpow_add xp]; norm_num
    · have eq : X^((32:ℝ)/100)*(W/(N:ℝ)^2*M)=
          X^((32:ℝ)/100)*X^((2:ℝ)/100)*X^999/(N:ℝ)^2*r := by
        dsimp only [M]; rw [←rs]; field_simp
      rw [eq]
      refine (mul_le_mul_of_nonneg_left high (by positivity)).trans_eq ?_
      rw [←scale,←pow_mul,←Real.rpow_natCast X (1000*2),←Real.rpow_natCast X 999,
        ←Real.rpow_add xp,←Real.rpow_add xp,←Real.rpow_sub xp,←Real.rpow_add xp]; norm_num
  · let P := X^((16:ℝ)/100)
    have ps : P^2=X^((32:ℝ)/100) := by dsimp only [P]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
    have tpos : 0<(T:ℝ) := by exact_mod_cast tp
    have h : (P*(r/N))^2≤(2*Real.sqrt T)^2 := by
      rw [mul_pow,ps,div_pow,rs,mul_pow,Real.sq_sqrt tpos.le]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 (W/(N:ℝ)^2)) (Real.rpow_nonneg xp.le _)).trans (ut.trans (by nlinarith only [tpos.le]))
    have rt := le_of_sq_le_sq h (by positivity)
    have a := mul_le_mul_of_nonneg_left rt (Real.rpow_nonneg xp.le ((-16:ℝ)/100))
    have inv : X^((-16:ℝ)/100)*P=1 := by dsimp only [P]; rw [←Real.rpow_add xp]; norm_num
    rw [←mul_assoc,inv,one_mul] at a
    apply (div_le_iff₀ (Real.sqrt_pos.mpr tpos)).mpr
    calc
      _ ≤ (X^((-16:ℝ)/100)*(2*Real.sqrt T))*X^((1:ℝ)/100) := mul_le_mul_of_nonneg_right a (Real.rpow_nonneg xp.le _)
      _ = _ := by rw [show X^((-16:ℝ)/100)*(2*Real.sqrt T)*X^((1:ℝ)/100)=
          2*(X^((-16:ℝ)/100)*X^((1:ℝ)/100))*Real.sqrt T by ring,←Real.rpow_add xp]; norm_num

#print axioms adaptive_roughness_level

private lemma rough_tail_expansion {N : ℕ} [NeZero N] (Q Z a y T : ℕ) (X D W : ℝ)
    (u : ZMod N) (hu : IsUnit u) (g h : ℝ → ℂ) (dp : 0≤D) (wp : 0<W)
    (big : ⌊2*W⌋₊≤Q^2) (tp : 0<T) (tq : T≤Q) (tc : (T:ℝ)≤X^((132:ℝ)/100)) (fit : ScreenFits X y)
    (hh : MemLp h 2 volume) (prim : ∀ l r,l≤r → g r-g l=∫ z in l..r,h z)
    (right : ∀ x,2≤x → g x=0) (unit : (∫ x,‖h x‖^2)≤1) :
    let B := ⌊2*W⌋₊
    let U := (sieveProduct (Nat.primesLE y)).divisors.filter (fun d => d≤T)
    let S (d : ℕ) := sharedPrimeTail Q Z d D W u g
    ‖roughPrimeTail Q Z a y D W u g-∑ d ∈ U,(μ d:ℂ)*(S d-S (a.lcm d))‖≤
      (2*D*Real.log B)*((B:ℝ)/N*(X^((1:ℝ)/100)/Real.sqrt T)+T*y) := by
  intro B U S
  let E := survivingPairs Q Z a D W u
  let f (x : ℕ × ℕ) := x.1*x.2
  let w := markedPairWeight D W g
  have sub : E⊆markedTailPairs Q Z D W u := filter_subset ..
  have props (x) (hx : x∈E) := marked_pair_properties dp big x (sub hx)
  have sieved := indexed_sieve_rows_of_mass B N T y (Nat.pos_of_ne_zero (NeZero.ne N)) tp (Nat.primesLE y)
    (fun p hp => (Nat.mem_primesLE.mp hp).symm) _ (fit.2 T tp tc) u hu E f ((marked_product_injective u dp big).mono sub)
    (fun x hx => ⟨(props x hx).2.2.2.2.2,(props x hx).2.2.2.2.1⟩) w (2*D*Real.log B)
    (mul_nonneg (by positivity) (Real.log_natCast_nonneg B))
    (fun _ hx => marked_pair_weight_bound g h hh prim right unit wp dp (sub hx))
  change ‖roughPrimeTail Q Z a y D W u g - ∑ d ∈ U,(μ d:ℂ)*∑ x ∈ E.filter (fun x => d∣f x),w x‖≤_ at sieved
  convert sieved using 2
  congr 1
  apply sum_congr rfl; intro d hd
  congr 1
  have dpos := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have bound := (mem_filter.mp hd).2.trans tq
  have eq : E.filter (fun x => d∣f x)=E.filter (fun x => d∣x.2) := by
    apply filter_congr; intro x hx
    have h := props x hx
    have cop := (h.2.1.coprime_iff_not_dvd.mpr (fun dv => h.1.not_ge ((Nat.le_of_dvd dpos dv).trans bound))).symm
    exact ⟨cop.dvd_of_dvd_mul_left, fun dv => dv.trans (dvd_mul_left x.2 x.1)⟩
  rw [eq]
  exact (surviving_divisor_row Q Z a d D W u g wp right).symm

private lemma sieve_cost {X W D : ℝ} {N B T y : ℕ} (x2 : 2≤X) (np : 0<(N:ℝ))
    (wl : X^1999≤W) (wh : W≤X^2001) (bb : B=⌊2*W⌋₊) (dx : D≤X^((1:ℝ)/100))
    (tc : (T:ℝ)≤X^((132:ℝ)/100)) (yc : (y:ℝ)≤X^2)
    (main : Real.sqrt W/N*X^((1:ℝ)/100)/Real.sqrt T≤2*X^((-15:ℝ)/100)) :
    (2*D*Real.log B)*((B:ℝ)/N*(X^((1:ℝ)/100)/Real.sqrt T)+T*y)/Real.sqrt W≤
      2003000*X^((-13:ℝ)/100) := by
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  have rp := Real.sqrt_pos.mpr wp
  have bcap : (B:ℝ)≤2*W := bb ▸ Nat.floor_le (by positivity)
  have bl : 1≤B := bb ▸ Nat.le_floor (by push_cast; linarith only [wl,one_le_pow₀ x1 (n:=1999)])
  have bpow := bcap.trans ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring : X*X^2001=X^2002))
  have lg := Real.log_le_log (by exact_mod_cast bl : 0<(B:ℝ)) bpow
  rw [Real.log_pow] at lg
  have logs : Real.log B≤200300*X^((1:ℝ)/100) := by
    have sm := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/100)
    push_cast at lg; linarith only [lg,sm,Real.rpow_nonneg xp.le ((1:ℝ)/100)]
  have cap : 2*D*Real.log B≤400600*X^((2:ℝ)/100) := by
    have m := mul_le_mul dx logs (Real.log_natCast_nonneg B) (Real.rpow_nonneg xp.le _)
    rw [show X^((1:ℝ)/100)*(200300*X^((1:ℝ)/100))=200300*(X^((1:ℝ)/100)*X^((1:ℝ)/100)) by ring,
      ←Real.rpow_add xp] at m
    norm_num at m ⊢; linarith only [m]
  have density : (B:ℝ)/N*(X^((1:ℝ)/100)/Real.sqrt T)/Real.sqrt W≤4*X^((-15:ℝ)/100) := by
    have b := (div_le_iff₀ rp).mpr (by nlinarith only [Real.sq_sqrt wp.le,bcap] : (B:ℝ)≤2*Real.sqrt W*Real.sqrt W)
    calc
      _ = ((B:ℝ)/Real.sqrt W)/N*(X^((1:ℝ)/100)/Real.sqrt T) := by ring
      _ ≤ (2*Real.sqrt W)/N*(X^((1:ℝ)/100)/Real.sqrt T) := by gcongr
      _ = 2*(Real.sqrt W/N*X^((1:ℝ)/100)/Real.sqrt T) := by ring
      _ ≤ _ := by linarith only [main]
  have den : X^999≤Real.sqrt W := (Real.le_sqrt (by positivity) wp.le).mpr ((by ring : (X^999)^2=X^1998).le.trans
    ((pow_le_pow_right₀ x1 (by decide : 1998≤1999)).trans wl))
  have edge : (T:ℝ)*y/Real.sqrt W≤X^((-15:ℝ)/100) := by
    apply (div_le_iff₀ rp).mpr
    refine (mul_le_mul tc yc (Nat.cast_nonneg _) (Real.rpow_nonneg xp.le _)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left den (Real.rpow_nonneg xp.le _)))
    rw [←Real.rpow_natCast X 2,←Real.rpow_natCast X 999,←Real.rpow_add xp,←Real.rpow_add xp]
    exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
  have net : ((B:ℝ)/N*(X^((1:ℝ)/100)/Real.sqrt T)+T*y)/Real.sqrt W≤5*X^((-15:ℝ)/100) := by
    rw [add_div]; linarith only [density,edge]
  rw [mul_div_assoc]
  refine (mul_le_mul cap net (by positivity) (by positivity)).trans_eq ?_
  rw [show 400600*X^((2:ℝ)/100)*(5*X^((-15:ℝ)/100))=2003000*(X^((2:ℝ)/100)*X^((-15:ℝ)/100)) by ring,
    ←Real.rpow_add xp]; norm_num


/-- All admissible real cutoffs give the same critical two-class tail to a
power-saving error. -/
theorem critical_prime_cutoff_stability :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r,l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖(signedMarkedBand Q B Z D W u g-signedMarkedBand Q B Z D W v g)-
      (signedMarkedBand Q B Z 1 W u g-signedMarkedBand Q B Z 1 W v g)‖/Real.sqrt W≤
      C*X^((-47:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := critical_shared_prime_cancellation
  refine ⟨C,cp,?_⟩
  intro N inst W D X Q Z B even x2 wl wh d1 dx u v hu hv g h hh prim left right unit
  let F (d : ℕ) := (μ d:ℂ)*(sharedPrimeTail Q Z d 1 W u g-sharedPrimeTail Q Z d 1 W v g)
  let E := Ioc 1 ⌊D⌋₊
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have zq : Z≤Q := by
    apply Nat.floor_mono
    calc
      Real.log N/400000 ≤ (N:ℝ) := by linarith only [Real.log_le_sub_one_of_pos np,np]
      _ = X^1000 := scale.symm
      _ ≤ 2*X^1002 := by linarith only [pow_le_pow_right₀ x1 (by decide : 1000≤1002),pow_nonneg xp.le 1002]
  have ds : Icc 1 ⌊D⌋₊=insert 1 E := by
    have one : 1≤⌊D⌋₊ := Nat.le_floor (by exact_mod_cast d1)
    ext d; simp [E]; omega
  have expand := congrArg₂ (·-·) (signed_band_divisor_expansion u g zq d1 (W:=W))
    (signed_band_divisor_expansion v g zq d1 (W:=W))
  simp only [←sum_sub_distrib,←mul_sub] at expand
  change signedMarkedBand Q B Z D W u g-signedMarkedBand Q B Z D W v g=∑ d ∈ Icc 1 ⌊D⌋₊,F d at expand
  rw [ds,sum_insert (by simp [E])] at expand
  have atone : F 1=signedMarkedBand Q B Z 1 W u g-signedMarkedBand Q B Z 1 W v g := by
    simp [F,B,sharedPrimeTail,signedMarkedBand]
  rw [expand,atone,add_sub_cancel_left]
  have each (d : ℕ) (hd : d∈E) : ‖F d‖/Real.sqrt W≤C*X^((-48:ℝ)/100) := by
    obtain ⟨dp,db⟩ := mem_Ioc.mp hd
    have cap := (show (d:ℝ)≤⌊D⌋₊ by exact_mod_cast db).trans ((Nat.floor_le (by linarith : 0≤D)).trans dx)
    have use := row N d W 1 even x2 wl wh le_rfl (Real.one_le_rpow x1 (by norm_num)) dp
      (cap.trans (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num))) u v hu hv g h hh prim left right unit
    have mu : ‖(μ d:ℂ)‖≤1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d)
    dsimp only [F]; rw [norm_mul,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right mu (by positivity)).trans ((one_mul _).le.trans use)
  calc
    _ ≤ (∑ d ∈ E,‖F d‖)/Real.sqrt W := div_le_div_of_nonneg_right (norm_sum_le ..) (Real.sqrt_nonneg _)
    _ ≤ ∑ _d ∈ E,C*X^((-48:ℝ)/100) := by rw [sum_div]; exact sum_le_sum each
    _ ≤ X^((1:ℝ)/100)*(C*X^((-48:ℝ)/100)) := by
      have card : E.card≤⌊D⌋₊ := by simp [E]
      have c := (show (E.card:ℝ)≤⌊D⌋₊ by exact_mod_cast card).trans ((Nat.floor_le (by linarith : 0≤D)).trans dx)
      simp only [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right c (by positivity)
    _ = _ := by rw [mul_left_comm,←Real.rpow_add xp]; norm_num

#print axioms critical_prime_cutoff_stability

/-- The squared-logarithmic product screen, with the actual Möbius weight and
the input-divisor exclusion, throughout the full critical height window. -/
private lemma screened_tail_comparison :
    ∃ C : ℝ, 0<C ∧ ∀ (N a y : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → ScreenFits X y → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    1<a → (a:ℝ)≤X^((1:ℝ)/100) →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r,l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖(signedMarkedBand Q B Z D W u g-signedMarkedBand Q B Z D W v g)-
      (roughPrimeTail Q Z a y D W u g-roughPrimeTail Q Z a y D W v g)‖/Real.sqrt W≤
      C*X^((-13:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := critical_shared_prime_at_height
  refine ⟨3*C+4006000,by linarith,?_⟩
  intro N a y inst W D X Q Z B even x2 fit wl wh d1 dx ap ax u v hu hv g h hh prim left right unit
  let r := Real.sqrt W
  let M := X^((2:ℝ)/100)*(X^999/r)
  let T := ⌊X^((32:ℝ)/100)*max 1 (W/(N:ℝ)^2)⌋₊
  let U := (sieveProduct (Nat.primesLE y)).divisors.filter (fun d => d≤T)
  let S (z : ZMod N) (d : ℕ) := sharedPrimeTail Q Z d D W z g
  let F (z : ZMod N) := signedMarkedBand Q B Z D W z g
  let R (z : ZMod N) := roughPrimeTail Q Z a y D W z g
  let V (z : ZMod N) (d : ℕ) := (μ d:ℂ)*(S z d-S z (a.lcm d))
  let G (z : ZMod N) := ∑ d ∈ U,V z d
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have wp := (pow_pos xp 1999).trans_le wl
  have rp : 0<r := Real.sqrt_pos.mpr wp
  have mp : 0≤M := by dsimp only [M]; positivity
  have dp : 0≤D := by linarith
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  obtain ⟨tp,tc,short,main⟩ := adaptive_roughness_level X W N x2 scale wl wh
  change 0<T at tp
  change (T:ℝ)≤_ at tc
  change (T:ℝ)*M≤_ at short
  have tq : T≤Q := Nat.le_floor (tc.trans ((Real.rpow_le_rpow_of_exponent_le x1
      (by norm_num : (132:ℝ)/100≤1002)).trans (by norm_num; linarith only [pow_nonneg xp.le 1002])))
  have approx (z : ZMod N) (hz : IsUnit z) : ‖R z-G z‖/r≤2003000*X^((-13:ℝ)/100) :=
    (div_le_div_of_nonneg_right (rough_tail_expansion Q Z a y T X D W z hz g h dp wp
      (critical_tail_cutoff x2 wp wh) tp tq tc fit hh prim right unit) rp.le).trans
        (sieve_cost x2 np wl wh rfl dx tc fit.1 main)
  have bound (b : ℕ) (bp : 1<b) (bc : (b:ℝ)≤X^((198:ℝ)/100)) : ‖S u b-S v b‖/r≤C*M :=
    row N b W D even x2 wl wh d1 dx bp bc u v hu hv g h hh prim left right unit
  have one : 1∈U := by
    have nz : sieveProduct (Nat.primesLE y)≠0 := (Finset.prod_ne_zero_iff.mpr
      (fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero))
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,nz⟩,tp⟩
  have subs : U.erase 1⊆Icc 1 T := by
    intro d hd
    obtain ⟨dv,lt⟩ := mem_filter.mp (mem_of_mem_erase hd)
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors dv,lt⟩
  have rowcost (d : ℕ) (hd : d∈U.erase 1) : ‖V u d-V v d‖/r≤2*C*M := by
    obtain ⟨pos,le⟩ := mem_Icc.mp (subs hd)
    have diff := ne_of_mem_erase hd
    have bp : 1<d := by omega
    have bc := (show (d:ℝ)≤T by exact_mod_cast le).trans tc
    have lcd : a.lcm d≤a*d := Nat.le_of_dvd (Nat.mul_pos (by omega) pos)
      (Nat.lcm_dvd (dvd_mul_right a d) (dvd_mul_left d a))
    have lp := bp.trans_le (Nat.le_of_dvd (Nat.lcm_pos (by omega) pos) (Nat.dvd_lcm_right a d))
    have lc : ((a.lcm d:ℕ):ℝ)≤X^((198:ℝ)/100) := calc
      _ ≤ (a:ℝ)*d := by exact_mod_cast lcd
      _ ≤ X^((1:ℝ)/100)*X^((132:ℝ)/100) := mul_le_mul ax bc (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by rw [←Real.rpow_add xp]; exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
    have b1 := bound d bp (bc.trans (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)))
    have b2 := bound _ lp lc
    have id : V u d-V v d=(μ d:ℂ)*((S u d-S v d)-(S u (a.lcm d)-S v (a.lcm d))) := by dsimp only [V]; ring
    have mu : ‖(μ d:ℂ)‖≤1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d)
    rw [id,norm_mul,mul_div_assoc]
    refine (mul_le_mul_of_nonneg_right mu (by positivity)).trans ?_
    rw [one_mul]
    have tri := div_le_div_of_nonneg_right (norm_sub_le (S u d-S v d) (S u (a.lcm d)-S v (a.lcm d))) rp.le
    rw [add_div] at tri; linarith only [tri,b1,b2]
  let A := ∑ d ∈ U.erase 1,(V u d-V v d)
  have small : ‖A‖/r≤2*C*X^((-16:ℝ)/100) := calc
    _ ≤ (∑ d ∈ U.erase 1, ‖V u d-V v d‖)/r := div_le_div_of_nonneg_right (norm_sum_le ..) rp.le
    _ ≤ ∑ _d ∈ U.erase 1,2*C*M := by rw [sum_div]; exact sum_le_sum rowcost
    _ ≤ (T:ℝ)*(2*C*M) := by
      have card := card_le_card subs
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at card
      simp only [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ ≤ _ := by rw [mul_left_comm (T:ℝ)]; exact mul_le_mul_of_nonneg_left short (by positivity)
  have base := bound a ap (ax.trans (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)))
  have single : M≤X^((-16:ℝ)/100) :=
    (le_mul_of_one_le_left mp (by exact_mod_cast tp : (1:ℝ)≤T)).trans short
  have split : G u-G v=A+(F u-F v)-(S u a-S v a) := by
    dsimp only [G,A]; rw [←sum_sub_distrib,←sum_erase_add _ _ one]
    have atone (z : ZMod N) : V z 1=F z-S z a := by
      simp [V,F,S,B,sharedPrimeTail,signedMarkedBand]
    rw [atone,atone]; ring
  have id : (F u-F v)-(R u-R v)=(S u a-S v a)-A-((R u-G u)-(R v-G v)) := by rw [show (R u-G u)-(R v-G v)=(R u-R v)-(G u-G v) by ring,split]; ring
  change ‖(F u-F v)-(R u-R v)‖/r≤_
  rw [id]
  have tri := div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
    (norm_sub_le (S u a-S v a) A) (norm_sub_le (R u-G u) (R v-G v)))) rp.le
  simp only [add_div] at tri
  have relax := Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (-16:ℝ)/100≤ -13/100)
  nlinarith only [tri,base,small,approx u hu,approx v hv,mul_le_mul_of_nonneg_left (single.trans relax) cp.le,
    mul_le_mul_of_nonneg_left relax cp.le]

/-- The unscreened signed tail at any admissible cutoff can be tested using
only ordinary prime weights on the squared-logarithmically rough product set. -/
private lemma screened_cutoff_one :
    ∃ C : ℝ, 0<C ∧ ∀ (N a y : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → ScreenFits X y → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    1<a → (a:ℝ)≤X^((1:ℝ)/100) →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r,l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖(signedMarkedBand Q B Z D W u g-signedMarkedBand Q B Z D W v g)-
      (roughPrimeTail Q Z a y 1 W u g-roughPrimeTail Q Z a y 1 W v g)‖/Real.sqrt W≤
      C*X^((-13:ℝ)/100) := by
  obtain ⟨C,cp,cut⟩ := critical_prime_cutoff_stability
  obtain ⟨K,kp,sieve⟩ := screened_tail_comparison
  refine ⟨C+K,by linarith,?_⟩
  intro N a y inst W D X Q Z B even x2 fit wl wh d1 dx ap ax u v hu hv g h hh prim left right unit
  let F (d : ℝ) := signedMarkedBand Q B Z d W u g-signedMarkedBand Q B Z d W v g
  let R := roughPrimeTail Q Z a y 1 W u g-roughPrimeTail Q Z a y 1 W v g
  have c := cut N W D even x2 wl wh d1 dx u v hu hv g h hh prim left right unit
  have s := sieve N a y W 1 even x2 fit wl wh le_rfl (Real.one_le_rpow (by linarith) (by norm_num))
    ap ax u v hu hv g h hh prim left right unit
  have tri := div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub (F D) (F 1) R) (Real.sqrt_nonneg W)
  rw [add_div] at tri
  have gain := Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤X) (by norm_num : (-47:ℝ)/100≤ -13/100)
  exact tri.trans ((add_le_add (c.trans (mul_le_mul_of_nonneg_left gain cp.le)) s).trans_eq (by ring))

theorem critical_rough_prime_tail :
    ∃ C : ℝ, 0<C ∧ ∀ (N a : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let y := ⌊(Real.log X/200)^2⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    1<a → (a:ℝ)≤X^((1:ℝ)/100) →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r,l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖(signedMarkedBand Q B Z D W u g-signedMarkedBand Q B Z D W v g)-
      (roughPrimeTail Q Z a y 1 W u g-roughPrimeTail Q Z a y 1 W v g)‖/Real.sqrt W≤
      C*X^((-13:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := screened_cutoff_one
  refine ⟨C,cp,?_⟩
  intro N a inst W D X Q Z y B even x2
  exact row N a y W D even x2 (squared_log_screen x2)

#print axioms critical_rough_prime_tail


private lemma remove_input_divisor {N : ℕ} (Q Z y a : ℕ) (W : ℝ)
    (u : ZMod N) (g : ℝ → ℂ) (ap : 1<a) (ay : a≤y) (wp : 0<W)
    (right : ∀ x,2≤x → g x=0) :
    roughPrimeTail Q Z a y 1 W u g=signedMarkedBand Q ⌊2*W⌋₊ (max Z y) 1 W u g := by
  rw [roughPrimeTail,signed_tail_as_pairs _ _ _ _ _ _ wp right]
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [survivingPairs,markedTailPairs,mem_filter]
  constructor
  · rintro ⟨⟨⟨rect,dt,z,row,cap⟩,_⟩,clean⟩
    have pp := (mem_filter.mp (mem_product.mp rect).1).2.1.pos
    have tp : 1<x.2 := by exact_mod_cast dt
    have gp := tp.trans_le (Nat.le_mul_of_pos_left _ pp)
    refine ⟨rect,dt,max_lt z ?_,row,cap⟩
    by_contra! le
    exact clean _ (Nat.mem_primesLE.mpr ⟨le,Nat.minFac_prime gp.ne'⟩) (Nat.minFac_dvd _)
  · rintro ⟨rect,dt,z,row,cap⟩
    have clean (q : ℕ) (pr : q.Prime) (qy : q≤y) : ¬q∣x.1*x.2 :=
      fun dv => (max_lt_iff.mp z).2.not_ge ((Nat.minFac_le_of_dvd pr.two_le dv).trans qy)
    refine ⟨⟨⟨rect,dt,(max_lt_iff.mp z).1,row,cap⟩,?_⟩,fun q hq =>
      clean q (Nat.mem_primesLE.mp hq).2 (Nat.mem_primesLE.mp hq).1⟩
    intro dv
    exact clean _ (Nat.minFac_prime ap.ne') ((Nat.minFac_le (by omega)).trans ay)
      ((Nat.minFac_dvd a).trans (dv.trans (dvd_mul_left x.2 x.1)))

/-- Every small input, independently of the residue class, is coprime to
each product surviving the common screen. -/
theorem input_screen_product_factors {N Q Z y : ℕ} {W : ℝ} (u : ZMod N) (x : ℕ × ℕ)
    (hx : x∈markedTailPairs Q (max Z y) 1 W u) :
    y<x.2 ∧ y<x.2.minFac ∧ ∀ n : ℕ, 0<n → n≤y → n.Coprime (x.1*x.2) := by
  obtain ⟨_,dt,rough,_,_⟩ := mem_filter.mp hx
  have tp : 1<x.2 := by exact_mod_cast dt
  have prime := Nat.minFac_prime tp.ne'
  have gt := (max_lt_iff.mp rough).2.trans_le (Nat.minFac_le_of_dvd prime.two_le
    ((Nat.minFac_dvd x.2).trans (dvd_mul_left x.2 x.1)))
  refine ⟨gt.trans_le (Nat.le_of_dvd (by omega) (Nat.minFac_dvd x.2)),gt,?_⟩
  intro n np ny
  exact Nat.coprime_of_dvd (fun p pp dn dm => (max_lt_iff.mp rough).2.not_ge
    ((Nat.minFac_le_of_dvd pp.two_le dm).trans ((Nat.le_of_dvd np dn).trans ny)))

#print axioms input_screen_product_factors

/-- A smooth multiple of a surviving prime mark has no short signed representative. -/
theorem input_screen_mark_separation {N : ℕ} [NeZero N] {Q Z y n : ℕ} {W : ℝ} (e : Bool)
    (x : ℕ × ℕ) (np : 0<n) (ny : n≤y)
    (hx : x∈markedTailPairs Q (max Z y) 1 W (if e then (n:ZMod N) else -n)) :
    ∀ (h b : ℕ) (f : Bool), 0<h → (∀ q : ℕ, q.Prime → q∣h → q≤y) →
      (x.1:ZMod N)*h=(if f then (b:ZMod N) else -b) → N≤b*x.2+h*n := by
  obtain ⟨_,dt,_,row,_⟩ := mem_filter.mp hx
  have tp : 1<x.2 := by exact_mod_cast dt
  let q := x.2.minFac
  have prime : q.Prime := Nat.minFac_prime tp.ne'
  have dvd : q∣x.2 := Nat.minFac_dvd _
  have gt := (input_screen_product_factors _ x hx).2.1
  intro h b f hp smooth near
  apply marked_residue_separation x.1 x.2 n h b e f hp np _ row near
  intro tv
  rcases prime.dvd_mul.mp (dvd.trans tv) with dh|dn
  · exact gt.not_ge (smooth q prime dh)
  · exact gt.not_ge ((Nat.le_of_dvd np dn).trans ny)

#print axioms input_screen_mark_separation

open Filter

/-- The whole small-input window fits the same critical sieve budget. -/
private lemma input_window_screen :
    ∀ᶠ N : ℕ in atTop, let X := (N:ℝ)^((1:ℝ)/1000)
      let L := Real.log N
      ScreenFits X ⌊2*(L^2*(Real.log L)^4)⌋₊ := by
  obtain ⟨K,kp,mass⟩ := rankin_sieve_mass ((99:ℝ)/200) (199/400) (by norm_num) (by norm_num)
  have Ltop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small := Ltop.eventually ((isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : 0<(1:ℝ)/100)).bound
    (by norm_num : 0<(1:ℝ)/2))
  have grows := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/40000)).comp Ltop
  filter_upwards [Ltop.eventually_ge_atTop 1,grows.eventually_ge_atTop (1000000*K),
    mixed_labels_fit_power ((1:ℝ)/1000) (by norm_num),small,eventually_ge_atTop (1:ℕ)] with N l1 slack labels little n1
  intro X L
  let y := ⌊2*(L^2*(Real.log L)^4)⌋₊
  change 1≤L at l1
  change 1000000*K≤L^((1:ℝ)/40000) at slack
  change ‖Real.log L^(4:ℝ)‖≤1/2*‖L^((1:ℝ)/100)‖ at little
  have lp : 0<L := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast n1
  have xp : 0<X := Real.rpow_pos_of_pos np _
  have x1 : 1≤X := Real.one_le_rpow (by exact_mod_cast n1) (by norm_num)
  have logX : Real.log X=L/1000 := by dsimp only [X,L]; rw [Real.log_rpow np]; ring
  have yf : (y:ℝ)≤2*(L^2*(Real.log L)^4) := Nat.floor_le (by positivity)
  have cap : (y:ℝ)≤L^((201:ℝ)/100) := by
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.log_nonneg l1) _),abs_of_nonneg (Real.rpow_nonneg lp.le _)] at little
    refine yf.trans (le_trans ?_ (b:=L^2*L^((1:ℝ)/100)) ?_)
    · nlinarith only [mul_le_mul_of_nonneg_left little (sq_nonneg L)]
    · rw [←Real.rpow_natCast L 2,←Real.rpow_add lp]; norm_num
  have exp_bound : Real.exp (K*(y:ℝ)^((199:ℝ)/400))≤X^((1:ℝ)/1000) := by
    have cy := (Real.rpow_le_rpow (Nat.cast_nonneg y) cap (by norm_num : 0≤(199:ℝ)/400))
    rw [←Real.rpow_mul lp.le] at cy
    have product := mul_le_mul_of_nonneg_right slack (Real.rpow_nonneg lp.le ((201:ℝ)/100*(199/400)))
    rw [←Real.rpow_add lp] at product
    norm_num at product
    rw [Real.rpow_def_of_pos xp,logX]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left cy kp.le,product]
  refine ⟨yf.trans ?_,?_⟩
  · change 4*L^2*(Real.log L)^4≤X at labels
    have a : 2*(L^2*(Real.log L)^4)≤X := by
      nlinarith only [labels,mul_nonneg (sq_nonneg L) (pow_nonneg (sq_nonneg (Real.log L)) 2)]
    exact a.trans (by nlinarith only [mul_le_mul_of_nonneg_left x1 xp.le])
  · intro T tp tc S sub large
    have tr : 0<(T:ℝ) := by exact_mod_cast tp
    have raw := mass T y tp (Nat.primesLE y) (fun _ hp => (Nat.mem_primesLE.mp hp).symm) S sub large
    refine raw.trans ?_
    rw [Real.sqrt_eq_rpow,div_le_div_iff₀ (Real.rpow_pos_of_pos tr _) (Real.rpow_pos_of_pos tr _)]
    have split : (T:ℝ)^((1:ℝ)/2)=(T:ℝ)^((1:ℝ)/200)*(T:ℝ)^((99:ℝ)/200) := by
      rw [←Real.rpow_add tr]; norm_num
    rw [split,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have power := Real.rpow_le_rpow tr.le tc (by norm_num : 0≤(1:ℝ)/200)
    rw [←Real.rpow_mul xp.le] at power
    refine (mul_le_mul exp_bound power (by positivity) (by positivity)).trans ?_
    rw [←Real.rpow_add xp]; exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)

private lemma sum_critical_row_errors {C : ℝ} (cp : 0≤C) :
    ∀ᶠ N : ℕ in atTop, let X := (N:ℝ)^((1:ℝ)/1000)
      let A := (Real.log N)^2*(Real.log (Real.log N))^4
      let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
      ∀ (J : Finset ℕ) (E : ℕ → ℕ → ℝ), (∀ j∈J, W j≤X^2001) →
        (∀ j∈J, ∀ n∈Icc 2 ⌊2*A⌋₊, 2≤X → (n:ℝ)≤X^((1:ℝ)/100) → E j n≤C*X^((-13:ℝ)/100)) →
        (∑ j∈J, ∑ n∈Icc 2 ⌊2*A⌋₊,E j n)≤C*X^((-11:ℝ)/100) := by
  have window := mixed_labels_fit_power ((1:ℝ)/100000) (by norm_num)
  filter_upwards [sum_mixed_input_errors cp,sum_mixed_packet_errors cp,window,eventually_ge_atTop (1:ℕ)] with N inputs heights win npos
  intro X A W J E tall rows
  let : NeZero N := ⟨Nat.ne_of_gt npos⟩
  have np : 0<(N:ℝ) := by exact_mod_cast npos
  have xp : 0<X := Real.rpow_pos_of_pos np _
  have scale : X^((1:ℝ)/100)=(N:ℝ)^((1:ℝ)/100000) := by
    dsimp only [X]; rw [←Real.rpow_mul np.le]; norm_num
  have labels : (⌊2*A⌋₊:ℝ)≤X^((1:ℝ)/100) := by
    rw [scale]; refine (Nat.floor_le (by dsimp [A]; positivity)).trans ?_
    dsimp only [A]; nlinarith only [win,mul_nonneg (sq_nonneg (Real.log N)) (pow_nonneg (sq_nonneg (Real.log (Real.log N))) 2)]
  let f := X^((-35:ℝ)/100)
  have fp : 0<f := Real.rpow_pos_of_pos xp _
  have lift := heights J (fun j => ∑ n ∈ Icc 2 ⌊2*A⌋₊,E j n*f) tall
  have each (j) (hj : j∈J) : (∑ n ∈ Icc 2 ⌊2*A⌋₊,E j n*f)≤C*X^((-47:ℝ)/100) := by
    apply inputs
    intro n hn big _
    have one := rows j hj n hn big ((show (n:ℝ)≤⌊2*A⌋₊ by exact_mod_cast (mem_Icc.mp hn).2).trans labels)
    refine (mul_le_mul_of_nonneg_right one fp.le).trans_eq ?_
    change C*X^((-13:ℝ)/100)*X^((-35:ℝ)/100)=C*X^((-48:ℝ)/100)
    rw [mul_assoc,←Real.rpow_add xp]; norm_num
  have total := lift each
  simp_rw [←sum_mul] at total
  change (∑ j ∈ J,∑ n ∈ Icc 2 ⌊2*A⌋₊,E j n)≤_
  apply le_of_mul_le_mul_right (a:=f) _ fp
  refine total.trans_eq ?_
  change C*X^((-46:ℝ)/100)=C*X^((-11:ℝ)/100)*X^((-35:ℝ)/100)
  rw [mul_assoc,←Real.rpow_add xp]; norm_num

/-- Total absolute error across all actual small inputs and critical half-dyadic heights.
The input divisor, classes and test may vary independently by row. -/
theorem mixed_rough_prime_packets :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let A := (Real.log N)^2*(Real.log (Real.log N))^4
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let y := ⌊(Real.log X/200)^2⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (s : ℕ → ℕ → ℕ)
      (u v : ℕ → ℕ → ZMod N) (g h : ℕ → ℕ → ℝ → ℂ),
    (∀ j ∈ J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^((1:ℝ)/100)) →
    (∀ j ∈ J, ∀ n ∈ Icc 2 ⌊2*A⌋₊, 2≤s j n ∧ s j n≤n ∧ IsUnit (u j n) ∧ IsUnit (v j n) ∧
      MemLp (h j n) 2 volume ∧ (∀ l r, l≤r → g j n r-g j n l=∫ x in l..r,h j n x) ∧
      (∀ x, x≤1 → g j n x=0) ∧ (∀ x, 2≤x → g j n x=0) ∧ (∫ x, ‖h j n x‖^2)≤1) →
    (∑ j ∈ J, ∑ n ∈ Icc 2 ⌊2*A⌋₊,
      ‖(signedMarkedBand Q ⌊2*W j⌋₊ Z (D j) (W j) (u j n) (g j n)-
         signedMarkedBand Q ⌊2*W j⌋₊ Z (D j) (W j) (v j n) (g j n))-
       (roughPrimeTail Q Z (s j n) y 1 (W j) (u j n) (g j n)-
        roughPrimeTail Q Z (s j n) y 1 (W j) (v j n) (g j n))‖/Real.sqrt (W j))
      ≤ C*X^((-11:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := critical_rough_prime_tail
  refine ⟨C,cp,?_⟩
  filter_upwards [sum_critical_row_errors cp.le] with N lift
  intro inst X A Q Z y W even J D s u v g h packets tests
  apply lift J _ (fun j hj => (packets j hj).2.1)
  intro j hj n hn big nx
  obtain ⟨sp,sn,hu,hv,hh,prim,left,right,unit⟩ := tests j hj n hn
  obtain ⟨wl,wh,d1,dx⟩ := packets j hj
  exact row N (s j n) (W j) (D j) even big wl wh d1 dx sp ((by exact_mod_cast sn : (s j n:ℝ)≤n).trans nx)
    (u j n) (v j n) hu hv (g j n) (h j n) hh prim left right unit

#print axioms mixed_rough_prime_packets

/-- Uniform comparison in any two unit classes to a single small-input-independent count. -/
theorem critical_common_input_row :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let A := (Real.log N)^2*(Real.log (Real.log N))^4
    let B := ⌊2*W⌋₊
    let Y := max Z ⌊2*A⌋₊
    Even N → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r,l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖(signedMarkedBand Q B Z D W u g-signedMarkedBand Q B Z D W v g)-
      (signedMarkedBand Q B Y 1 W u g-signedMarkedBand Q B Y 1 W v g)‖/Real.sqrt W≤C*X^((-13:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := screened_cutoff_one
  refine ⟨C,cp,?_⟩
  let cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have lx := Real.tendsto_log_atTop.comp cast
  filter_upwards [input_window_screen,(Real.tendsto_log_atTop.comp lx).eventually_ge_atTop 1,
    lx.eventually_ge_atTop 1,((tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp cast).eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/100000)).comp cast).eventually_ge_atTop 2] with N fit ll l1 x2 a2
  intro inst W D X Q Z A B Y even wl wh d1 dx u v hu hv g h hh prim left right unit
  change 1≤Real.log N at l1
  change 1≤Real.log (Real.log N) at ll
  change 2≤X at x2
  have twoA : 2≤⌊2*A⌋₊ := Nat.le_floor (by
    have one := one_le_mul_of_one_le_of_one_le (one_le_pow₀ l1 (n:=2)) (one_le_pow₀ ll (n:=4))
    dsimp only [A]; push_cast; linarith only [one])
  have ax : ((2:ℕ):ℝ)≤X^((1:ℝ)/100) := by
    dsimp only [X]; rw [←Real.rpow_mul (Nat.cast_nonneg _)]; norm_num at a2 ⊢; exact a2
  have wp := (pow_pos (by linarith : 0<X) 1999).trans_le wl
  have e := row N 2 ⌊2*A⌋₊ W D even x2 fit wl wh d1 dx (by decide) ax u v hu hv g h hh prim left right unit
  rwa [remove_input_divisor _ _ _ _ _ _ _ (by decide : 1<2) twoA wp right,
    remove_input_divisor _ _ _ _ _ _ _ (by decide : 1<2) twoA wp right] at e

#print axioms critical_common_input_row

/-- One positive count for every small label throughout the critical height range. -/
theorem mixed_input_screen_packets :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let A := (Real.log N)^2*(Real.log (Real.log N))^4
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let y := ⌊2*A⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ)
      (u v : ℕ → ℕ → ZMod N) (g h : ℕ → ℕ → ℝ → ℂ),
    (∀ j ∈ J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^((1:ℝ)/100)) →
    (∀ j ∈ J, ∀ n ∈ Icc 2 ⌊2*A⌋₊, IsUnit (u j n) ∧ IsUnit (v j n) ∧
      MemLp (h j n) 2 volume ∧ (∀ l r, l≤r → g j n r-g j n l=∫ x in l..r,h j n x) ∧
      (∀ x, x≤1 → g j n x=0) ∧ (∀ x, 2≤x → g j n x=0) ∧ (∫ x, ‖h j n x‖^2)≤1) →
    (∑ j ∈ J, ∑ n ∈ Icc 2 ⌊2*A⌋₊,
      ‖(signedMarkedBand Q ⌊2*W j⌋₊ Z (D j) (W j) (u j n) (g j n)-
         signedMarkedBand Q ⌊2*W j⌋₊ Z (D j) (W j) (v j n) (g j n))-
       (signedMarkedBand Q ⌊2*W j⌋₊ (max Z y) 1 (W j) (u j n) (g j n)-
        signedMarkedBand Q ⌊2*W j⌋₊ (max Z y) 1 (W j) (v j n) (g j n))‖/Real.sqrt (W j))
      ≤ C*X^((-11:ℝ)/100) := by
  obtain ⟨C,cp,allRows⟩ := critical_common_input_row
  refine ⟨C,cp,?_⟩
  filter_upwards [sum_critical_row_errors cp.le,allRows] with N lift row
  intro inst X A Q Z y W even J D u v g h packets tests
  apply lift J _ (fun j hj => (packets j hj).2.1)
  intro j hj n hn _ _
  obtain ⟨hu,hv,hh,prim,left,right,unit⟩ := tests j hj n hn
  obtain ⟨wl,wh,d1,dx⟩ := packets j hj
  exact row (W j) (D j) even wl wh d1 dx (u j n) (v j n) hu hv (g j n) (h j n) hh prim left right unit

#print axioms mixed_input_screen_packets


private lemma tested_norm_stability (A B : (ℝ → ℂ) → ℂ) {r E M : ℝ} (rp : 0<r)
    (approx : ∀ g,packetEnergyTest g → ‖A g-B g‖/r≤E)
    (cap : ∀ g,packetEnergyTest g → ‖B g‖/r≤M) :
    |sSup {v : ℝ | ∃ g,packetEnergyTest g ∧ v=‖A g‖/r}-
     sSup {v : ℝ | ∃ g,packetEnergyTest g ∧ v=‖B g‖/r}|≤E := by
  let V (F : (ℝ → ℂ) → ℂ) := {v : ℝ | ∃ g,packetEnergyTest g ∧ v=‖F g‖/r}
  have test : packetEnergyTest 0 := ⟨0,MemLp.zero,by simp,by simp,by simp,by simp⟩
  have ne (F) : (V F).Nonempty := ⟨_,0,test,rfl⟩
  have dist (g) (hg : packetEnergyTest g) : |‖A g‖/r-‖B g‖/r|≤E := by
    rw [←sub_div,abs_div,abs_of_pos rp]
    exact (div_le_div_of_nonneg_right (abs_norm_sub_norm_le ..) rp.le).trans (approx g hg)
  have bb : BddAbove (V B) := ⟨M,by rintro _ ⟨g,hg,rfl⟩; exact cap g hg⟩
  have ab : BddAbove (V A) := ⟨M+E,by rintro _ ⟨g,hg,rfl⟩; linarith only [(abs_le.mp (dist g hg)).2,cap g hg]⟩
  have high : sSup (V A)≤sSup (V B)+E := by
    apply csSup_le (ne A); rintro _ ⟨g,hg,rfl⟩
    have l := le_csSup bb (show ‖B g‖/r∈V B from ⟨g,hg,rfl⟩)
    linarith only [l,(abs_le.mp (dist g hg)).2]
  have low : sSup (V B)≤sSup (V A)+E := by
    apply csSup_le (ne B); rintro _ ⟨g,hg,rfl⟩
    have l := le_csSup ab (show ‖A g‖/r∈V A from ⟨g,hg,rfl⟩)
    linarith only [l,(abs_le.mp (dist g hg)).1]
  change |sSup (V A)-sSup (V B)|≤E
  exact abs_le.mpr ⟨by linarith only [low],by linarith only [high]⟩

lemma screened_norm_error {N Q Z Y : ℕ} {W D e : ℝ} (wp : 0<W)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (hc : ∀ n∈I,‖c n‖≤1)
    (row : ∀ n∈I, ∀ g,packetEnergyTest g →
      ‖(signedMarkedBand Q ⌊2*W⌋₊ Z D W (u n) g-signedMarkedBand Q ⌊2*W⌋₊ Z D W (v n) g)-
       (signedMarkedBand Q ⌊2*W⌋₊ Y 1 W (u n) g-signedMarkedBand Q ⌊2*W⌋₊ Y 1 W (v n) g)‖/Real.sqrt W≤e) :
    |signedPacketNorm Q ⌊2*W⌋₊ Z D W I c u v-signedPacketNorm Q ⌊2*W⌋₊ Y 1 W I c u v|≤∑ _n∈I,e := by
  let B := ⌊2*W⌋₊
  let size (z : ZMod N) := ((markedTailPairs Q Y 1 W z).card:ℝ)*(2*1*Real.log B)
  let r := Real.sqrt W
  have rp : 0<r := Real.sqrt_pos.mpr wp
  apply tested_norm_stability (r:=r) (M:=(∑ n∈I,‖c n‖*(size (u n)+size (v n)))/r) _ _ rp
  · intro g hg
    rw [←sum_sub_distrib]; simp_rw [←mul_sub]
    refine (div_le_div_of_nonneg_right (norm_sum_le ..) rp.le).trans ?_
    rw [sum_div]; apply sum_le_sum; intro n hn
    rw [norm_mul,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (hc n hn) (by positivity)).trans ((one_mul _).le.trans (row n hn g hg))
  · intro g hg
    obtain ⟨h,hh,prim,_,right,unit⟩ := hg
    have cap (z : ZMod N) : ‖signedMarkedBand Q B Y 1 W z g‖≤size z := by
      rw [signed_tail_as_pairs Q Y 1 W z g wp right]
      refine (norm_sum_le ..).trans ((sum_le_sum (fun _ hx => marked_pair_weight_bound g h hh prim right unit wp
        (by norm_num : (0:ℝ)≤1) hx)).trans_eq ?_)
      simp [size,B,nsmul_eq_mul]
    apply div_le_div_of_nonneg_right _ rp.le
    refine (norm_sum_le ..).trans (sum_le_sum (fun n _ => ?_))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (cap _) (cap _))) (norm_nonneg _)

#print axioms screened_norm_error

/-- The critical operator with any admissible Möbius cutoff is approximated in
energy norm by one table of log-prime masses screened at the entire input window. -/
theorem mixed_input_screen_cell_norms :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let L := Real.log N
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊L/400000⌋₊
    let y := ⌊2*(L^2*(Real.log L)^4)⌋₊
    let I := Icc 2 y
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    let H (j : ℕ) := ⌊Real.sqrt (W j)/L^12⌋₊
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (c : ℕ → ℕ → ℂ) (u v : ℕ → ℕ → ZMod N),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^((1:ℝ)/100)) →
    (∀ j∈J, ∀ n∈I, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n)) →
    (∑ j∈J, |signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) I (c j) (u j) (v j)-
      productCellNorm Q (max Z y) (H j) 1 (W j) I (c j) (u j) (v j)|)≤
      C*X^((-11:ℝ)/100)+352/L^4 := by
  obtain ⟨C,cp,rows⟩ := critical_common_input_row
  refine ⟨C,cp,?_⟩
  let cutoff (N : ℕ) := max ⌊Real.log N/400000⌋₊ ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
  filter_upwards [rows,sum_critical_row_errors cp.le,mixed_product_cell_packets cutoff] with N row lift cells
  intro inst L X Q Z y I W H even J D c u v packets items
  have rounded := (cells J c u v (fun j hj => ⟨(packets j hj).1,(packets j hj).2.1⟩)
    (fun j hj n hn => (items j hj n hn).1)).2
  let orig (j : ℕ) := signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) I (c j) (u j) (v j)
  let pos (j : ℕ) := signedPacketNorm Q ⌊2*W j⌋₊ (max Z y) 1 (W j) I (c j) (u j) (v j)
  let grid (j : ℕ) := productCellNorm Q (max Z y) (H j) 1 (W j) I (c j) (u j) (v j)
  let e := C*X^((-13:ℝ)/100)
  have cost (j) (hj : j∈J) : |orig j-pos j|≤∑ _n∈I,e := by
    obtain ⟨wl,wh,d1,dx⟩ := packets j hj
    apply screened_norm_error (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) I (c j) (u j) (v j)
      (fun n hn => (items j hj n hn).1)
    intro n hn g hg
    obtain ⟨h,hh,prim,left,right,unit⟩ := hg
    exact row (W j) (D j) even wl wh d1 dx (u j n) (v j n) (items j hj n hn).2.1 (items j hj n hn).2.2
      g h hh prim left right unit
  change (∑ j∈J, |orig j-grid j|)≤_
  have exactCost := lift J (fun _ _ => e) (fun j hj => (packets j hj).2.1) (by intros; exact le_rfl)
  refine (sum_le_sum (fun j _ => abs_sub_le (orig j) (pos j) (grid j))).trans ?_
  rw [sum_add_distrib]
  exact add_le_add ((sum_le_sum cost).trans exactCost) rounded

#print axioms mixed_input_screen_cell_norms

end HypothesisS
