module

public import PrimeGrid

/-! Möbius expansion of the rough cofactor in the two-class critical prime band. -/
public section
open Finset MeasureTheory ArithmeticFunction
open scoped Interval ArithmeticFunction.Moebius
namespace HypothesisS

private noncomputable def sample {N : ℕ} (p t : ℕ) (W : ℝ) (u : ZMod N) (g : ℝ → ℂ) : ℂ :=
  if (p:ZMod N)*t=u then g ((p:ℝ)*t/W) else 0

/-- The rough cofactor row with an additional prescribed divisor. -/
@[expose] noncomputable def roughDivisorGrid {N : ℕ} (R U F d : ℕ) (W : ℝ) (u : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ p ∈ (Ioc R U).filter (fun p => p.Prime ∧ p.Coprime N), (Real.log p:ℂ)*
    ∑ t ∈ (range (criticalGridEnd N R 1 W)).filter (fun t : ℕ => 1<t ∧ d∣t ∧ t.Coprime F ∧ (p:ZMod N)*t=u),
      g ((p:ℝ)*t/W)

/-- The original prime class count with the cofactor coprimality condition. -/
@[expose] noncomputable def roughPrimeGrid {N : ℕ} (R U F : ℕ) (W : ℝ) (u : ZMod N) (g : ℝ → ℂ) : ℂ :=
  roughDivisorGrid R U F 1 W u g

private lemma sample_tail {N R p d k : ℕ} [NeZero N] {W : ℝ} (u : ZMod N) (g : ℝ → ℂ)
    (rp : 0<R) (pr : R≤p) (dp : 0<d) (wp : 0<W) (right : ∀ x, 2≤x → g x=0)
    (hk : criticalGridEnd N R d W≤k) : sample p (d*k) W u g=0 := by
  unfold sample; split_ifs
  · apply right; apply (le_div_iff₀ wp).mpr
    have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have rd : 0<(R:ℝ)*d*N := by positivity
    have h := (div_le_iff₀ rd).mp (Nat.le_ceil (2*W/((R:ℝ)*d*N)))
    have bound : (⌈2*W/((R:ℝ)*d*N)⌉₊:ℝ)*N≤k := by
      simpa only [criticalGridEnd,Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr hk
    have comp := mul_le_mul (show (R:ℝ)≤p by exact_mod_cast pr)
      (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg d)) (by positivity) (by positivity)
    push_cast; nlinarith only [comp,h]
  · rfl

private lemma same_tails (D T : ℕ) (f : ℕ → ℂ)
    (zd : ∀ k, D≤k → f k=0) (zt : ∀ k, T≤k → f k=0) :
    ∑ k ∈ range D,f k=∑ k ∈ range T,f k := by
  rcases le_total D T with h|h
  · apply sum_subset (range_mono h); intro k _ hk; exact zd k (by simpa using hk)
  · symm; apply sum_subset (range_mono h); intro k _ hk; exact zt k (by simpa using hk)

private lemma multiples_row (D d : ℕ) (dp : 0<d) (f : ℕ → ℂ) (tail : ∀ t, D≤t → f t=0) :
    ∑ t ∈ (range D).filter (fun t => d∣t), f t=∑ k ∈ range D,f (d*k) := by
  let S := (range D).filter (fun k => d*k<D)
  calc
    _ = ∑ k ∈ S,f (d*k) := by
      apply sum_bij' (fun t _ => t/d) (fun k _ => d*k)
      · intro t ht; obtain ⟨hm,dv⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self ..).trans_lt (mem_range.mp hm)),
          (Nat.mul_div_cancel' dv).trans_lt (mem_range.mp hm)⟩
      · intro k hk; exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hk).2,dvd_mul_right ..⟩
      · intro t ht; exact Nat.mul_div_cancel' (mem_filter.mp ht).2
      · intro k _; exact Nat.mul_div_cancel_left _ dp
      · intro t ht; rw [Nat.mul_div_cancel' (mem_filter.mp ht).2]
    _ = _ := by
      apply sum_subset (filter_subset _ _); intro k hk no
      exact tail _ (le_of_not_gt (fun lt => no (mem_filter.mpr ⟨hk,lt⟩)))

theorem rough_divisor_expand (d₀ : ℕ) (d₀p : 0<d₀) {N R U F : ℕ} [NeZero N] {W : ℝ} (u : ZMod N) (g : ℝ → ℂ)
    (fp : 0<F) (rp : 0<R) (wp : 0<W) (uw : (U:ℝ)≤W ∨ 1<d₀) (left : ∀ x, x≤1 → g x=0) (right : ∀ x, 2≤x → g x=0) :
    roughDivisorGrid R U F d₀ W u g=∑ d ∈ F.divisors, (μ d:ℂ)*criticalPrimeGrid R U (d₀.lcm d) W u g := by
  classical
  unfold roughDivisorGrid criticalPrimeGrid
  conv_rhs => enter [2,d]; rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro p hp
  have pr := (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  let D := criticalGridEnd N R 1 W
  let f := fun t => sample p t W u g
  have tail (t : ℕ) (ht : D≤t) : f t=0 := by
    simpa [f] using sample_tail u g rp pr (by decide : 0<1) wp right ht
  have one (d : ℕ) (dp : 0<d) :
      (∑ k ∈ (range (criticalGridEnd N R d W)).filter (fun k : ℕ => (d:ZMod N)*p*k=u),g ((p:ℝ)*(k*(d/W)))) =
      ∑ t ∈ (range D).filter (fun t => d∣t),f t := by
    rw [multiples_row D d dp f tail,sum_filter]
    calc
      _ = ∑ k ∈ range (criticalGridEnd N R d W),f (d*k) := by
        apply sum_congr rfl; intro k _
        dsimp only [f,sample]; push_cast
        rw [show (d:ZMod N)*p*k=p*(d*k) by ring]; split_ifs
        · congr 1; ring
        · rfl
      _ = _ := same_tails _ _ _ (fun k hk => sample_tail u g rp pr dp wp right hk)
        (fun k hk => tail _ (hk.trans (Nat.le_mul_of_pos_left k dp)))
  conv_rhs => enter [2,d]; rw [mul_left_comm]
  rw [← mul_sum]; congr 1
  calc
    _ = ∑ t ∈ range D, (if d₀∣t ∧ t.Coprime F then (1:ℂ) else 0)*f t := by
      rw [sum_filter]; apply sum_congr rfl; intro t _
      dsimp only [f,sample]
      by_cases ht : 1<t
      · simp only [ht,true_and]; split_ifs <;> simp_all
      · rcases uw with cap|large
        · have t1 : (t:ℝ)≤1 := by exact_mod_cast (le_of_not_gt ht)
          have pu : (p:ℝ)≤U := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
          have h := (mul_le_of_le_one_right (Nat.cast_nonneg p) t1).trans (pu.trans cap)
          simp [ht,left _ ((div_le_one wp).mpr h)]
        · by_cases zero : t=0
          · simp [zero,left 0 (by norm_num)]
          · have no : ¬d₀∣t := fun dv => (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) dv).not_gt (by omega)
            simp [ht,no]
    _ = ∑ t ∈ range D, ∑ d ∈ F.divisors, (μ d:ℂ)*(if (d₀.lcm d)∣t then f t else 0) := by
      apply sum_congr rfl; intro t _
      by_cases dv : d₀∣t
      · simp only [Nat.lcm_dvd_iff,dv,true_and]
        have eq : (if t.Coprime F then (1:ℂ) else 0) = ∑ d ∈ F.divisors.filter (fun d => d∣t),(μ d:ℂ) := by
          rw [← Int.cast_sum,coprime_sum F t fp]; split_ifs <;> simp
        rw [eq,sum_mul,sum_filter]; apply sum_congr rfl; intro d _; split_ifs <;> simp
      · simp [Nat.lcm_dvd_iff,dv]
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro d hd
      rw [one _ (Nat.lcm_pos d₀p (Nat.pos_of_mem_divisors hd)),sum_filter,mul_sum]

#print axioms rough_divisor_expand

lemma nonunit_grid {N : ℕ} (R U d : ℕ) (W : ℝ) (u : ZMod N) (g : ℝ → ℂ)
    (hu : IsUnit u) (bad : ¬d.Coprime N) : criticalPrimeGrid R U d W u g=0 := by
  unfold criticalPrimeGrid
  apply sum_eq_zero; intro p _
  have empty : ((range (criticalGridEnd N R d W)).filter (fun t : ℕ => (d:ZMod N)*p*t=u))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro t ht
    have eq := (mem_filter.mp ht).2
    rw [← eq] at hu
    exact bad ((ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)))
  rw [empty,sum_empty,mul_zero]

#print axioms nonunit_grid

/-- The second alternative starts above the modulus so one cofactor
period suffices for all the prescribed divisors. -/
abbrev InPrimeGridRange (N R U : ℕ) (X : ℝ) : Prop :=
  InCriticalPrimeRange N U X ∨ Even N ∧ 8≤X ∧ X^1002≤R ∧ (U:ℝ)≤2*X^1064

/-- Prescribing k in the rough cofactor costs at most F divisor rows,
provided every possible lcm is within the physical grid estimate. -/
theorem divisor_prime_grid_of_range :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U F k : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^1999≤W → W≤X^2001 → X^999≤R → R≤U → InPrimeGridRange N R U X →
    0<F → 0<k → (k:ℝ)*F≤X → ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖roughDivisorGrid R U F k W a g-roughDivisorGrid R U F k W z g‖/Real.sqrt W ≤ F*(C/Real.sqrt X) := by
  obtain ⟨C₀,c₀,main⟩ := energy_prime_grid_of_range
  obtain ⟨C₁,c₁,wide⟩ := wide_energy_prime_grid
  let C := max C₀ C₁
  have cp : 0<C := c₀.trans_le (le_max_left ..)
  refine ⟨C,cp,?_⟩
  intro N R U F k inst W X x2 wl wh rl ru ux fp kp kF a z ua uz g v hv prim left right unit
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have wp : 0<W := (pow_pos xp _).trans_le wl
  have rp : 0<R := by exact_mod_cast (pow_pos xp _).trans_le rl
  let A (d : ℕ) := criticalPrimeGrid R U (k.lcm d) W a g-criticalPrimeGrid R U (k.lcm d) W z g
  have bound (d : ℕ) (hd : d∈F.divisors) : ‖(μ d:ℂ)*A d‖/Real.sqrt W≤C/Real.sqrt X := by
    have dF := Nat.le_of_dvd fp (Nat.dvd_of_mem_divisors hd)
    have dp := Nat.pos_of_mem_divisors hd
    have upper : (k.lcm d:ℝ)≤X := by
      have div := Nat.lcm_dvd (dvd_mul_right k d) (dvd_mul_left d k)
      have le := (Nat.le_of_dvd (Nat.mul_pos kp dp) div).trans (Nat.mul_le_mul_left k dF)
      exact (show (k.lcm d:ℝ)≤(k:ℝ)*F by exact_mod_cast le).trans kF
    by_cases co : (k.lcm d).Coprime N
    · have h : ‖A d‖/Real.sqrt W≤C/Real.sqrt X := by
        rcases ux with short | ⟨en,x8,high,cap⟩
        · exact (main N R U (k.lcm d) W x2 wl wh rl ru short (Nat.lcm_pos kp dp) upper co
            a z ua uz g v hv prim left right unit).trans
            (div_le_div_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
        · exact (wide N R U (k.lcm d) W en x8 wl wh high ru cap (Nat.lcm_pos kp dp) upper co
            a z ua uz g v hv prim left right unit).trans
            (div_le_div_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))
      rw [norm_mul]; refine le_trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)) h
      exact (mul_le_mul_of_nonneg_right (show ‖(μ d:ℂ)‖≤1 by
        rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d)) (norm_nonneg _)).trans_eq (one_mul _)
    · simp only [A,nonunit_grid R U (k.lcm d) W a g ua co,nonunit_grid R U (k.lcm d) W z g uz co,
        sub_self,mul_zero,norm_zero,zero_div]; positivity
  have cap : (U:ℝ)≤2*X^1064 := by
    rcases ux with (h | ⟨_,h⟩) | ⟨_,_,_,h⟩
    · exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (by decide)) (by norm_num))
    · exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (by decide)) (by norm_num))
    · exact h
  have uw : (U:ℝ)≤W := cap.trans (((mul_le_mul_of_nonneg_right x2 (pow_nonneg xp.le 1064)).trans_eq
    (show X*X^1064=X^1065 by ring)).trans ((pow_le_pow_right₀ x1 (by decide : 1065≤1999)).trans wl))
  rw [rough_divisor_expand k kp a g fp rp wp (.inl uw) left right,rough_divisor_expand k kp z g fp rp wp (.inl uw) left right,← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ (∑ d ∈ F.divisors,‖(μ d:ℂ)*A d‖)/Real.sqrt W :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ ≤ F.divisors.card*(C/Real.sqrt X) := by
      rw [sum_div]; exact (sum_le_sum bound).trans_eq (by simp)
    _ ≤ F*(C/Real.sqrt X) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.card_divisors_le_self F) (by positivity)

#print axioms divisor_prime_grid_of_range

private lemma rough_grid_of_range :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U F : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^1999≤W → W≤X^2001 → X^999≤R → R≤U → InCriticalPrimeRange N U X →
    0<F → (F:ℝ)≤X^((1:ℝ)/100) → ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖roughPrimeGrid R U F W a g-roughPrimeGrid R U F W z g‖/Real.sqrt W ≤ C*X^((-49:ℝ)/100) := by
  obtain ⟨C,cp,h⟩ := divisor_prime_grid_of_range
  refine ⟨C,cp,?_⟩
  intro N R U F inst W X x2 wl wh rl ru ux fp fx a z ua uz g v hv prim left right unit
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have fX : (F:ℝ)≤X := fx.trans (by simpa using Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (1:ℝ)/100≤1))
  have e := h N R U F 1 W x2 wl wh rl ru (.inl ux) fp (by decide) (by simpa only [Nat.cast_one,one_mul] using fX) a z ua uz g v hv prim left right unit
  have cost := mul_le_mul_of_nonneg_right fx (by positivity : 0≤C/Real.sqrt X)
  have rate : X^((1:ℝ)/100)*(C/Real.sqrt X)=C*X^((-49:ℝ)/100) := by
    rw [Real.sqrt_eq_rpow,show (-49:ℝ)/100=1/100-1/2 by norm_num,Real.rpow_sub xp]; ring
  simpa [roughDivisorGrid,roughPrimeGrid] using e.trans (cost.trans_eq rate)

theorem critical_rough_prime_grid :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U F : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^1999≤W → W≤X^2001 → X^999≤R → R≤U → (U:ℝ)≤2*X^1001 →
    0<F → (F:ℝ)≤X^((1:ℝ)/100) → ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖roughPrimeGrid R U F W a g-roughPrimeGrid R U F W z g‖/Real.sqrt W ≤ C*X^((-49:ℝ)/100) := by
  obtain ⟨C,cp,h⟩ := rough_grid_of_range
  exact ⟨C,cp,fun N R U F inst W x2 wl wh rl ru cap => h N R U F W x2 wl wh rl ru (.inl cap)⟩

#print axioms critical_rough_prime_grid

theorem even_rough_prime_grid :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U F : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    Even N → 2≤X → X^1999≤W → W≤X^2001 → X^999≤R → R≤U → (U:ℝ)≤2*X^1002 →
    0<F → (F:ℝ)≤X^((1:ℝ)/100) → ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖roughPrimeGrid R U F W a g-roughPrimeGrid R U F W z g‖/Real.sqrt W ≤ C*X^((-49:ℝ)/100) := by
  obtain ⟨C,cp,h⟩ := rough_grid_of_range
  exact ⟨C,cp,fun N R U F inst W even x2 wl wh rl ru cap => h N R U F W x2 wl wh rl ru (.inr ⟨even,cap⟩)⟩

#print axioms even_rough_prime_grid

private lemma mark_window (e : ℕ) (W X : ℝ) (x2 : 2≤X) (wl : X^1999≤W) (wh : W≤X^2001) :
    let P := X^((1:ℝ)/100)*Real.sqrt W
    let Q := ⌊2*X^(1001+e)⌋₊
    X^999≤(⌊P⌋₊:ℝ) ∧ ⌊P⌋₊≤Q ∧ P*X^((49:ℝ)/100)*X^e≤Q := by
  intro P Q
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  have mark1 := Real.one_le_rpow x1 (by norm_num : 0≤(1:ℝ)/100)
  have gain1 := Real.one_le_rpow x1 (by norm_num : 0≤(49:ℝ)/100)
  have posP : 0≤P := by dsimp only [P]; positivity
  have grow : P*X^((49:ℝ)/100)≤X^1001 := by
    calc
      _ = Real.sqrt W*X^((1:ℝ)/2) := by
        dsimp only [P]; rw [show (1:ℝ)/2=1/100+49/100 by norm_num,Real.rpow_add xp]; ring
      _ ≤ Real.sqrt (X^2001)*Real.sqrt X := by rw [Real.sqrt_eq_rpow X]; gcongr
      _ = X^1001 := by
        rw [← Real.sqrt_mul (pow_nonneg xp.le _),show X^2001*X=(X^1001)^2 by ring,Real.sqrt_sq (pow_nonneg xp.le _)]
  have pcap := (le_mul_of_one_le_right posP gain1).trans grow
  have grow' : P*X^((49:ℝ)/100)*X^e≤X^(1001+e) :=
    (mul_le_mul_of_nonneg_right grow (pow_nonneg xp.le _)).trans_eq (pow_add ..).symm
  have mono := pow_le_pow_right₀ x1 (Nat.le_add_right 1001 e)
  have qfloor := Nat.lt_floor_add_one (2*X^(1001+e))
  have qbig : 2≤X^1001 := x2.trans (by simpa using pow_le_pow_right₀ x1 (by decide : 1≤1001))
  have xbig : 4≤X^999 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) x2 2
    exact (by norm_num at h; exact h : 4≤X^2).trans (pow_le_pow_right₀ x1 (by decide : 2≤999))
  have root : 5/4*(X^999)≤Real.sqrt W := by
    apply (Real.le_sqrt (by positivity) wp.le).mpr
    calc
      _ = (25/16)*(X^999)^2 := by ring
      _ ≤ X*(X^999)^2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = X^1999 := by ring
      _ ≤ _ := wl
  have pbig : X^999+1≤P := (by linarith only [xbig,root] : X^999+1≤Real.sqrt W).trans
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) mark1)
  have pf := Nat.lt_floor_add_one P
  exact ⟨by linarith only [pbig,pf],Nat.floor_mono (pcap.trans (by linarith only [qbig,mono])),
    by dsimp only [Q]; linarith only [grow',qfloor,qbig,mono]⟩

/-- The original critical-height mark cutoff and its replacement.
The first conclusion quantifies how far the new endpoint extends. -/
private lemma mark_cutoff_at (e : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (N F : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let P := X^((1:ℝ)/100)*Real.sqrt W
    let Q := ⌊2*X^(1001+e)⌋₊
    (e=0 ∨ Even N ∧ e=1) → 2≤X → X^1999≤W → W≤X^2001 → 0<F → (F:ℝ)≤X^((1:ℝ)/100) →
    P*X^((49:ℝ)/100)*X^e≤Q ∧ ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖roughPrimeGrid ⌊P⌋₊ Q F W a g-roughPrimeGrid ⌊P⌋₊ Q F W z g‖/Real.sqrt W≤C*X^((-49:ℝ)/100) := by
  obtain ⟨C,cp,main⟩ := rough_grid_of_range
  refine ⟨C,cp,?_⟩
  intro N F inst W X P Q valid x2 wl wh fp fx
  obtain ⟨rl,ru,gain⟩ := mark_window e W X x2 wl wh
  have admiss : InCriticalPrimeRange N Q X := by
    rcases valid with rfl|⟨even,rfl⟩
    · exact .inl (Nat.floor_le (by positivity))
    · exact .inr ⟨even,Nat.floor_le (by positivity)⟩
  exact ⟨gain, main N ⌊P⌋₊ Q F W x2 wl wh rl ru admiss fp fx⟩

theorem critical_mark_cutoff :
    ∃ C : ℝ, 0<C ∧ ∀ (N F : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let P := X^((1:ℝ)/100)*Real.sqrt W
    let Q := ⌊2*X^1001⌋₊
    2≤X → X^1999≤W → W≤X^2001 → 0<F → (F:ℝ)≤X^((1:ℝ)/100) →
    P*X^((49:ℝ)/100)≤Q ∧ ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖roughPrimeGrid ⌊P⌋₊ Q F W a g-roughPrimeGrid ⌊P⌋₊ Q F W z g‖/Real.sqrt W≤C*X^((-49:ℝ)/100) := by
  obtain ⟨C,cp,h⟩ := mark_cutoff_at 0
  exact ⟨C,cp,fun N F inst W x2 wl wh fp fx => by simpa using h N F W (.inl rfl) x2 wl wh fp fx⟩

#print axioms critical_mark_cutoff

/-- The unique-prime count on the discarded band, testing the least prime
factor of the entire product and requiring a nontrivial cofactor. -/
@[expose] noncomputable def criticalMarkedBand {N : ℕ} (R U Z : ℕ) (W : ℝ) (u : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ p ∈ (Ioc R U).filter (fun p => p.Prime ∧ p.Coprime N), (Real.log p:ℂ)*
    ∑ t ∈ (range (criticalGridEnd N R 1 W)).filter (fun t : ℕ => 1<t ∧ Z<(p*t).minFac ∧ (p:ZMod N)*t=u),
      g ((p:ℝ)*t/W)

lemma rough_primorial_iff (m Z : ℕ) (hm : 1<m) :
    m.Coprime (primorial Z) ↔ Z<m.minFac := by
  constructor
  · intro hc; by_contra! hz
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨m.minFac,Nat.minFac_prime (by omega),
      Nat.minFac_dvd m,(Nat.minFac_prime (by omega : m≠1)).dvd_primorial_iff.mpr hz⟩) hc
  · intro hz; by_contra hc
    obtain ⟨q,hq,dq,qZ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (not_lt_of_ge (hq.dvd_primorial_iff.mp qZ)) (hz.trans_le (Nat.minFac_le_of_dvd hq.two_le dq))

#print axioms rough_primorial_iff

private lemma marked_rough {N R U Z : ℕ} (W : ℝ) (u : ZMod N) (g : ℝ → ℂ) (zr : Z≤R) :
    criticalMarkedBand R U Z W u g=roughPrimeGrid R U (primorial Z) W u g := by
  unfold criticalMarkedBand roughPrimeGrid roughDivisorGrid
  apply sum_congr rfl; intro p hp; congr 1
  apply sum_congr _ (fun _ _ => rfl); apply filter_congr; intro t _
  have prime := (mem_filter.mp hp).2.1
  have zp := zr.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
  have pc := prime.coprime_iff_not_dvd.mpr (fun dv => zp.not_ge (prime.dvd_primorial_iff.mp dv))
  by_cases ht : 1<t
  · have pt := ht.trans_le (Nat.le_mul_of_pos_left t prime.pos)
    simp only [ht,true_and,← rough_primorial_iff _ _ pt,Nat.coprime_mul_iff_left,one_dvd]; tauto
  · simp [ht]

lemma mark_sieve_parameters (N : ℕ) [NeZero N] (W : ℝ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let P := X^((1:ℝ)/100)*Real.sqrt W
    let Z := ⌊Real.log N/400000⌋₊
    2≤X → X^1999≤W → ((primorial Z:ℕ):ℝ)≤X^((1:ℝ)/100) ∧ Z≤⌊P⌋₊ := by
  intro X P Z x2 wl
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have logX : Real.log X=Real.log N/1000 := by dsimp [X]; rw [Real.log_rpow np]; ring
  have logpos := Real.log_nonneg x1
  have zle : (Z:ℝ)≤Real.log X/400 := by
    dsimp only [Z]; rw [logX,div_div]; norm_num; apply Nat.floor_le; linarith only [logX,logpos]
  have fm : ((primorial Z:ℕ):ℝ)≤X^((1:ℝ)/100) := by
    have pow4 : ((primorial Z:ℕ):ℝ)≤(4:ℝ)^Z := by exact_mod_cast primorial_le_four_pow Z
    refine pow4.trans ?_
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos xp _)).mp
    rw [Real.log_pow,Real.log_rpow xp]
    have h := mul_le_mul zle (Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))) (Real.log_nonneg (by norm_num)) (by positivity)
    linarith only [h,logpos]
  have zP : Z≤⌊P⌋₊ := by
    apply Nat.le_floor
    have zx : (Z:ℝ)≤X := by linarith only [zle,Real.log_le_sub_one_of_pos xp,xp]
    have xs : X≤Real.sqrt W := (Real.le_sqrt xp.le ((pow_pos xp 1999).trans_le wl).le).mpr
      ((pow_le_pow_right₀ x1 (by decide : 2≤1999)).trans wl)
    exact zx.trans (xs.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_rpow x1 (by norm_num))))
  exact ⟨fm,zP⟩

#print axioms mark_sieve_parameters

/-- The cutoff estimate for the sieve and log-weighted composite count of
Theorem 12.50 at D = 1, with the least prime factor tested on the product. -/
private lemma original_mark_band_at (e : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let P := X^((1:ℝ)/100)*Real.sqrt W
    let Q := ⌊2*X^(1001+e)⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    (e=0 ∨ Even N ∧ e=1) → 2≤X → X^1999≤W → W≤X^2001 →
    P*X^((49:ℝ)/100)*X^e≤Q ∧ ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖criticalMarkedBand ⌊P⌋₊ Q Z W a g-criticalMarkedBand ⌊P⌋₊ Q Z W z g‖/Real.sqrt W≤C*X^((-49:ℝ)/100) := by
  obtain ⟨C,cp,main⟩ := mark_cutoff_at e
  refine ⟨C,cp,?_⟩
  intro N inst W X P Q Z valid x2 wl wh
  obtain ⟨fm,zP⟩ := mark_sieve_parameters N W x2 wl
  obtain ⟨gain,estimate⟩ := main N (primorial Z) W valid x2 wl wh (primorial_pos _) fm
  refine ⟨gain,?_⟩
  intro a z ua uz g v hv prim left right unit
  rw [marked_rough W a g zP,marked_rough W z g zP]
  exact estimate a z ua uz g v hv prim left right unit

theorem critical_original_mark_band :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let P := X^((1:ℝ)/100)*Real.sqrt W
    let Q := ⌊2*X^1001⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    2≤X → X^1999≤W → W≤X^2001 →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖criticalMarkedBand ⌊P⌋₊ Q Z W a g-criticalMarkedBand ⌊P⌋₊ Q Z W z g‖/Real.sqrt W≤C*X^((-49:ℝ)/100) := by
  obtain ⟨C,cp,h⟩ := original_mark_band_at 0
  exact ⟨C,cp,fun N inst W x2 wl wh => (h N W (.inl rfl) x2 wl wh).2⟩

#print axioms critical_original_mark_band

/-- Original D = 1 count on the even-modulus interval, with both integer
endpoints and the roughness condition on the full composite. -/
theorem even_original_mark_band :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let P := X^((1:ℝ)/100)*Real.sqrt W
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 →
    P*X^((149:ℝ)/100)≤Q ∧ ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖criticalMarkedBand ⌊P⌋₊ Q Z W a g-criticalMarkedBand ⌊P⌋₊ Q Z W z g‖/Real.sqrt W≤C*X^((-49:ℝ)/100) := by
  obtain ⟨C,cp,h⟩ := original_mark_band_at 1
  refine ⟨C,cp,?_⟩
  intro N inst W X P Q Z even x2 wl wh
  obtain ⟨gain,estimate⟩ := h N W (.inr ⟨even,rfl⟩) x2 wl wh
  refine ⟨?_,estimate⟩
  have xp : 0<X := by linarith
  rw [show (149:ℝ)/100=49/100+1 by norm_num,Real.rpow_add xp,Real.rpow_one,← mul_assoc]
  simpa only [pow_one] using gain

#print axioms even_original_mark_band


/-- Above the new endpoint each nonzero row fits strictly inside one period.
Its cofactor is the least nonnegative residue of u / p modulo N. -/
theorem critical_tail_cofactor {N : ℕ} [NeZero N] (W : ℝ) (p t : ℕ) (u : ZMod N) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    W≤X^2001 → ⌊2*X^1001⌋₊<p → (p:ℝ)*t≤2*W → p.Coprime N →
    (p:ZMod N)*t=u → t<N ∧ t=(u*(p:ZMod N)⁻¹).val := by
  intro X wh hp ht pc row
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have eqN : X^1000=(N:ℝ) := by
    dsimp only [X]; rw [← Real.rpow_mul_natCast np.le]; norm_num
  have more : 2*X^1001<(p:ℝ) := Nat.lt_of_floor_lt hp
  have small : t<N := by
    by_contra! hn
    have h := mul_lt_mul_of_pos_right more np
    have upper := (mul_le_mul_of_nonneg_left (show (N:ℝ)≤t by exact_mod_cast hn) (Nat.cast_nonneg p)).trans ht
    rw [← eqN] at h
    have eq : 2*X^1001*X^1000=2*X^2001 := by ring
    rw [eq,eqN] at h; linarith only [h,upper,wh]
  refine ⟨small,?_⟩
  rw [← row,show (p:ZMod N)*t*(p:ZMod N)⁻¹=t*((p:ZMod N)*(p:ZMod N)⁻¹) by ring,
    ZMod.coe_mul_inv_eq_one p pc,mul_one,ZMod.val_natCast_of_lt small]

#print axioms critical_tail_cofactor

/-- All prime marks left at critical height have a power-short cofactor. -/
theorem even_tail_cofactor_bound {N : ℕ} [NeZero N] (W : ℝ) (p t : ℕ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    W≤X^2001 → ⌊2*X^1002⌋₊<p → (p:ℝ)*t≤2*W → (t:ℝ)<X^999 := by
  intro X wh hp ht
  have xp : 0<X := Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) _
  have pmin : 2*X^1002<(p:ℝ) := Nat.lt_of_floor_lt hp
  by_contra! lower
  have h := (mul_lt_mul_of_pos_right pmin (pow_pos xp 999)).trans_le
    (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg p))
  rw [show 2*X^1002*X^999=2*X^2001 by ring] at h; linarith only [h,ht,wh]

#print axioms even_tail_cofactor_bound


/-- In the mixed test the same prime cannot have supported positive cofactors
in both opposite classes once it is above the even-modulus cutoff. -/
theorem opposite_tail_marks_disjoint {N : ℕ} [NeZero N] (W : ℝ) (p t s : ℕ) (u : ZMod N) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → W≤X^2001 → ⌊2*X^1002⌋₊<p → p.Coprime N → 0<t →
    (p:ℝ)*t≤2*W → (p:ℝ)*s≤2*W → (p:ZMod N)*t=u → (p:ZMod N)*s≠-u := by
  intro X x2 wh hp co tp ht hs ut neg
  have eqN : X^1000=(N:ℝ) := by
    dsimp only [X]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have cap : 2*X^999≤(N:ℝ) := (mul_le_mul_of_nonneg_right x2
    (pow_nonneg (by linarith : 0≤X) 999)).trans_eq (by rw [← eqN]; ring)
  have sum_lt : t+s<N := by
    have ht' := even_tail_cofactor_bound W p t wh hp ht
    have hs' := even_tail_cofactor_bound W p s wh hp hs
    exact_mod_cast (by linarith only [ht',hs',cap] : (t:ℝ)+s<N)
  have eq : (p:ZMod N)*((t+s:ℕ):ZMod N)=0 := by push_cast; rw [mul_add,ut,neg,add_neg_cancel]
  have zero : ((t+s:ℕ):ZMod N)=0 := by
    have unit := (ZMod.isUnit_iff_coprime p N).mpr co
    exact unit.mul_left_cancel (eq.trans (mul_zero _).symm)
  rw [ZMod.natCast_eq_zero_iff] at zero
  exact sum_lt.not_ge (Nat.le_of_dvd (by omega) zero)

#print axioms opposite_tail_marks_disjoint


/-- The contribution to the original K_W with its overall minus sign omitted.
The cofactor must exceed D and carries the truncated Möbius divisor sum. -/
@[expose] noncomputable def signedMarkedBand {N : ℕ} (R U Z : ℕ) (D W : ℝ)
    (u : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ p ∈ (Ioc R U).filter (fun p => p.Prime ∧ p.Coprime N), (Real.log p:ℂ)*
    ∑ t ∈ (range (criticalGridEnd N R 1 W)).filter (fun t : ℕ => D<(t:ℝ) ∧ Z<(p*t).minFac ∧ (p:ZMod N)*t=u),
      (∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d => d∣t),(μ d:ℂ))*g ((p:ℝ)*t/W)

private lemma signed_grid_expansion {N R U Z : ℕ} {D : ℝ} (W : ℝ) (u : ZMod N) (g : ℝ → ℂ)
    (zr : Z≤R) (dp : 1≤D) (wp : 0<W) (ud : (U:ℝ)*D≤W) (left : ∀ x, x≤1 → g x=0) :
    signedMarkedBand R U Z D W u g=
      ∑ d ∈ Icc 1 ⌊D⌋₊,(μ d:ℂ)*roughDivisorGrid R U (primorial Z) d W u g := by
  classical
  unfold signedMarkedBand roughDivisorGrid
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
  have zp := zr.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
  have pc := prime.coprime_iff_not_dvd.mpr (fun dv => zp.not_ge (prime.dvd_primorial_iff.mp dv))
  by_cases dt : D<(t:ℝ)
  · have ht : 1<t := by exact_mod_cast dp.trans_lt dt
    have pt := ht.trans_le (Nat.le_mul_of_pos_left t prime.pos)
    have equiv : Z<(p*t).minFac ↔ t.Coprime (primorial Z) := by
      rw [← rough_primorial_iff _ _ pt,Nat.coprime_mul_iff_left]; tauto
    simp only [dt,true_and,equiv]
    rw [sum_filter]
    by_cases good : t.Coprime (primorial Z) ∧ (p:ZMod N)*t=u
    · rw [ite_eq_left good,sum_mul]
      apply sum_congr rfl; intro d _
      by_cases dvt : d∣t <;> simp [ht,dvt,good.1,good.2]
    · simp [good,ht]
  · have pu := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have small : (p:ℝ)*t≤W := (mul_le_mul (by exact_mod_cast pu : (p:ℝ)≤U)
      (le_of_not_gt dt) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ud
    simp [dt,left _ ((div_le_one wp).mpr small)]


/-- Sum of absolute discrepancies before any cancellation between divisors.
The two classes, energy tests and bounded coefficients may vary with d. -/
theorem critical_divisor_band_sum :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U F D : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^1999≤W → W≤X^2001 → X^999≤R → R≤U → InPrimeGridRange N R U X →
    0<F → (D:ℝ)*F≤X → ∀ (a z : ℕ → ZMod N) (g v : ℕ → ℝ → ℂ) (c : ℕ → ℂ),
    (∀ d ∈ Icc 1 D, IsUnit (a d) ∧ IsUnit (z d) ∧ ‖c d‖≤1 ∧ MemLp (v d) 2 volume ∧
      (∀ l r, l≤r → g d r-g d l=∫ x in l..r,v d x) ∧
      (∀ x, x≤1 → g d x=0) ∧ (∀ x, 2≤x → g d x=0) ∧ (∫ x, ‖v d x‖^2)≤1) →
    (∑ d ∈ Icc 1 D, ‖c d*(roughDivisorGrid R U F d W (a d) (g d)-
      roughDivisorGrid R U F d W (z d) (g d))‖)/Real.sqrt W≤((D:ℝ)*F)*(C/Real.sqrt X) := by
  obtain ⟨C,cp,rows⟩ := divisor_prime_grid_of_range
  refine ⟨C,cp,?_⟩
  intro N R U F D inst W X x2 wl wh rl ru cap fp small a z g v c tests
  rw [sum_div,mul_assoc]
  refine (sum_le_sum ?_).trans_eq (by simp : (∑ _d ∈ Icc 1 D, (F:ℝ)*(C/Real.sqrt X))=_)
  intro d hd
  obtain ⟨ua,uz,coeff,hv,prim,left,right,unit⟩ := tests d hd
  have kF := (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2 : (d:ℝ)≤D) (Nat.cast_nonneg F)).trans small
  have e := rows N R U F d W x2 wl wh rl ru cap fp (mem_Icc.mp hd).1 kF (a d) (z d) ua uz (g d) (v d) hv prim left right unit
  rw [norm_mul]; refine le_trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)) e
  exact (mul_le_mul_of_nonneg_right coeff (norm_nonneg _)).trans_eq (one_mul _)

#print axioms critical_divisor_band_sum

private lemma signed_interval_bound :
    ∃ C : ℝ, 0<C ∧ ∀ (N R Q : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Z := ⌊Real.log N/400000⌋₊
    2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    Z≤R → X^999≤R → R≤Q → (Q:ℝ)≤2*X^1064 → InPrimeGridRange N R Q X →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖signedMarkedBand R Q Z D W a g-signedMarkedBand R Q Z D W z g‖/Real.sqrt W≤C*X^((-48:ℝ)/100) := by
  obtain ⟨C,cp,rows⟩ := critical_divisor_band_sum
  refine ⟨C,cp,?_⟩
  intro N R Q inst W D X Z x2 wl wh dp dX zP rl ru cap valid a z ua uz g v hv prim left right unit
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  let F := primorial Z
  have fm := (mark_sieve_parameters N W x2 wl).1
  have d1 : (D:ℝ)≤X := dX.trans (by simpa using Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (1:ℝ)/100≤1))
  have qd : (Q:ℝ)*D≤W := calc
    _ ≤ 2*X^1064*X := mul_le_mul cap d1 (by linarith) (by positivity)
    _ = 2*X^1065 := by ring
    _ ≤ X*X^1065 := mul_le_mul_of_nonneg_right x2 (pow_nonneg xp.le _)
    _ = X^1066 := by ring
    _ ≤ W := (pow_le_pow_right₀ x1 (by decide : 1066≤1999)).trans wl
  have df : (D:ℝ)*F≤X^((2:ℝ)/100) := (mul_le_mul dX fm (Nat.cast_nonneg _) (by positivity)).trans_eq
    (by rw [← Real.rpow_add xp]; norm_num)
  have small : (D:ℝ)*F≤X := df.trans (by simpa using Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (2:ℝ)/100≤1))
  have floor_le := Nat.floor_le (show 0≤D by linarith)
  have floorDF := mul_le_mul_of_nonneg_right floor_le (Nat.cast_nonneg F)
  let H (d : ℕ) (u : ZMod N) := roughDivisorGrid R Q F d W u g
  have bound := rows N R Q F ⌊D⌋₊ W x2 wl wh rl ru valid (primorial_pos _) (floorDF.trans small)
    (fun _ => a) (fun _ => z) (fun _ => g) (fun _ => v) (fun d => (μ d:ℂ)) (by
      intro d _
      refine ⟨ua,uz,?_,hv,prim,left,right,unit⟩
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d))
  rw [signed_grid_expansion W a g zP dp wp qd left,signed_grid_expansion W z g zP dp wp qd left,← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ (∑ d ∈ Icc 1 ⌊D⌋₊,‖(μ d:ℂ)*(H d a-H d z)‖)/Real.sqrt W :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ ≤ ((⌊D⌋₊:ℝ)*F)*(C/Real.sqrt X) := bound
    _ ≤ X^((2:ℝ)/100)*(C/Real.sqrt X) := mul_le_mul_of_nonneg_right (floorDF.trans df) (by positivity)
    _ = C*X^((-48:ℝ)/100) := by
      rw [Real.sqrt_eq_rpow,show (-48:ℝ)/100=2/100-1/2 by norm_num,Real.rpow_sub xp]; ring

/-- For all the D allowed by Theorem 12.50, cancellation of its actual signed
mark between the original cutoff and the even-modulus endpoint. -/
theorem even_signed_original_mark_band :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let P := X^((1:ℝ)/100)*Real.sqrt W
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖signedMarkedBand ⌊P⌋₊ Q Z D W a g-signedMarkedBand ⌊P⌋₊ Q Z D W z g‖/Real.sqrt W≤C*X^((-48:ℝ)/100) := by
  obtain ⟨C,cp,rows⟩ := signed_interval_bound
  refine ⟨C,cp,?_⟩
  intro N inst W D X P Q Z even x2 wl wh dp dX
  obtain ⟨rl,ru,_⟩ := mark_window 1 W X x2 wl wh
  have cap : (Q:ℝ)≤2*X^1002 := Nat.floor_le (by positivity)
  exact rows N ⌊P⌋₊ Q W D x2 wl wh dp dX (mark_sieve_parameters N W x2 wl).2 rl ru
    (cap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1≤X) (by decide)) (by norm_num)))
    (.inl (.inr ⟨even,cap⟩))

#print axioms even_signed_original_mark_band

/-- Uniform cancellation on every subinterval of the new band, with the
original signed cofactor weight, support and least-prime-factor condition. -/
theorem wide_signed_mark_band :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Z := ⌊Real.log N/400000⌋₊
    Even N → 8≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    X^1002≤R → R≤U → (U:ℝ)≤2*X^1064 →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖signedMarkedBand R U Z D W a g-signedMarkedBand R U Z D W z g‖/Real.sqrt W≤C*X^((-48:ℝ)/100) := by
  obtain ⟨C,cp,rows⟩ := signed_interval_bound
  refine ⟨C,cp,?_⟩
  intro N R U inst W D X Z even x8 wl wh dp dX rl ru cap
  have x1 : 1≤X := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have nn : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have zr : Z≤R := by
    have zn : Z≤N := Nat.floor_le_of_le ((div_le_self (Real.log_natCast_nonneg N) (by norm_num)).trans
      (by linarith [Real.log_le_sub_one_of_pos np]))
    exact zn.trans (by exact_mod_cast nn.ge.trans ((pow_le_pow_right₀ x1 (by decide : 1000≤1002)).trans rl))
  exact rows N R U W D (by linarith) wl wh dp dX zr ((pow_le_pow_right₀ x1 (by decide)).trans rl)
    ru cap (.inr ⟨even,x8,rl,cap⟩)

#print axioms wide_signed_mark_band

end HypothesisS
