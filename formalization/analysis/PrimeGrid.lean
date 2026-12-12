module

public import PrimeFrequency

/-! Six finite shifts and cancellation of the tested prime counts in unit classes. -/
public section
open Finset Complex
namespace HypothesisS

open AddChar

private noncomputable def shiftMode {N : ℕ} [NeZero N] (K : ℕ) (h : ZMod N) : ℂ :=
  (∑ j ∈ range K,ZMod.stdAddChar ((j:ZMod N)*h))/(K:ℂ)

private lemma shiftMode_one {N : ℕ} [NeZero N] (K : ℕ) (h : ZMod N) (kp : 0<K) : ‖shiftMode K h‖≤1 := by
  unfold shiftMode; rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast kp)]
  exact (norm_sum_le _ _).trans_eq (by simp)

private lemma shiftMode_energy {N : ℕ} [NeZero N] (K : ℕ) (kp : 0<K) (kn : K≤N) :
    ∑ h : ZMod N, ‖shiftMode K h‖^2 = (N:ℝ)/K := by
  classical
  let b (z : ZMod N) : ℂ := if z.val<K then 1 else 0
  let S := (univ : Finset (ZMod N)).filter (fun z => z.val<K)
  have toRange (v : ZMod N → ℂ) :
      (∑ z ∈ S,v z)=∑ j ∈ range K,v (j:ZMod N) := by
    apply sum_bij' (fun (z : ZMod N) _ => z.val) (fun (j : ℕ) _ => (j:ZMod N))
    · intro z hz; exact mem_range.mpr (mem_filter.mp hz).2
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _,by rw [ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le kn)]; exact mem_range.mp hj⟩
    · intro z _; simp
    · intro j hj; exact ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le kn)
    · intro z _; simp
  have count : (S.card:ℝ)=K := by
    have h := toRange (fun _ => 1); simpa using h
  have freq (h : ZMod N) : (∑ z : ZMod N,b z*ZMod.stdAddChar (z*h))=
      ∑ j ∈ range K,ZMod.stdAddChar ((j:ZMod N)*h) := by
    rw [← toRange (fun z => ZMod.stdAddChar (z*h))]; dsimp only [b,S]; rw [sum_filter]; apply sum_congr rfl
    intro z _; split_ifs <;> simp
  have bd : ∑ z : ZMod N,‖b z‖^2=(K:ℝ) := by
    rw [← count,show (S.card:ℝ)=∑ _z ∈ S,(1:ℝ) by simp]
    simp only [S,b,sum_filter]; apply sum_congr rfl; intro z _; split_ifs <;> simp
  have par := residue_parseval b
  simp_rw [freq] at par; rw [bd] at par
  simp only [shiftMode,norm_div,Complex.norm_natCast,div_pow,← sum_div,par]
  field_simp [show (K:ℝ)≠0 by exact_mod_cast kp.ne']

private lemma shiftMode_period {N : ℕ} [NeZero N] (K : ℕ) (h : ZMod N) (hn : h≠0) :
    ‖shiftMode K h‖≤(N/(N.gcd h.val):ℕ)/ (K:ℝ) := by
  let g := N.gcd h.val
  let q := N/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne N))
  have gq : g*q=N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N h.val)
  have qp : 0<q := by apply Nat.pos_of_ne_zero; intro z; rw [z,mul_zero] at gq; exact NeZero.ne N gq.symm
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_right N h.val
  have per : (ZMod.stdAddChar h)^q=1 := by
    rw [← map_nsmul_eq_pow,nsmul_eq_mul]
    have hz : (q:ZMod N)*h=0 := by
      nth_rw 1 [← ZMod.natCast_zmod_val h]
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,hk,← Nat.mul_assoc,Nat.mul_comm q, gq]
      exact dvd_mul_right _ _
    rw [hz,map_zero_eq_one]
  have ne : ZMod.stdAddChar h≠1 := by
    intro eq; exact hn (ZMod.injective_stdAddChar (eq.trans (map_zero_eq_one _).symm))
  have sm (n : ℕ) : (∑ j ∈ range n,ZMod.stdAddChar ((j:ZMod N)*h))=
      ∑ j ∈ range n,(ZMod.stdAddChar h)^j := by
    apply sum_congr rfl; intro j _; simpa only [nsmul_eq_mul] using map_nsmul_eq_pow (ZMod.stdAddChar) j h
  have powred : (ZMod.stdAddChar h)^K=(ZMod.stdAddChar h)^(K%q) := by
    conv_lhs => rw [← Nat.mod_add_div K q,pow_add,pow_mul,per,one_pow,mul_one]
  have reduce : (∑ j ∈ range K,(ZMod.stdAddChar h)^j)=∑ j ∈ range (K%q),(ZMod.stdAddChar h)^j := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne : ZMod.stdAddChar h-1≠0)
    rw [geom_sum_mul,geom_sum_mul,powred]
  dsimp only [shiftMode]; rw [norm_div,Complex.norm_natCast,sm,reduce,← sm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp only [show ∀ j : ℕ, ‖ZMod.stdAddChar ((j:ZMod N)*h)‖=1 from fun _ => Circle.norm_coe _,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt K qp).le

private lemma shiftMode_many (k : ℕ) {N : ℕ} [NeZero N] (K : ℕ) (kp : 0<K) (kn : K≤N) (G : ℝ) (gp : 0<G) :
    (∑ h : ZMod N,‖shiftMode K h‖^(k+2))≤(N:ℝ)/K ∧
    (∑ h ∈ (univ : Finset (ZMod N)).filter (fun h => h≠0 ∧ G<N.gcd h.val),‖shiftMode K h‖^(k+2))
      ≤ ((N:ℝ)/(K*G))^k*(N/K) := by
  classical
  let bad := (univ : Finset (ZMod N)).filter (fun h => h≠0 ∧ G<N.gcd h.val)
  have energy := shiftMode_energy K kp kn
  constructor
  · rw [← energy]; apply sum_le_sum; intro h _
    exact pow_le_pow_of_le_one (norm_nonneg _) (shiftMode_one K h kp) (by omega : 2≤k+2)
  · have bd (h : ZMod N) (hh : h∈bad) : ‖shiftMode K h‖ ≤ (N:ℝ)/(K*G) := by
      obtain ⟨ne,gs⟩ := (mem_filter.mp hh).2
      have cc : ((N/(N.gcd h.val):ℕ):ℝ)*G≤N := calc
        _ ≤ ((N/(N.gcd h.val):ℕ):ℝ)*(N.gcd h.val) := mul_le_mul_of_nonneg_left gs.le (Nat.cast_nonneg _)
        _ ≤ _ := by exact_mod_cast Nat.div_mul_le_self N (N.gcd h.val)
      have kpos : 0<(K:ℝ) := by exact_mod_cast kp
      apply (le_div_iff₀ (mul_pos kpos gp)).mpr
      have hb := (le_div_iff₀ kpos).mp (shiftMode_period K h ne)
      calc
        ‖shiftMode K h‖*(K*G) = (‖shiftMode K h‖*K)*G := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hb gp.le).trans cc
    calc
      _ ≤ ∑ h ∈ bad,((N:ℝ)/(K*G))^k*‖shiftMode K h‖^2 := by
        apply sum_le_sum; intro h hh; rw [pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bd h hh) k) (sq_nonneg _)
      _ ≤ _ := by rw [← mul_sum,← energy]; exact mul_le_mul_of_nonneg_left
                    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity)

private noncomputable def classRow {N : ℕ} (D : ℕ) (f : ℕ → ℂ) (a : ZMod N) :=
  ∑ t ∈ (range D).filter (fun t : ℕ => (t:ZMod N)=a),f t

private noncomputable def shiftAverage {N : ℕ} (K : ℕ) : ℕ → (ZMod N → ℂ) → ZMod N → ℂ
  | 0, f, a => f a
  | j+1,f,a => (∑ i ∈ range K, shiftAverage K j f (a+(i:ZMod N)))/(K:ℂ)

private lemma shiftAverage_near {N : ℕ} (K : ℕ) (kp : 0<K) (j : ℕ) (f : ZMod N → ℂ)
    (a : ZMod N) (c : ℂ) (B : ℝ)
    (all : ∀ i : ℕ, i≤j*K → ‖f (a+(i:ZMod N))-c‖≤B) : ‖shiftAverage K j f a-c‖≤B := by
  induction j generalizing a with
  | zero => simpa [shiftAverage] using all 0 (by simp)
  | succ j ih =>
    have kp' : (K:ℂ)≠0 := by exact_mod_cast kp.ne'
    have id : shiftAverage K (j+1) f a-c=(∑ i ∈ range K,(shiftAverage K j f (a+(i:ZMod N))-c))/(K:ℂ) := by
      rw [shiftAverage,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]; field_simp
    rw [id,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ (by exact_mod_cast kp)).mpr
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => B) ?_).trans_eq (by simp [mul_comm]))
    intro i hi; apply ih; intro z hz
    have low : i+z≤(j+1)*K := by rw [Nat.add_mul]; have := mem_range.mp hi; omega
    simpa only [Nat.cast_add,add_assoc] using all (i+z) low

private lemma row_card {N : ℕ} [NeZero N] (E : ℕ) (a : ZMod N) :
    ((range (E*N)).filter (fun t : ℕ => (t:ZMod N)=a)).card=E := by
  have np := Nat.pos_of_ne_zero (NeZero.ne N)
  conv_rhs => rw [← card_range E]
  apply card_bij' (fun (t : ℕ) _ => t/N) (fun (j : ℕ) _ => j*N+a.val)
  · intro t ht; exact mem_range.mpr ((Nat.div_lt_iff_lt_mul np).mpr (mem_range.mp (mem_filter.mp ht).1))
  · intro j hj; apply mem_filter.mpr; constructor
    · apply mem_range.mpr; have l := Nat.mul_le_mul_right N (Nat.succ_le_of_lt (mem_range.mp hj))
      rw [Nat.succ_mul] at l; have := a.val_lt; omega
    · push_cast; simp
  · intro t ht
    have same := congrArg ZMod.val (mem_filter.mp ht).2
    rw [ZMod.val_natCast] at same; rw [← same,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  · intro j _; rw [Nat.mul_comm j N,Nat.mul_add_div np,Nat.div_eq_of_lt a.val_lt,Nat.add_zero]

private lemma row_shift {N : ℕ} (D j : ℕ) (f : ℕ → ℂ) (a : ZMod N)
    (left : ∀ t, t<j → f t=0) (right : ∀ t, D≤t → f t=0) :
    classRow D f (a+(j:ZMod N))=classRow D (fun t => f (t+j)) a := by
  let w (t : ℕ) := if (t:ZMod N)=a+j then f t else 0
  have l : ∑ t ∈ range j,w t=0 := by apply sum_eq_zero; intro t ht; simp [w,left t (mem_range.mp ht)]
  have r : ∑ i ∈ range j,w (D+i)=0 := by apply sum_eq_zero; intro i _; simp [w,right (D+i) (by omega)]
  have h := sum_range_add w D j
  have h' := sum_range_add w j D
  rw [Nat.add_comm j D,h,r,add_zero,l,zero_add] at h'
  unfold classRow; rw [sum_filter,sum_filter]
  change (∑ t ∈ range D,w t)=_
  rw [h']; apply sum_congr rfl; intro t _
  dsimp only [w]; simp only [Nat.add_comm j t,Nat.cast_add,add_left_inj]

private lemma row_smoothing {N : ℕ} [NeZero N] (E K : ℕ) (kp : 0<K)
    (f : ℕ → ℂ) (a : ZMod N) (B : ℝ) (left : ∀ t, t<6*K → f t=0)
    (right : ∀ t, E*N≤t → f t=0) (osc : ∀ t j, j≤6*K → ‖f (t+j)-f t‖≤B) :
    ‖shiftAverage K 6 (classRow (E*N) f) a-classRow (E*N) f a‖≤E*B := by
  apply shiftAverage_near K kp; intro j hj
  rw [row_shift _ _ _ _ (fun t ht => left t (ht.trans_le hj)) right]
  unfold classRow; rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => osc t j hj)).trans_eq ?_)
  rw [sum_const,row_card,nsmul_eq_mul]

private lemma orthog {N : ℕ} [NeZero N] (r : ZMod N) :
    ∑ h : ZMod N,ZMod.stdAddChar (r*h)=if r=0 then (N:ℂ) else 0 := by
  split_ifs with eq
  · simp [eq,ZMod.card]
  · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N eq)

private lemma row_fourier {N : ℕ} [NeZero N] (D K j : ℕ) (f : ℕ → ℂ) (a : ZMod N) :
    (N:ℂ)*shiftAverage K j (classRow D f) a =
      ∑ h : ZMod N,shiftMode K h ^ j*ZMod.stdAddChar (a*h)*
        ∑ t ∈ range D, f t*ZMod.stdAddChar (-(t:ZMod N)*h) := by
  classical
  induction j generalizing a with
  | zero =>
    simp only [shiftAverage,pow_zero,one_mul,classRow,sum_filter,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro t _
    have eq (h : ZMod N) : ZMod.stdAddChar (a*h)*(f t*ZMod.stdAddChar (-(t:ZMod N)*h))=
        f t*ZMod.stdAddChar ((a-(t:ZMod N))*h) := by rw [sub_eq_add_neg,add_mul,map_add_eq_mul]; ring
    simp_rw [eq]; rw [← mul_sum,orthog]
    by_cases same : (t:ZMod N)=a
    · simp [same,mul_comm]
    · simp [same,sub_ne_zero.mpr (Ne.symm same)]
  | succ j ih =>
    rw [shiftAverage,← mul_div_assoc,mul_sum]; simp_rw [ih]; rw [sum_comm,sum_div]
    apply sum_congr rfl; intro h _
    let c := shiftMode K h^j*ZMod.stdAddChar (a*h)*
      ∑ t ∈ range D,f t*ZMod.stdAddChar (-(t:ZMod N)*h)
    have term (i : ℕ) : shiftMode K h^j*ZMod.stdAddChar ((a+(i:ZMod N))*h)*
        (∑ t ∈ range D,f t*ZMod.stdAddChar (-(t:ZMod N)*h))=c*ZMod.stdAddChar ((i:ZMod N)*h) := by
      rw [add_mul,map_add_eq_mul]; dsimp only [c]; ring
    simp_rw [term]; rw [← mul_sum,pow_succ]; dsimp only [c,shiftMode]; ring


private def primeBand (N R U : ℕ) := (Ioc R U).filter (fun p => p.Prime ∧ p.Coprime N)

private noncomputable def primeRowAt {N : ℕ} (R U D : ℕ) (s : ℝ) (a : ZMod N) (g : ℝ → ℂ) :=
  ∑ p ∈ primeBand N R U,(Real.log p:ℂ)*classRow D (fun t => g ((p:ℝ)*(t*s))) (a*(p:ZMod N)⁻¹)

private noncomputable def averagedAt (j : ℕ) {N : ℕ} (R U D K : ℕ) (s : ℝ) (a : ZMod N) (g : ℝ → ℂ) :=
  ∑ p ∈ primeBand N R U,(Real.log p:ℂ)*
    shiftAverage K j (classRow D (fun t => g ((p:ℝ)*(t*s)))) (a*(p:ZMod N)⁻¹)

private noncomputable def primeMode {N : ℕ} [NeZero N] (R U t : ℕ) (s : ℝ) (h a : ZMod N) (g : ℝ → ℂ) :=
  ∑ p ∈ primeBand N R U, g ((p:ℝ)*(t*s))*((Real.log p:ℂ)*ZMod.stdAddChar (h*(a*(p:ZMod N)⁻¹)))

private lemma smoothed_spectrum (j : ℕ) {N : ℕ} [NeZero N] (R U D K : ℕ) (s : ℝ) (a : ZMod N) (g : ℝ → ℂ) :
    (N:ℂ)*averagedAt j R U D K s a g=∑ h : ZMod N, shiftMode K h^j*
      ∑ t ∈ range D,ZMod.stdAddChar (-(t:ZMod N)*h)*primeMode R U t s h a g := by
  classical
  let f (p t : ℕ) := g ((p:ℝ)*(t*s))
  calc
    _ = ∑ p ∈ primeBand N R U, (Real.log p:ℂ)*
        ((N:ℂ)*shiftAverage K j (classRow D (f p)) (a*(p:ZMod N)⁻¹)) := by
      unfold averagedAt; rw [mul_sum]; apply sum_congr rfl; intro p _; dsimp only [f]; ring
    _ = _ := by
      simp_rw [row_fourier]; dsimp only [primeMode]; simp only [mul_sum]
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl; intro h _
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl; intro t _
      apply sum_congr rfl; intro p _; dsimp only [f]
      rw [mul_comm (a*(p:ZMod N)⁻¹) h]; ring

private lemma band_mass (N R U : ℕ) :
    (∑ p ∈ primeBand N R U,Real.log p)≤3*U := by
  have sub : primeBand N R U⊆Nat.primesLE U := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2.1⟩
  calc
    _ ≤ ∑ p ∈ Nat.primesLE U,Real.log p := sum_le_sum_of_subset_of_nonneg sub
      (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos))
    _ = Chebyshev.theta U := by rw [Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ Real.log 4*U := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))]) (Nat.cast_nonneg _)

/-- The extended prime endpoint is available on even moduli. -/
abbrev InCriticalPrimeRange (N U : ℕ) (X : ℝ) : Prop :=
  (U:ℝ)≤2*X^1001 ∨ Even N ∧ (U:ℝ)≤2*X^1002

open MeasureTheory
open scoped Interval

private lemma row_shift_cost {N : ℕ} [NeZero N] (R U E K : ℕ) (kp : 0<K) (s A : ℝ) (sn : 0≤s) (an : 0≤A)
    (low : 6*K*((U:ℝ)*s)≤1) (edge : 2≤(R:ℝ)*(E*N)*s) (step : 6*K*((U:ℝ)*s)≤A^2)
    (g v : ℝ → ℂ) (hv : MemLp v 2 volume) (prim : ∀ l r, l≤r → g r-g l=∫ x in l..r,v x)
    (unit : (∫ x,‖v x‖^2)≤1) (left : ∀ x, x≤1 → g x=0) (right : ∀ x, 2≤x → g x=0)
    (a : ZMod N) :
    ‖averagedAt 6 R U (E*N) K s a g-primeRowAt R U (E*N) s a g‖ ≤ 3*U*(E*A) := by
  have each (p : ℕ) (hp : p∈primeBand N R U) :
      ‖shiftAverage K 6 (classRow (E*N) (fun t => g ((p:ℝ)*(t*s)))) (a*(p:ZMod N)⁻¹)-
        classRow (E*N) (fun t => g ((p:ℝ)*(t*s))) (a*(p:ZMod N)⁻¹)‖ ≤ E*A := by
    obtain ⟨pr,pu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have ub : (p:ℝ)≤U := by exact_mod_cast pu
    have lb : (R:ℝ)≤p := by exact_mod_cast pr.le
    apply row_smoothing E K kp
    · intro t ht; apply left
      have bd := mul_le_mul (show (t:ℝ)≤6*K by exact_mod_cast ht.le)
        (mul_le_mul_of_nonneg_right ub sn) (mul_nonneg (Nat.cast_nonneg _) sn) (by positivity)
      exact (show (p:ℝ)*(t*s)=t*(p*s) by ring).le.trans (bd.trans low)
    · intro t ht; apply right
      have bd := mul_le_mul lb (show (E:ℝ)*N≤t by exact_mod_cast ht) (by positivity) (Nat.cast_nonneg _)
      exact edge.trans ((mul_le_mul_of_nonneg_right bd sn).trans_eq (by ring))
    · intro t j hj
      let d := (p:ℝ)*j*s
      have dn : 0≤d := by dsimp [d]; positivity
      have sample := sampled_shift_energy g v hv prim 1 (p*(t*s)) d d dn le_rfl
      simp only [sum_range_one,Nat.cast_zero,zero_mul,add_zero] at sample
      have delta : (p:ℝ)*((↑(t+j):ℝ)*s)=p*(t*s)+d := by dsimp only [d]; push_cast; ring
      rw [delta]
      apply le_of_pow_le_pow_left₀ (n:=2) (by decide) an
      have bd := mul_le_mul (show (j:ℝ)≤6*K by exact_mod_cast hj)
        (mul_le_mul_of_nonneg_right ub sn) (mul_nonneg (Nat.cast_nonneg _) sn) (by positivity)
      exact sample.trans ((mul_le_of_le_one_right dn unit).trans ((show d=j*((p:ℝ)*s) by dsimp [d]; ring).le.trans (bd.trans step)))
  unfold averagedAt primeRowAt; rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ primeBand N R U,Real.log p*(E*A) := (norm_sum_le _ _).trans (sum_le_sum (by
      intro p hp
      have lg := Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.pos : 1≤(p:ℝ))
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lg]
      exact mul_le_mul_of_nonneg_left (each p hp) lg))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (band_mass N R U) (by positivity)

private lemma short_spectrum_cost {N : ℕ} [NeZero N] (R U E K k T : ℕ) (kp : 0<K) (kn : K≤N)
    (G amp s : ℝ) (gp : 0<G) (amp0 : 0≤amp) (sn : 0≤s)
    (a b : ZMod N) (ua : IsUnit a) (ub : IsUnit b)
    (g v : ℝ → ℂ) (hv : MemLp v 2 volume) (prim : ∀ l r, l≤r → g r-g l=∫ x in l..r,v x)
    (supp : ∀ x, 2≤x → g x=0) (unit : (∫ x,‖v x‖^2)≤1)
    (td : T≤E*N)
    (vanish : ∀ (h z : ZMod N) (t : ℕ), T≤t → t<E*N → primeMode R U t s h z g=0)
    (freq : ∀ (h z : ZMod N), IsUnit z → (N.gcd h.val:ℝ)≤G → ∀ t,
      ‖primeMode R U t s h z g‖≤amp) :
    ‖averagedAt (k+2) R U (E*N) K s a g-averagedAt (k+2) R U (E*N) K s b g‖ ≤
      2*((T:ℝ)/K)*(amp+((N:ℝ)/(K*G))^k*(6*(U:ℝ))) := by
  classical
  let D := E*N
  let good := (univ : Finset (ZMod N)).filter (fun h => (N.gcd h.val:ℝ)≤G)
  let bad := (univ : Finset (ZMod N)).filter (fun h => h≠0 ∧ G<N.gcd h.val)
  let raw := 6*(U:ℝ)
  have raw0 : 0≤raw := by dsimp [raw]; positivity
  have basic (h z : ZMod N) (t : ℕ) : ‖primeMode R U t s h z g‖≤raw := by
    calc
      _ ≤ ∑ p ∈ primeBand N R U,2*Real.log p := (norm_sum_le _ _).trans (sum_le_sum (by
        intro p hp
        have lg := Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.pos : 1≤(p:ℝ))
        rw [norm_mul,norm_mul,show ‖ZMod.stdAddChar (h*(z*(p:ZMod N)⁻¹))‖=1 from Circle.norm_coe _,mul_one,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lg]
        exact mul_le_mul_of_nonneg_right (energy_test_bound g v hv prim supp unit _ (by positivity)) lg))
      _ ≤ _ := by rw [← mul_sum]; dsimp only [raw]; linarith only [band_mass N R U]
  let inner (h : ZMod N) (z : ZMod N) := ∑ t ∈ range D, ZMod.stdAddChar (-(t:ZMod N)*h)*primeMode R U t s h z g
  have two (h : ZMod N) (B : ℝ) (h1 : ∀ t, ‖primeMode R U t s h a g‖≤B)
      (h2 : ∀ t, ‖primeMode R U t s h b g‖≤B) : ‖inner h a-inner h b‖≤2*T*B := by
    dsimp only [inner]; rw [← sum_sub_distrib]
    rw [←sum_subset (s₁:=range T) (s₂:=range D) (range_mono td) (by
      intro t ht nt
      have h0 := le_of_not_gt (fun lt => nt (mem_range.mpr lt))
      rw [vanish h a t h0 (mem_range.mp ht),vanish h b t h0 (mem_range.mp ht),mul_zero,sub_self])]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => B+B) ?_).trans_eq (by simp; ring))
    intro t _; rw [← mul_sub,norm_mul,show ‖ZMod.stdAddChar (-(t:ZMod N)*h)‖=1 from Circle.norm_coe _,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h1 t) (h2 t))
  let weight (h : ZMod N) := ‖shiftMode K h‖^(k+2)
  let whole (h : ZMod N) := shiftMode K h^(k+2)*(inner h a-inner h b)
  have zero : whole 0=0 := by simp [whole,inner,primeMode]
  have exactSum : (N:ℂ)*(averagedAt (k+2) R U D K s a g-averagedAt (k+2) R U D K s b g)=∑ h : ZMod N,whole h := by
    rw [mul_sub,smoothed_spectrum,smoothed_spectrum,← sum_sub_distrib]; apply sum_congr rfl; intro h _
    dsimp only [whole,inner]; ring
  obtain ⟨mass,heavy⟩ := shiftMode_many k K kp kn G gp
  have massG : ∑ h ∈ good,weight h≤(N:ℝ)/K :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by dsimp [weight]; positivity)).trans mass
  have eq (h : ZMod N) : ‖whole h‖=weight h*‖inner h a-inner h b‖ := by simp only [whole,weight,norm_mul,norm_pow]
  have all : (∑ h : ZMod N,‖whole h‖)≤(∑ h ∈ good,weight h)*(2*T*amp)+(∑ h ∈ bad,weight h)*(2*T*raw) := by
    rw [sum_mul,sum_mul]; dsimp only [good,bad]; rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_le_sum; intro h _
    by_cases g0 : (N.gcd h.val:ℝ)≤G
    · rw [ite_eq_left g0,ite_eq_right (fun hh => (not_lt_of_ge g0) hh.2),add_zero,eq]
      have hg : h∈good := mem_filter.mpr ⟨mem_univ _,g0⟩
      exact mul_le_mul_of_nonneg_left (two h amp (freq h a ua (mem_filter.mp hg).2) (freq h b ub (mem_filter.mp hg).2)) (by dsimp [weight]; positivity)
    · rw [ite_eq_right g0,zero_add]
      by_cases h0 : h=0
      · subst h; simp [zero]
      · rw [ite_eq_left ⟨h0,lt_of_not_ge g0⟩,eq]
        exact mul_le_mul_of_nonneg_left (two h raw (basic h a) (basic h b)) (by dsimp [weight]; positivity)
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ np
  calc
    _ = ‖(N:ℂ)*(averagedAt (k+2) R U D K s a g-averagedAt (k+2) R U D K s b g)‖ := by rw [norm_mul,Complex.norm_natCast]
    _ ≤ _ := by rw [exactSum]; exact (norm_sum_le _ _).trans all
    _ ≤ (N/K)*(2*(T:ℝ)*amp)+(((N:ℝ)/(K*G))^k*(N/K))*(2*T*raw) := add_le_add
      (mul_le_mul_of_nonneg_right massG (by positivity)) (mul_le_mul_of_nonneg_right heavy (by positivity))
    _ = _ := by dsimp only [raw]; ring

private lemma spectrum_cost {N : ℕ} [NeZero N] (R U E K k : ℕ) (kp : 0<K) (kn : K≤N)
    (G amp s : ℝ) (gp : 0<G) (amp0 : 0≤amp) (sn : 0≤s)
    (a b : ZMod N) (ua : IsUnit a) (ub : IsUnit b)
    (g v : ℝ → ℂ) (hv : MemLp v 2 volume) (prim : ∀ l r, l≤r → g r-g l=∫ x in l..r,v x)
    (supp : ∀ x, 2≤x → g x=0) (unit : (∫ x,‖v x‖^2)≤1)
    (freq : ∀ (h z : ZMod N), IsUnit z → (N.gcd h.val:ℝ)≤G → ∀ t,
      ‖primeMode R U t s h z g‖≤amp) :
    ‖averagedAt (k+2) R U (E*N) K s a g-averagedAt (k+2) R U (E*N) K s b g‖ ≤
      2*E*((N:ℝ)/K*amp+((N:ℝ)/(K*G))^k*(N/K)*(6*(U:ℝ))) := by
  have h := short_spectrum_cost R U E K k (E*N) kp kn G amp s gp amp0 sn a b ua ub g v hv prim
    supp unit le_rfl (fun _ _ _ lo hi => (hi.not_ge lo).elim) freq
  exact h.trans_eq (by push_cast; ring)

private lemma averaged_class_cost :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U E K : ℕ) [NeZero N], 0<K → K≤N →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → InCriticalPrimeRange N U X →
    ∀ (s : ℝ), 0≤s → ∀ (a b : ZMod N), IsUnit a → IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x,‖v x‖^2)≤1 →
    ‖averagedAt 6 R U (E*N) K s a g-averagedAt 6 R U (E*N) K s b g‖ ≤
      2*E*((N:ℝ)/K*(C*X^957)+((N:ℝ)/(K*X^80))^4*(N/K)*(6*(U:ℝ))) := by

  obtain ⟨C,cp,freq⟩ := inner_tested_prime_frequency
  refine ⟨C,cp,?_⟩
  intro N R U E K inst kp kn X x2 uX s sn a b ua ub g v hv prim supp unit
  have xp : 0<X := by linarith
  have cap : (U:ℝ)≤2*X^1002 := uX.elim
    (fun sm => sm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1≤X)
      (by decide : 1001≤1002)) (by norm_num))) And.right
  apply spectrum_cost R U E K 4 kp kn (X^80) (C*X^957) s (by positivity) (by positivity)
    sn a b ua ub g v hv prim supp unit
  intro h z hz hh t
  have e := freq N R U h.val x2 hh cap z hz g v hv prim supp unit (t*s) (by positivity)
  simpa only [primeMode,primeBand,ZMod.natCast_zmod_val] using e

/-- A multiple of the modulus beyond the support of every cofactor row. -/
noncomputable abbrev criticalGridEnd (N R b : ℕ) (W : ℝ) :=
  ⌈2*W/((R:ℝ)*b*N)⌉₊*N

/-- The log-weighted prime marks in one residue class on a prime interval.
The cofactor cutoff contains every nonzero sample of a test supported on [1,2]. -/
@[expose] noncomputable def criticalPrimeGrid {N : ℕ} (R U b : ℕ) (W : ℝ) (u : ZMod N) (g : ℝ → ℂ) :=
  let D := criticalGridEnd N R b W
  ∑ p ∈ (Ioc R U).filter (fun p => p.Prime ∧ p.Coprime N), (Real.log p:ℂ)*
    ∑ t ∈ (range D).filter (fun t : ℕ => (b:ZMod N)*p*t=u),g ((p:ℝ)*(t*(b/W)))

private lemma grid_rows {N : ℕ} (R U b : ℕ) (W : ℝ) (u : ZMod N) (g : ℝ → ℂ) (bc : b.Coprime N) :
    criticalPrimeGrid R U b W u g=primeRowAt R U (⌈2*W/((R:ℝ)*b*N)⌉₊*N) (b/W) (u*(b:ZMod N)⁻¹) g := by
  unfold criticalPrimeGrid primeRowAt; apply sum_congr rfl; intro p hp; congr 1
  unfold classRow; apply sum_congr _ (fun _ _ => rfl); apply filter_congr
  intro t _
  have pp := ZMod.coe_mul_inv_eq_one p (mem_filter.mp hp).2.2
  have bp := ZMod.coe_mul_inv_eq_one b bc
  constructor
  · intro e; calc
      (t:ZMod N) = (t*((p:ZMod N)*(p:ZMod N)⁻¹))*((b:ZMod N)*(b:ZMod N)⁻¹) := by rw [pp,bp]; ring
      _ = (((b:ZMod N)*p*t)*(b:ZMod N)⁻¹)*(p:ZMod N)⁻¹ := by ring
      _ = _ := by rw [e]
  · intro e; rw [e]
    calc
      _ = u*((p:ZMod N)*(p:ZMod N)⁻¹)*((b:ZMod N)*(b:ZMod N)⁻¹) := by ring
      _ = _ := by rw [pp,bp]; ring

/-- Uniform two-class cancellation for the actual energy test on the critical
prime band, including the part above the original mark cutoff. -/
theorem energy_prime_grid_absolute :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U b : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^1999≤W → W≤X^2001 → X^995≤R → R≤U →
    InCriticalPrimeRange N U X → 0<b → (b:ℝ)≤X^6 → b.Coprime N →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖criticalPrimeGrid R U b W a g-criticalPrimeGrid R U b W z g‖ ≤ C*X^995 := by
  obtain ⟨C,cp,main⟩ := averaged_class_cost
  let C' := 6*(C+12)+180
  refine ⟨C',by dsimp [C']; linarith,?_⟩
  intro N R U b inst W X x2 wlo whi rlo _ru uX bp bX bc a z ua uz g v hv prim left right unit
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have xn := xp.le
  have cap : (U:ℝ)≤2*X^1002 := uX.elim
    (fun sm => sm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (by decide : 1001≤1002)) (by norm_num))) And.right
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have eqN : X^1000=(N:ℝ) := by dsimp only [X]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have wp := (pow_pos xp 1999).trans_le wlo
  have rp := (pow_pos xp 995).trans_le rlo
  have br : (1:ℝ)≤b := by exact_mod_cast bp
  have bpos : 0<(b:ℝ) := by exact_mod_cast bp
  let s := (b:ℝ)/W
  have sp : 0<s := div_pos bpos wp
  let K := ⌈X^971⌉₊
  have kl : X^971≤(K:ℝ) := Nat.le_ceil _
  have kp : 0<K := by exact_mod_cast (pow_pos xp 971).trans_le kl
  have kr : 0<(K:ℝ) := by exact_mod_cast kp
  have kh : (K:ℝ)≤2*X^971 := by
    have hh := Nat.ceil_lt_add_one (pow_nonneg xn 971)
    linarith [one_le_pow₀ x1 (n:=971)]
  have kn : K≤N := by
    have keep : 2*X^971≤X^972 := (mul_le_mul_of_nonneg_right x2 (pow_nonneg xn _)).trans_eq (by ring)
    exact_mod_cast kh.trans (keep.trans ((pow_le_pow_right₀ x1 (by decide : 972≤1000)).trans_eq eqN))
  let E := ⌈2*W/((R:ℝ)*b*N)⌉₊
  have den : 0<(R:ℝ)*b*N := by positivity
  have lim : 2*W/((R:ℝ)*b*N)≤(E:ℝ) := Nat.le_ceil _
  have edge : 2≤(R:ℝ)*(E*N)*s := by
    have h := (div_le_iff₀ den).mp lim
    dsimp only [s]; field_simp; linarith only [h]
  have period_cost : (E:ℝ)*b≤3*X^6 := by
    have h := Nat.ceil_lt_add_one (show 0≤2*W/((R:ℝ)*b*N) by positivity)
    have h' := mul_le_mul_of_nonneg_right h.le bpos.le
    have cancel : (2*W/((R:ℝ)*b*N)+1)*b=2*W/((R:ℝ)*N)+b := by field_simp
    have ratio : 2*W/((R:ℝ)*N)≤2*X^6 := by
      apply (div_le_iff₀ (mul_pos rp np)).mpr
      calc
        _ ≤ 2*X^2001 := by linarith
        _ = 2*X^6*(X^995*N) := by rw [← eqN]; ring
        _ ≤ _ := by gcongr
    rw [cancel] at h'
    linarith only [h',ratio,bX]
  have periods : (E:ℝ)≤3*X^6 := (le_mul_of_one_le_right (Nat.cast_nonneg E) br).trans period_cost
  have mesh : (U:ℝ)*s≤2*b/X^997 := by
    dsimp only [s]; rw [← mul_div_assoc]
    apply (div_le_div_iff₀ wp (pow_pos xp _)).mpr
    calc
      _ ≤ (2*X^1002*b)*X^997 := by gcongr
      _ = (2*b)*X^1999 := by ring
      _ ≤ _ := by gcongr
  let A := 5*b/X^13
  have an : 0≤A := by dsimp [A]; positivity
  have six : 6*(K:ℝ)*(U*s)≤24*b/X^26 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left kh (by norm_num : (0:ℝ)≤6)) mesh
      (mul_nonneg (Nat.cast_nonneg U) sp.le) (by positivity)
    exact h.trans_eq (by field_simp; ring)
  have low : 6*(K:ℝ)*(U*s)≤1 := by
    apply six.trans; apply (div_le_one (pow_pos xp 26)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) x2 20
    norm_num at h
    exact (mul_le_mul_of_nonneg_left bX (by norm_num : (0:ℝ)≤24)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : 24≤X^20) (pow_nonneg xp.le 6)).trans_eq (by ring))
  have step : 6*(K:ℝ)*(U*s)≤A^2 := six.trans (by
    dsimp only [A]; rw [div_pow,← pow_mul]
    apply div_le_div_of_nonneg_right _ (pow_nonneg xn _)
    nlinarith only [br,mul_le_mul_of_nonneg_right br bpos.le])
  have nk : (N:ℝ)/K≤X^29 := by
    apply (div_le_iff₀ kr).mpr; rw [← eqN]
    exact (show X^1000=X^29*X^971 by ring).le.trans (mul_le_mul_of_nonneg_left kl (pow_nonneg xn _))
  have ratio : (N:ℝ)/(K*X^80)≤1/X^51 := by
    rw [← div_div]; apply (div_le_div_iff₀ (pow_pos xp 80) (pow_pos xp 51)).mpr
    exact (mul_le_mul_of_nonneg_right nk (pow_nonneg xn _)).trans_eq (by ring)
  have bad : ((N:ℝ)/(K*X^80))^4*(N/K)≤1/X^175 := by
    have h := mul_le_mul (pow_le_pow_left₀ (by positivity) ratio 4) nk (by positivity) (by positivity)
    exact h.trans_eq (by field_simp)
  let f (u : ZMod N) := primeRowAt R U (E*N) s (u*(b:ZMod N)⁻¹) g
  let sm (u : ZMod N) := averagedAt 6 R U (E*N) K s (u*(b:ZMod N)⁻¹) g
  have cost (u : ZMod N) : ‖sm u-f u‖≤90*X^995 := by
    have e := row_shift_cost R U E K kp s A sp.le an low edge step g v hv prim unit left right (u*(b:ZMod N)⁻¹)
    have eb : (E:ℝ)*A≤15*X^6/X^13 := by
      dsimp only [A]; rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (pow_nonneg xn _)
      linarith only [period_cost]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ)≤3)) eb (by positivity) (by positivity)
    exact e.trans (h.trans_eq (by field_simp; ring))
  have invb : IsUnit (b:ZMod N)⁻¹ := by
    obtain ⟨r,rval⟩ := (ZMod.isUnit_iff_coprime _ _).mpr bc
    rw [← rval,ZMod.inv_coe_unit]; exact (r⁻¹).isUnit
  have avg : ‖sm a-sm z‖≤6*(C+12)*X^995 := by
    have e := main N R U E K kp kn x2 uX s sp.le _ _ (ua.mul invb) (uz.mul invb) g v hv prim right unit
    have h := mul_le_mul bad (show 6*(U:ℝ)≤12*X^1002 by linarith only [cap]) (by positivity) (by positivity)
    have k := mul_le_mul_of_nonneg_right nk (by positivity : 0≤C*X^957)
    have ext := mul_le_mul (mul_le_mul_of_nonneg_left periods (by norm_num : (0:ℝ)≤2)) (add_le_add k h) (by positivity) (by positivity)
    refine e.trans (ext.trans ?_)
    calc
      _ = 6*C*X^992+72*X^833 := by field_simp; ring
      _ ≤ 6*C*X^995+72*X^995 := by gcongr <;> norm_num
      _ = _ := by ring
  have total : ‖f a-f z‖≤C'*X^995 := by
    calc
      _ ≤ ‖f a-sm a‖+‖sm a-sm z‖+‖sm z-f z‖ := by
        have h := (norm_sub_le_norm_sub_add_norm_sub (f a) (sm a) (f z))
        have k := norm_sub_le_norm_sub_add_norm_sub (sm a) (sm z) (f z)
        linarith only [h,k]
      _ ≤ _ := by rw [norm_sub_rev (f a)]; dsimp only [C']; linarith only [cost a,avg,cost z]
  simpa only [grid_rows R U b W a g bc,grid_rows R U b W z g bc] using total

#print axioms energy_prime_grid_absolute

/-- The uniform normalized form on the original divisor range. -/
theorem energy_prime_grid_of_range :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U b : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^1999≤W → W≤X^2001 → X^999≤R → R≤U →
    InCriticalPrimeRange N U X → 0<b → (b:ℝ)≤X → b.Coprime N →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖criticalPrimeGrid R U b W a g-criticalPrimeGrid R U b W z g‖/Real.sqrt W ≤ C/Real.sqrt X := by
  obtain ⟨C,cp,grid⟩ := energy_prime_grid_absolute
  refine ⟨C,cp,?_⟩
  intro N R U b inst W X x2 wlo whi rlo ru cap bp bx bc a z ua uz g v hv prim left right unit
  have xp : 0<X := by linarith
  have wp := (pow_pos xp 1999).trans_le wlo
  have x1 : 1≤X := by linarith
  have base := (grid N R U b W x2 wlo whi ((pow_le_pow_right₀ x1 (by decide : 995≤999)).trans rlo)
    ru cap bp (bx.trans (le_self_pow₀ x1 (by decide))) bc a z ua uz g v hv prim left right unit).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (by decide : 995≤999)) cp.le)
  have spacing : X^999*Real.sqrt X≤Real.sqrt W := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt xp.le,Real.sq_sqrt wp.le]
    exact (show (X^999)^2*X=X^1999 by ring).le.trans wlo
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr wp) (Real.sqrt_pos.mpr xp)).mpr
  exact (mul_le_mul_of_nonneg_right base (Real.sqrt_nonneg X)).trans ((mul_assoc ..).le.trans
    (mul_le_mul_of_nonneg_left spacing cp.le))

#print axioms energy_prime_grid_of_range

/-- Original endpoint, also valid for odd moduli. -/
theorem critical_energy_prime_grid :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U b : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^1999≤W → W≤X^2001 → X^999≤R → R≤U →
    (U:ℝ)≤2*X^1001 → 0<b → (b:ℝ)≤X → b.Coprime N →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖criticalPrimeGrid R U b W a g-criticalPrimeGrid R U b W z g‖/Real.sqrt W ≤ C/Real.sqrt X := by
  obtain ⟨C,cp,h⟩ := energy_prime_grid_of_range
  exact ⟨C,cp,fun N R U b inst W x2 wl wh rl ru cap => h N R U b W x2 wl wh rl ru (.inl cap)⟩

#print axioms critical_energy_prime_grid

/-- Only primes whose unshifted product is at most 2W can move a sample.
When p>N the least residue is smaller than p, making this product injective. -/
private lemma sparse_shift_cost {N : ℕ} [NeZero N] (R U K : ℕ) (kp : 0<K) (nr : N≤R)
    (W s A : ℝ) (wp : 0<W) (ws : 1≤W*s) (sn : 0≤s) (an : 0≤A)
    (low : 12*K*((U:ℝ)*s)≤1) (edge : 2≤(R:ℝ)*N*s) (step : 12*K*((U:ℝ)*s)≤A^2)
    (g v : ℝ → ℂ) (hv : MemLp v 2 volume) (prim : ∀ l r, l≤r → g r-g l=∫ x in l..r,v x)
    (unit : (∫ x,‖v x‖^2)≤1) (left : ∀ x, x≤1 → g x=0) (right : ∀ x, 2≤x → g x=0)
    (a : ZMod N) :
    ‖averagedAt 12 R U N K s a g-primeRowAt R U N s a g‖ ≤
      (2*W/N+1)*(Real.log U*A) := by
  classical
  let t (p : ℕ) := (a*(p:ZMod N)⁻¹).val
  let m (p : ℕ) := p*t p
  let S := (primeBand N R U).filter (fun p => 0<t p ∧ (m p:ℝ)≤2*W)
  have inj : Set.InjOn m S := by
    intro p hp q hq eq
    obtain ⟨pp,_⟩ := (mem_filter.mp (mem_filter.mp hp).1).2
    obtain ⟨qq,_⟩ := (mem_filter.mp (mem_filter.mp hq).1).2
    have big := nr.trans_lt (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have dv : p∣q*t q := by change p∣m q; rw [←eq]; exact dvd_mul_right ..
    rcases pp.dvd_mul.mp dv with d | d
    · exact (Nat.prime_dvd_prime_iff_eq pp qq).mp d
    · exact ((Nat.le_of_dvd (mem_filter.mp hq).2.1 d).not_gt
        ((ZMod.val_lt _).trans big)).elim
  have card : (S.card:ℝ)≤2*W/N+1 := by
    have b := divisor_row_card ⌊2*W⌋₊ N 1 (Nat.pos_of_ne_zero (NeZero.ne N)) (by decide)
      (Nat.coprime_one_left _) a (S.image m) (by
        intro n hn; obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
        refine ⟨Nat.le_floor (mem_filter.mp hp).2.2,?_,one_dvd _⟩
        simp only [m,t,Nat.cast_mul,ZMod.natCast_zmod_val]
        rw [mul_left_comm,ZMod.coe_mul_inv_eq_one p (mem_filter.mp (mem_filter.mp hp).1).2.2,mul_one])
    rw [card_image_of_injOn inj,Nat.cast_one,mul_one] at b
    exact b.trans (add_le_add (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)) le_rfl)
  let f (p t : ℕ) := g ((p:ℝ)*(t*s))
  have near (p : ℕ) (hp : p∈primeBand N R U) :
      ‖shiftAverage K 12 (classRow N (f p)) (a*(p:ZMod N)⁻¹)-
        classRow N (f p) (a*(p:ZMod N)⁻¹)‖ ≤ (if p∈S then A else 0) := by
    obtain ⟨pr,pu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have ub : (p:ℝ)≤U := by exact_mod_cast pu
    have lb : (R:ℝ)≤p := by exact_mod_cast pr.le
    have early (j : ℕ) (hj : j≤12*K) : (j:ℝ)*(p*s)≤12*K*((U:ℝ)*s) :=
      mul_le_mul (by exact_mod_cast hj) (mul_le_mul_of_nonneg_right ub sn)
        (by positivity) (by positivity)
    have lo (j : ℕ) (hj : j≤12*K) : f p j=0 := left _ (by
      rw [mul_left_comm]; exact (early j hj).trans low)
    have hi (j : ℕ) (hj : N≤j) : f p j=0 := right _ (by
      rw [← mul_assoc]; exact edge.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul lb (by exact_mod_cast hj) (by positivity) (by positivity)) sn))
    apply shiftAverage_near K kp
    intro j hj
    rw [row_shift _ _ _ _ (fun i h => lo i (h.le.trans hj)) hi]
    have single : (range N).filter (fun i : ℕ => (i:ZMod N)=a*(p:ZMod N)⁻¹)={t p} := by
      ext i
      simp only [mem_filter,mem_range,mem_singleton]
      constructor
      · rintro ⟨h,e⟩; exact (ZMod.val_natCast_of_lt h).symm.trans (congrArg ZMod.val e)
      · rintro rfl; exact ⟨ZMod.val_lt _,ZMod.natCast_zmod_val _⟩
    simp only [classRow,single,sum_singleton]
    split_ifs with h
    · let d := (p:ℝ)*j*s
      have dn : 0≤d := by dsimp [d]; positivity
      have e := sampled_shift_energy g v hv prim 1 (p*(t p*s)) d d dn le_rfl
      simp only [sum_range_one,Nat.cast_zero,zero_mul,add_zero] at e
      have delta : (p:ℝ)*((↑(t p+j):ℝ)*s)=p*(t p*s)+d := by dsimp [d]; push_cast; ring
      dsimp only [f]; rw [delta]
      apply le_of_pow_le_pow_left₀ (n:=2) (by decide) an
      exact e.trans ((mul_le_of_le_one_right dn unit).trans
        ((show d=j*((p:ℝ)*s) by dsimp [d]; ring).le.trans ((early j hj).trans step)))
    · by_cases z : t p=0
      · rw [z,zero_add,lo j hj,lo 0 (Nat.zero_le _),sub_self,norm_zero]
      have big : 2*W<(m p:ℝ) := lt_of_not_ge (fun le =>
        h (mem_filter.mpr ⟨hp,Nat.pos_of_ne_zero z,le⟩))
      have start : 2≤(p:ℝ)*(t p*s) := by
        have e := mul_le_mul_of_nonneg_right big.le sn
        simp only [m,Nat.cast_mul] at e
        rw [← mul_assoc]; linarith only [e,ws]
      have stop : 2≤(p:ℝ)*((↑(t p+j):ℝ)*s) := start.trans (by gcongr; exact Nat.le_add_right ..)
      simp only [f,right _ start,right _ stop,sub_self,norm_zero,le_refl]
  unfold averagedAt primeRowAt
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ primeBand N R U, if p∈S then Real.log U*A else 0 := by
      refine (norm_sum_le ..).trans (sum_le_sum ?_)
      intro p hp
      have pos := (mem_filter.mp hp).2.1.pos
      have up := (mem_Ioc.mp (mem_filter.mp hp).1).2
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (near p hp) (Real.log_natCast_nonneg p)).trans ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast up)) an
      · simp
    _ ≤ _ := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show S⊆primeBand N R U from filter_subset ..),
        sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card (mul_nonneg (Real.log_natCast_nonneg _) an)

/-- Beyond the old cutoff, sparse smoothing and the direct inverse estimate
give a power saving without averaging over the modulus or the unit classes. -/
private lemma local_prime_grid :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U b : ℕ) [NeZero N] (W Y : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    Even N → 8≤X → X^1999≤W → W≤X^2001 → X^1002≤R → R≤U →
    (U:ℝ)≤2*X^1064 → (U:ℝ)≤2*X*R → 0<b → (U:ℝ)*b*Y^2≤X^1066 → b.Coprime N →
    1≤Y → Y≤X^4 → (Y=1 ∨ (U:ℝ)≤2*X^1046) →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖criticalPrimeGrid R U b W a g-criticalPrimeGrid R U b W z g‖/Real.sqrt W ≤ C/(Y*Real.sqrt X) := by
  obtain ⟨C₁,c₁,freq⟩ := extended_tested_prime_frequency
  obtain ⟨C₂,c₂,mid⟩ := middle_tested_prime_frequency
  let C := C₁+C₂
  have cp : 0<C := add_pos c₁ c₂
  refine ⟨6*(C+12)+2*51120,by positivity,?_⟩
  intro N R U b inst W Y X _en x8 wl wh rl ru cap close bp bx bc y1 yh alt a z ua uz g v hv prim left right unit
  have yp : 0<Y := by linarith
  have x1 : 1≤X := by linarith
  have x2 : 2≤X := by linarith
  have xp : 0<X := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have eqN : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have wp := (pow_pos xp 1999).trans_le wl
  have sp := Real.sqrt_pos.mpr wp
  have rp := (pow_pos xp 1002).trans_le rl
  have nr : N≤R := by exact_mod_cast eqN.ge.trans ((pow_le_pow_right₀ x1 (by decide : 1000≤1002)).trans rl)
  have b1 : 1≤(b:ℝ) := by exact_mod_cast bp
  have bpos : 0<(b:ℝ) := by exact_mod_cast bp
  let s := (b:ℝ)/W
  have sn : 0<s := div_pos bpos wp
  have ws : 1≤W*s := by dsimp only [s]; rwa [mul_div_cancel₀ _ wp.ne']
  have rn : 2*W≤(R:ℝ)*N := calc
    _ ≤ X*X^2001 := mul_le_mul x2 wh wp.le xp.le
    _ = X^1002*N := by rw [←eqN]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right rl np.le
  have edge : 2≤(R:ℝ)*N*s := by linarith only [ws,mul_le_mul_of_nonneg_right rn sn.le]
  have periods : ⌈2*W/((R:ℝ)*b*N)⌉₊=1 := by
    have h : 2*W/((R:ℝ)*b*N)≤1 := (div_le_one (by positivity)).mpr
      (rn.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right rp.le b1) np.le))
    exact le_antisymm (Nat.ceil_le.mpr (by simpa using h)) (Nat.ceil_pos.mpr (by positivity))
  -- Localize both the Fourier summation and the shift length to W/(Rb).
  let L := W/((R:ℝ)*b)
  have lp : 0<L := by dsimp [L]; positivity
  have ls : L*(R*s)=1 := by dsimp only [L,s]; field_simp
  have ll : X^933*Y^2≤L := by
    apply (le_div_iff₀ (by positivity : 0<(R:ℝ)*b)).mpr
    calc
      _ = X^933*((R:ℝ)*b*Y^2) := by ring
      _ ≤ X^933*X^1066 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans (by gcongr : (R:ℝ)*b*Y^2≤(U:ℝ)*b*Y^2) bx
      _ = X^1999 := by ring
      _ ≤ _ := wl
  have l1 : 1≤L := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x1) (one_le_pow₀ y1)).trans ll
  have lh : 2*L≤N := by
    have h := mul_le_mul_of_nonneg_left edge lp.le
    linarith only [h,congrArg (fun y : ℝ => y*N) ls]
  let T := ⌈2*L⌉₊
  have tn : T≤N := Nat.ceil_le.mpr lh
  have th : (T:ℝ)≤3*L := by linarith [Nat.ceil_lt_add_one (show 0≤2*L by positivity)]
  let K := ⌈L/(X^4*Y^2)⌉₊
  have kl : L/(X^4*Y^2)≤(K:ℝ) := Nat.le_ceil _
  have kr := (show 0<L/(X^4*Y^2) by positivity).trans_le kl
  have kp : 0<K := by exact_mod_cast kr
  have km : X^929≤L/(X^4*Y^2) := (le_div_iff₀ (show 0<X^4*Y^2 by positivity)).mpr (by rw [←mul_assoc,←pow_add]; exact ll)
  have kh : (K:ℝ)≤2*(L/(X^4*Y^2)) := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0≤L/(X^4*Y^2)),km,one_le_pow₀ x1 (n:=929)]
  have kn : K≤N := by
    apply Nat.ceil_le.mpr
    exact (div_le_self lp.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x1) (one_le_pow₀ y1))).trans (by linarith)
  have tk : (T:ℝ)/K≤3*(X^4*Y^2) := by
    apply (div_le_iff₀ kr).mpr
    exact th.trans (by linarith only [(div_le_iff₀ (show 0<X^4*Y^2 by positivity)).mp kl])
  have ratio : (N:ℝ)/(K*X^80)≤1/X^9 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,←eqN]
    exact (show X^1000*X^9=X^929*X^80 by ring).le.trans
      (mul_le_mul_of_nonneg_right (km.trans kl) (by positivity))
  let A := 8/(X*Real.sqrt X*Y)
  have st : 12*K*((U:ℝ)*s)≤A^2 := calc
    _ ≤ 12*(2*(L/(X^4*Y^2)))*(2*X*R*s) := by gcongr
    _ = 48*(L*(R*s))/(X^3*Y^2) := by field_simp; ring
    _ ≤ A^2 := by
      rw [ls,mul_one]; dsimp only [A]
      rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt xp.le,←pow_succ]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have low := st.trans (pow_le_one₀ (by dsimp [A]; positivity)
    ((div_le_one (by positivity : 0<X*Real.sqrt X*Y)).mpr
      ((x8.trans (le_mul_of_one_le_right xp.le (Real.one_le_sqrt.mpr x1))).trans (le_mul_of_one_le_right (by positivity) y1))) (n:=2))
  have wi : (N:ℝ)≤W := eqN.ge.trans ((pow_le_pow_right₀ x1 (by decide : 1000≤1999)).trans wl)
  have logU : Real.log U≤2130*Real.sqrt X := by
    have uc : (U:ℝ)≤X^1065 := cap.trans ((mul_le_mul_of_nonneg_right x2 (pow_nonneg xp.le _)).trans_eq (by ring))
    have h := Real.log_le_log (rp.trans_le (by exact_mod_cast ru : (R:ℝ)≤U)) uc
    rw [Real.log_pow] at h; push_cast at h
    have lg := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/2)
    rw [←Real.sqrt_eq_rpow] at lg; linarith
  let f (u : ZMod N) := primeRowAt R U N s (u*(b:ZMod N)⁻¹) g
  let sm (u : ZMod N) := averagedAt 12 R U N K s (u*(b:ZMod N)⁻¹) g
  have shift (u : ZMod N) : ‖sm u-f u‖*(Y*Real.sqrt X)≤51120*Real.sqrt W := by
    have h := sparse_shift_cost R U K kp nr W s A wp ws sn.le (by dsimp [A]; positivity)
      low edge st g v hv prim unit left right (u*(b:ZMod N)⁻¹)
    have c : 2*W/N+1≤3*W/N := by field_simp; linarith
    have root : Real.sqrt W≤N*Real.sqrt X := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow,Real.sq_sqrt xp.le,←eqN]
      exact ⟨by positivity,wh.trans_eq (by ring)⟩
    calc
      _ ≤ (3*W/N)*(2130*Real.sqrt X*A)*(Y*Real.sqrt X) := mul_le_mul_of_nonneg_right
        (h.trans (mul_le_mul c (mul_le_mul_of_nonneg_right logU (by dsimp [A]; positivity))
          (mul_nonneg (Real.log_natCast_nonneg _) (by dsimp [A]; positivity)) (by positivity))) (by positivity)
      _ = 51120*(Real.sqrt W/(N*Real.sqrt X))*Real.sqrt W := by
        dsimp only [A]; field_simp; simp only [Real.sq_sqrt xp.le,Real.sq_sqrt wp.le]; ring
      _ ≤ _ := by
        have one := (div_le_one (by positivity : 0<(N:ℝ)*Real.sqrt X)).mpr root
        exact mul_le_mul_of_nonneg_right (by linarith) sp.le
  have invb : IsUnit (b:ZMod N)⁻¹ := by
    obtain ⟨r,rval⟩ := (ZMod.isUnit_iff_coprime _ _).mpr bc
    rw [←rval,ZMod.inv_coe_unit]; exact (r⁻¹).isUnit
  have avg : ‖sm a-sm z‖*Y≤6*(C+12)*X^999 := by
    have vanish (h u : ZMod N) (t : ℕ) (lo : T≤t) (_ : t<1*N) :
        primeMode R U t s h u g=0 := by
      apply sum_eq_zero
      intro p hp
      have lb : (R:ℝ)≤p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
      have lt' : 2*L≤(t:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast lo)
      have big : 2≤(p:ℝ)*(t*s) := calc
        _ = (R:ℝ)*(2*L*s) := by linarith only [ls]
        _ ≤ _ := by gcongr
      rw [right _ big,zero_mul]
    have h := short_spectrum_cost R U 1 K 10 T kp kn (X^80) (C*X^995/Y^3) s (by positivity)
      (by positivity) sn.le _ _ (ua.mul invb) (uz.mul invb) g v hv prim right unit
      (by simpa using tn) vanish (by
        intro h u hu gd t
        have ts : 0≤(t:ℝ)*s := by positivity
        apply (le_div_iff₀ (by positivity : 0<Y^3)).mpr
        rcases alt with one|small
        · rw [one,one_pow,mul_one]
          have e := freq N R U h.val x2 gd cap u hu g v hv prim right unit (t*s) ts
          simp only [ZMod.natCast_zmod_val] at e
          exact e.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
        · have e := mid N R U h.val x2 gd small u hu g v hv prim right unit (t*s) ts
          simp only [ZMod.natCast_zmod_val] at e
          exact (mul_le_mul e (pow_le_pow_left₀ yp.le yh 3) (by positivity) (by positivity)).trans
            ((show C₂*X^983*(X^4)^3=C₂*X^995 by ring).le.trans
              (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))))
    rw [one_mul] at h
    apply (mul_le_mul_of_nonneg_right h yp.le).trans
    calc
      _ ≤ 2*(3*(X^4*Y^2))*(C*X^995/Y^3+(1/X^9)^10*(6*(2*X^1064)))*Y := by gcongr
      _ = 6*(C*X^999+12*X^978*Y^3) := by field_simp; ring
      _ ≤ 6*(C*X^999+12*X^978*(X^4)^3) := by gcongr
      _ = 6*(C*X^999+12*X^990) := by ring
      _ ≤ _ := by linarith only [pow_le_pow_right₀ x1 (by decide : 990≤999)]
  have spacing : X^999*Real.sqrt X≤Real.sqrt W := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) sp.le
    rw [mul_pow,Real.sq_sqrt xp.le,Real.sq_sqrt wp.le]
    exact (show (X^999)^2*X=X^1999 by ring).le.trans wl
  rw [grid_rows R U b W a g bc,grid_rows R U b W z g bc,periods,one_mul]
  apply (div_le_div_iff₀ sp (mul_pos yp (Real.sqrt_pos.mpr xp))).mpr
  change ‖f a-f z‖*(Y*Real.sqrt X)≤_
  have tri := norm_sub_le_norm_sub_add_norm_sub (f a) (sm a) (f z)
  rw [norm_sub_rev (f a) (sm a)] at tri
  have tri' := norm_sub_le_norm_sub_add_norm_sub (sm a) (sm z) (f z)
  have avg' := (mul_le_mul_of_nonneg_right avg (Real.sqrt_nonneg X)).trans
    ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left spacing (by positivity)))
  linarith only [mul_le_mul_of_nonneg_right tri (mul_nonneg yp.le (Real.sqrt_nonneg X)),
    mul_le_mul_of_nonneg_right tri' (mul_nonneg yp.le (Real.sqrt_nonneg X)),shift a,shift z,avg']

/-- Assemble at most sixty-three intervals, each with its own shift scale. -/
private lemma variable_energy_grid :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U b : ℕ) [NeZero N] (W Y : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    Even N → 8≤X → X^1999≤W → W≤X^2001 → X^1002≤R → R≤U →
    (U:ℝ)≤2*X^1064 → 0<b → (U:ℝ)*b*Y^2≤X^1066 → b.Coprime N →
    1≤Y → Y≤X^4 → (Y=1 ∨ (U:ℝ)≤2*X^1046) →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖criticalPrimeGrid R U b W a g-criticalPrimeGrid R U b W z g‖/Real.sqrt W ≤ C/(Y*Real.sqrt X) := by
  obtain ⟨C,cp,localBound⟩ := local_prime_grid
  refine ⟨63*C,by positivity,?_⟩
  intro N R U b inst W Y X en x8 wl wh rl ru cap bp bx bc y1 yh alt a z ua uz g v hv prim left right unit
  have yp : 0<Y := by linarith
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have x2 : 2≤X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  have eqN : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have period (M : ℕ) (rm : R≤M) : criticalGridEnd N M b W=N := by
    have ml := rl.trans (show (R:ℝ)≤M by exact_mod_cast rm)
    have mp := (pow_pos xp 1002).trans_le ml
    have rn : 2*W≤(M:ℝ)*b*N := calc
      _ ≤ X*X^2001 := mul_le_mul x2 wh wp.le xp.le
      _ = X^1002*N := by rw [←eqN]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (ml.trans (le_mul_of_one_le_right mp.le
        (by exact_mod_cast bp))) (Nat.cast_nonneg _)
    have pos := (show (0:ℝ)<2*W by positivity).trans_le rn
    have h := (div_le_one pos).mpr rn
    have ce : ⌈2*W/((M:ℝ)*b*N)⌉₊=1 :=
      le_antisymm (Nat.ceil_le.mpr (by simpa using h)) (Nat.ceil_pos.mpr (by positivity))
    simp only [criticalGridEnd,ce,one_mul]
  let F (l u : ℕ) := criticalPrimeGrid l u b W a g-criticalPrimeGrid l u b W z g
  have piece (l u : ℕ) (lo : R≤l) (lu : l≤u) (hi : u≤U) (close : (u:ℝ)≤2*X*l) :
      ‖F l u‖/Real.sqrt W≤C/(Y*Real.sqrt X) :=
    localBound N l u b W Y en x8 wl wh (rl.trans (by exact_mod_cast lo)) lu
      ((show (u:ℝ)≤U by exact_mod_cast hi).trans cap) close bp
      (le_trans (by gcongr : (u:ℝ)*b*Y^2≤(U:ℝ)*b*Y^2) bx) bc y1 yh
      (alt.imp_right fun h => (by exact_mod_cast hi : (u:ℝ)≤U).trans h) a z ua uz g v hv prim left right unit
  have block (k u : ℕ) (lo : R≤u) (hi : u≤U) (lim : (u:ℝ)≤2*X^(1002+k)) :
      ‖F R u‖/Real.sqrt W≤(k+1:ℝ)*(C/(Y*Real.sqrt X)) := by
    induction k generalizing u with
    | zero =>
      simp only [Nat.cast_zero,zero_add,one_mul]
      exact piece R u le_rfl lo hi (lim.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (rl.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) x1)) (by norm_num)))
    | succ k ih =>
      let M := ⌊2*X^(1002+k)⌋₊
      have close : (u:ℝ)≤2*X*M := by
        have floor : X^(1002+k)≤(M:ℝ) := by
          have gt : 2*X^(1002+k)<(M:ℝ)+1 := Nat.lt_floor_add_one _
          linarith only [gt,one_le_pow₀ x1 (n:=1002+k)]
        exact lim.trans (by rw [←Nat.add_assoc,pow_succ,mul_assoc,mul_comm (X^(1002+k))]; gcongr)
      have cost : 0≤C/(Y*Real.sqrt X) := by positivity
      push_cast
      rw [add_mul,one_mul]
      by_cases um : u≤M
      · exact (ih u lo hi ((by exact_mod_cast um : (u:ℝ)≤M).trans
          (Nat.floor_le (by positivity)))).trans (le_add_of_nonneg_right cost)
      have mu := (lt_of_not_ge um).le
      by_cases rm : R≤M
      · have split (w : ZMod N) : criticalPrimeGrid R u b W w g =
            criticalPrimeGrid R M b W w g + criticalPrimeGrid M u b W w g := by
          simp only [criticalPrimeGrid,period R le_rfl,period M rm,sum_filter]
          exact (sum_Ioc_consecutive _ rm mu).symm
        have eq : F R u=F R M+F M u := by
          dsimp only [F]; rw [split a,split z,add_sub_add_comm]
        rw [eq]
        exact (div_le_div_of_nonneg_right (norm_add_le ..) (Real.sqrt_nonneg _)).trans
          (by
            rw [add_div]
            exact add_le_add (ih M rm (mu.trans hi) (Nat.floor_le (by positivity)))
              (piece M u rm mu hi close))
      · exact (piece R u le_rfl lo hi (close.trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (lt_of_not_ge rm).le) (by positivity)))).trans
          (le_add_of_nonneg_left (by positivity))
  exact (block 62 U ru le_rfl cap).trans_eq (by push_cast; ring)

theorem wide_energy_prime_grid :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U b : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    Even N → 8≤X → X^1999≤W → W≤X^2001 → X^1002≤R → R≤U →
    (U:ℝ)≤2*X^1064 → 0<b → (b:ℝ)≤X → b.Coprime N →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖criticalPrimeGrid R U b W a g-criticalPrimeGrid R U b W z g‖/Real.sqrt W ≤ C/Real.sqrt X := by
  obtain ⟨C,cp,h⟩ := variable_energy_grid
  refine ⟨C,cp,?_⟩
  intro N R U b inst W X en x8 wl wh rl ru cap bp bx bc
  have bound : (U:ℝ)*b*1^2≤X^1066 := by
    have xp : 0<X := by linarith
    rw [one_pow,mul_one]
    exact (mul_le_mul (cap.trans (mul_le_mul_of_nonneg_right (by linarith : 2≤X)
      (pow_nonneg xp.le _))) bx (by positivity) (by positivity)).trans_eq (by ring)
  simpa only [one_mul] using h N R U b W 1 en x8 wl wh rl ru cap bp bound bc le_rfl
    (one_le_pow₀ (by linarith : 1≤X)) (.inl rfl)

#print axioms wide_energy_prime_grid

/-- A shorter interval with room to sum a larger family of cofactor divisors. -/
theorem middle_energy_prime_grid :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U b : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    Even N → 8≤X → X^1999≤W → W≤X^2001 → X^1002≤R → R≤U →
    (U:ℝ)≤2*X^1046 → 0<b → (b:ℝ)≤X^6 → b.Coprime N →
    ∀ (a z : ZMod N), IsUnit a → IsUnit z → ∀ (g v : ℝ → ℂ),
    MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 →
    ‖criticalPrimeGrid R U b W a g-criticalPrimeGrid R U b W z g‖/Real.sqrt W ≤ C/(X^4*Real.sqrt X) := by
  obtain ⟨C,cp,h⟩ := variable_energy_grid
  refine ⟨C,cp,?_⟩
  intro N R U b inst W X en x8 wl wh rl ru cap bp bx bc
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have bound : (U:ℝ)*b*(X^4)^2≤X^1066 := calc
    _ ≤ (X*X^1046)*X^6*(X^4)^2 := by
      have u := cap.trans (mul_le_mul_of_nonneg_right (by linarith : 2≤X) (pow_nonneg xp.le _))
      gcongr
    _ = X^1061 := by ring
    _ ≤ _ := pow_le_pow_right₀ x1 (by decide)
  exact h N R U b W (X^4) en x8 wl wh rl ru
    (cap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (by decide : 1046≤1064)) (by norm_num)))
    bp bound bc (one_le_pow₀ x1) le_rfl (.inr cap)

#print axioms middle_energy_prime_grid

end HypothesisS
