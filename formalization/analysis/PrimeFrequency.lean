module
public import PrimeInverse

/-! Prime inverse frequencies after reduction to their conductor and energy testing. -/
public section
open Finset Complex
namespace HypothesisS

private lemma scaled_character {N q : ℕ} [NeZero N] [NeZero q] (g k : ℕ) (gp : 0<g)
    (Nq : g*q=N) (qN : q∣N) (z : ZMod N) :
    ZMod.stdAddChar (((g*k:ℕ):ZMod N)*z)=
      ZMod.stdAddChar ((k:ZMod q)*(ZMod.castHom qN (ZMod q) z)) := by
  have base (j : ℕ) : ZMod.stdAddChar (((g*k:ℕ):ZMod N)*(j:ZMod N)) =
      ZMod.stdAddChar ((k:ZMod q)*(j:ZMod q)) := by
    have left : (((g*k:ℕ):ZMod N)*(j:ZMod N))=(((g*k*j:ℕ):ℤ):ZMod N) := by push_cast; ring
    have right : ((k:ZMod q)*(j:ZMod q))=(((k*j:ℕ):ℤ):ZMod q) := by push_cast; ring
    rw [left,right,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
    congr 1
    have cast : (N:ℂ)=(g:ℂ)*q := by exact_mod_cast Nq.symm
    push_cast; rw [cast]; field_simp [show (g:ℂ)≠0 by exact_mod_cast gp.ne',
      show (q:ℂ)≠0 by exact_mod_cast NeZero.ne q]
  simpa only [← map_natCast (ZMod.castHom qN (ZMod q)) z.val,ZMod.natCast_zmod_val] using base z.val

private lemma project_inverse {N q : ℕ} (qN : q∣N) (p : ℕ) (pc : p.Coprime N) :
    ZMod.castHom qN (ZMod q) (p:ZMod N)⁻¹=(p:ZMod q)⁻¹ := by
  let r := ZMod.castHom qN (ZMod q)
  have h := congrArg r (ZMod.coe_mul_inv_eq_one p pc)
  simp only [map_mul,map_natCast,map_one] at h
  have reduced := ZMod.coe_mul_inv_eq_one p (pc.coprime_dvd_right qN)
  change r (p:ZMod N)⁻¹=_
  linear_combination (p:ZMod q)⁻¹*h-r (p:ZMod N)⁻¹*reduced

/-- Original-modulus version, uniform over frequencies of large conductor,
including nonunit frequencies. -/
theorem critical_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N], L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → ((N.gcd h:ℕ):ℝ)≤X^20 → (U:ℝ)≤2*X^1001 → ∀ b : ZMod N, IsUnit b →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹))‖≤C*X^982 := by
  obtain ⟨C,cp,prime⟩ := critical_prime_inverse
  refine ⟨C,cp,?_⟩
  intro N L U h inst lu X x2 small cap b ub
  let g := N.gcd h
  let q := N/g
  let k := h/g
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  have gp : 0<g := Nat.gcd_pos_of_pos_left h hn
  have gq : g*q=N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N h)
  have gk : g*k=h := Nat.mul_div_cancel' (Nat.gcd_dvd_right N h)
  have dv : q∣N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N h)
  have : NeZero q := ⟨fun zero => by rw [zero,mul_zero] at gq; omega⟩
  let r := ZMod.castHom dv (ZMod q)
  have kc : k.Coprime q := by
    change Nat.gcd (h/g) (N/g)=1
    rw [Nat.gcd_div (Nat.gcd_dvd_right N h) (Nat.gcd_dvd_left N h),Nat.gcd_comm h N,Nat.div_self gp]
  have unit := ((ZMod.isUnit_iff_coprime _ _).mpr kc).mul (ub.map r)
  have xn : 0<X := by linarith
  have exactN : X^1000=(N:ℝ) := by
    dsimp only [X]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have qlo : X^980≤(q:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0<X^20 from pow_pos xn _)
    calc
      X^980*X^20 = (N:ℝ) := by rw [← pow_add]; exact exactN
      _ = (q:ℝ)*g := by exact_mod_cast ((Nat.mul_comm q g).trans gq).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)
  have eqp (p : ℕ) (pc : p.Coprime N) :
      ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹))=ZMod.stdAddChar (((k:ZMod q)*r b)*(p:ZMod q)⁻¹) := by
    rw [← gk,scaled_character g k gp gq dv,map_mul (ZMod.castHom dv (ZMod q)),project_inverse dv p pc,mul_assoc]
  calc
    _ = ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
        (Real.log p:ℂ)*ZMod.stdAddChar (((k:ZMod q)*r b)*(p:ZMod q)⁻¹)‖ := by
      congr 1; apply sum_congr rfl; intro p hp; rw [eqp p (mem_filter.mp hp).2.2]
    _ ≤ _ := prime N q L U hn dv lu x2 qlo cap _ unit

#print axioms critical_prime_frequency

open MeasureTheory
open scoped Interval

private lemma partial_sum_test (L U : ℕ) (f w : ℕ → ℂ) (C : ℝ)
    (bounds : ∀ j≤U, ‖∑ n ∈ Ioc L j,w n‖≤C) :
    ‖∑ n ∈ Ioc L U,f n*w n‖≤(‖f U‖+∑ j ∈ range U,‖f j-f (j+1)‖)*C := by
  let d (j : ℕ) := f j-f (j+1)
  have tel (T : ℕ) : ∑ j ∈ range T,d j=f 0-f T := by
    induction T with
    | zero => simp
    | succ t ih => rw [sum_range_succ,ih]; dsimp only [d]; abel
  have rep (n : ℕ) (nu : n≤U) : f n=f U+∑ j ∈ range U,if n≤j then d j else 0 := by
    rw [← sum_filter,show (range U).filter (fun j => n≤j)=Ico n U by ext j; simp [and_comm],
      sum_Ico_eq_sub _ nu,tel,tel]; abel
  have id : (∑ n ∈ Ioc L U,f n*w n)=f U*(∑ n ∈ Ioc L U,w n)+
      ∑ j ∈ range U,d j*∑ n ∈ Ioc L j,w n := by
    calc
      _ = ∑ n ∈ Ioc L U, (f U*w n+∑ j ∈ range U,if n≤j then d j*w n else 0) := by
        apply sum_congr rfl; intro n hn
        rw [rep n (mem_Ioc.mp hn).2,add_mul,sum_mul]
        congr 1; apply sum_congr rfl; intro j _; split_ifs <;> simp
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,sum_comm]; congr 1; apply sum_congr rfl; intro j hj
        rw [← sum_filter,mul_sum]; congr 1; ext n
        have ju := mem_range.mp hj; simp only [mem_filter,mem_Ioc]; omega
  rw [id,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bounds U le_rfl) (norm_nonneg _)
  · rw [sum_mul]; refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j hj; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bounds j (mem_range.mp hj).le) (norm_nonneg _)

/-- A sampled energy test in the prime variable, at the original modulus. -/
private lemma tested_prime_frequency_local :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → ((N.gcd h:ℕ):ℝ)≤X^20 → (U:ℝ)≤2*X^1001 → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s → (U:ℝ)*s≤4 →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^982 := by
  obtain ⟨C,cp,base⟩ := critical_prime_frequency
  refine ⟨4*C,by positivity,?_⟩
  intro N L U h inst X x2 gcd cap b ub g v hv prim support unit s sn us
  let w (n : ℕ) : ℂ := if n.Prime ∧ n.Coprime N then
    (Real.log n:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(n:ZMod N)⁻¹)) else 0
  have xn : 0<X := by linarith
  have pre (j : ℕ) (hj : j≤U) : ‖∑ n ∈ Ioc L j,w n‖≤C*X^982 := by
    by_cases lj : L≤j
    · dsimp only [w]; rw [← sum_filter]
      exact base N L j h lj x2 gcd ((show (j:ℝ)≤U by exact_mod_cast hj).trans cap) b ub
    · rw [Ioc_eq_empty_of_le (by omega : j≤L),sum_empty,norm_zero]; positivity
  let f (n : ℕ) := g (n*s)
  have se := sampled_shift_energy g v hv prim U 0 s s sn le_rfl
  have eq (j : ℕ) : ‖f j-f (j+1)‖=‖g (0+j*s+s)-g (0+j*s)‖ := by
    dsimp only [f]; rw [norm_sub_rev]; push_cast; ring_nf
  have cs := sq_sum_le_card_mul_sum_sq (s:=range U) (f:=fun j => ‖f j-f (j+1)‖)
  rw [card_range] at cs
  have var : (∑ j ∈ range U,‖f j-f (j+1)‖)≤2 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
    refine cs.trans ?_
    simp_rw [eq]
    have e := se.trans ((mul_le_mul_of_nonneg_left unit sn).trans_eq (mul_one s))
    exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg U)).trans (by linarith)
  have endcap := energy_test_bound g v hv prim support unit (U*s) (mul_nonneg (Nat.cast_nonneg _) sn)
  have cut := partial_sum_test L U f w (C*X^982) pre
  have eqSum : (∑ n ∈ Ioc L U,f n*w n)=∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹))) := by
    rw [sum_filter]; apply sum_congr rfl; intro p _; dsimp only [w,f]; split_ifs <;> simp
  rw [← eqSum]
  exact cut.trans ((mul_le_mul_of_nonneg_right (by change ‖g ((U:ℝ)*s)‖+_≤4; linarith : ‖f U‖+(∑ j ∈ range U,‖f j-f (j+1)‖)≤4)
    (by positivity : 0≤C*X^982)).trans_eq (by ring))


/-- Uniform energy testing at any nonnegative scale. Support truncates the
prime interval before the variation estimate is applied. -/
theorem critical_tested_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → ((N.gcd h:ℕ):ℝ)≤X^20 → (U:ℝ)≤2*X^1001 → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^982 := by
  classical
  obtain ⟨C,cp,h⟩ := tested_prime_frequency_local
  refine ⟨C,cp,?_⟩
  intro N L U i inst X x2 gi uX b ub g v hv prim zero unit s sn
  let A (Y : ℕ) := (Ioc L Y).filter (fun p => p.Prime ∧ p.Coprime N)
  let S := (A U).filter (fun p : ℕ => (p:ℝ)*s≤2)
  let f (p : ℕ) := g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((i:ZMod N)*(b*(p:ZMod N)⁻¹)))
  have small : (∑ p ∈ A U,f p)=∑ p ∈ S,f p := by
    symm; apply sum_subset (filter_subset _ _); intro p hp no
    have gt : 2≤(p:ℝ)*s := (lt_of_not_ge (fun le => no (mem_filter.mpr ⟨hp,le⟩))).le
    dsimp only [f]; rw [zero _ gt,zero_mul]
  change ‖∑ p ∈ A U,f p‖≤_; rw [small]
  by_cases ne : S.Nonempty
  · let V := S.max' ne
    have vm : V∈S := max'_mem _ ne
    have y := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp vm).1).1).2
    have vs := (mem_filter.mp vm).2
    have eq : S=A V := by
      ext p; constructor
      · intro hp; obtain ⟨w,co⟩ := mem_filter.mp (mem_filter.mp hp).1
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp w).1,le_max' _ _ hp⟩,co⟩
      · intro hp; obtain ⟨w,co⟩ := mem_filter.mp hp; obtain ⟨lp,pv⟩ := mem_Ioc.mp w
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lp,pv.trans y⟩,co⟩,
          (mul_le_mul_of_nonneg_right (show (p:ℝ)≤V by exact_mod_cast pv) sn).trans vs⟩
    rw [eq]; exact h N L V i x2 gi ((show (V:ℝ)≤U by exact_mod_cast y).trans uX) b ub g v hv prim zero unit s sn (by linarith)
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,norm_zero]; exact mul_nonneg cp.le (pow_nonneg (by linarith) _)

#print axioms critical_tested_prime_frequency

end HypothesisS
