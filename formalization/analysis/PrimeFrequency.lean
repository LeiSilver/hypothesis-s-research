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
private lemma reduced_prime_frequency (u e : ℕ)
    (base : ∃ C : ℝ, 0<C ∧ ∀ (N q L U : ℕ) [NeZero q], 0<N → q∣N → L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → (U:ℝ)≤2*X^u → ∀ a : ZMod q, IsUnit a →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹)‖ ≤ C*X^e) :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N], L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → ((N.gcd h:ℕ):ℝ)≤X^80 → (U:ℝ)≤2*X^u → ∀ b : ZMod N, IsUnit b →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹))‖≤C*X^e := by
  obtain ⟨C,cp,prime⟩ := base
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
  have qlo : X^920≤(q:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0<X^80 from pow_pos xn _)
    calc
      X^920*X^80 = (N:ℝ) := by rw [← pow_add]; exact exactN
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

theorem critical_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N], L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → ((N.gcd h:ℕ):ℝ)≤X^80 → (U:ℝ)≤2*X^1001 → ∀ b : ZMod N, IsUnit b →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹))‖≤C*X^982 :=
  reduced_prime_frequency 1001 982 critical_prime_inverse

#print axioms critical_prime_frequency

/-- On an even modulus, powers of two enlarge the ambient modulus without
changing the primes screened out by the original coprimality condition. -/
private lemma lift_prime_frequency (d e : ℕ) (de : d+e+1≤80) :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U h : ℕ) [NeZero N], Even N → R≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → (N.gcd h:ℝ)≤X^e → (U:ℝ)≤2*X^(1000+d+1) → ∀ u : ZMod N, IsUnit u →
    ‖∑ p ∈ (Ioc R U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(u*(p:ZMod N)⁻¹))‖≤C*X^(982+d) := by
  classical
  obtain ⟨C,cp,base⟩ := critical_prime_frequency
  refine ⟨2*C,by positivity,?_⟩
  intro N R U h inst en ru X x2 dh cap u hu
  let l := Nat.log 2 ⌊X^d⌋₊+1
  let A := 2^l
  let M := A*N
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have np := Nat.pos_of_ne_zero (NeZero.ne N)
  have ap : 0<A := by dsimp [A]; positivity
  have mp := Nat.mul_pos ap np
  have : NeZero M := ⟨mp.ne'⟩
  have xA : X^d≤(A:ℝ) := (Nat.lt_floor_add_one (X^d)).le.trans (by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) ⌊X^d⌋₊)
  have ax : (A:ℝ)≤2*X^d := by
    have pos := Nat.floor_pos.mpr (one_le_pow₀ x1 (n:=d))
    have h0 := Nat.pow_log_le_self 2 pos.ne'
    dsimp only [A,l]; rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul_of_nonneg_left ((show ((2^Nat.log 2 ⌊X^d⌋₊:ℕ):ℝ)≤⌊X^d⌋₊ by exact_mod_cast h0).trans (Nat.floor_le (pow_nonneg xp.le d))) (by norm_num)
  have eqN : X^1000=(N:ℝ) := by dsimp only [X]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  let Y := (M:ℝ)^((1:ℝ)/1000)
  have eqM : Y^1000=(M:ℝ) := by dsimp only [Y]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have yn : 0≤Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ml : X^(1000+d)≤(M:ℝ) := by
    dsimp only [M]; rw [Nat.cast_mul,← eqN]
    exact (show X^(1000+d)=X^d*X^1000 by rw [pow_add,mul_comm]).le.trans (mul_le_mul_of_nonneg_right xA (pow_nonneg xp.le _))
  have mh : (M:ℝ)≤2*X^(1000+d) := by
    dsimp only [M]; rw [Nat.cast_mul,← eqN]
    exact (mul_le_mul_of_nonneg_right ax (pow_nonneg xp.le _)).trans_eq (by rw [pow_add,mul_assoc,mul_comm (X^d)])
  have xy : X≤Y := by
    apply le_of_pow_le_pow_left₀ (n:=1000) (by decide) yn
    rw [eqM]; exact (pow_le_pow_right₀ x1 (by omega : 1000≤1000+d)).trans ml
  have yl : X^(1000+d+1)≤Y^1001 := by
    rw [show X^(1000+d+1)=X^(1000+d)*X by rw [pow_succ],show Y^1001=Y^1000*Y by ring,eqM]
    exact mul_le_mul ml xy xp.le (Nat.cast_nonneg _)
  have cost : Y^982≤2*X^(982+d) := by
    apply le_of_pow_le_pow_left₀ (n:=1000) (by decide) (by positivity)
    calc
      _ = (Y^1000)^982 := by ring
      _ ≤ (2*X^(1000+d))^982 := pow_le_pow_left₀ (by positivity) (eqM.le.trans mh) _
      _ ≤ _ := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide : 982≤1000))
          (pow_le_pow_right₀ x1 (by omega)) (by positivity) (by positivity)
  have nM : N∣M := dvd_mul_left ..
  have two : 2∣N := even_iff_two_dvd.mp en
  have lift (p : ℕ) : p.Coprime M ↔ p.Coprime N := by
    constructor
    · intro h; exact h.coprime_dvd_right nM
    · intro h; exact Nat.coprime_mul_iff_right.mpr ⟨(h.coprime_dvd_right two).pow_right _,h⟩
  let u' := (u.val:ZMod M)
  have un : u.val.Coprime N := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hu)
  have uu : IsUnit u' := (ZMod.isUnit_iff_coprime _ _).mpr ((lift _).mpr un)
  have gd : ((M.gcd (A*h):ℕ):ℝ)≤Y^80 := by
    dsimp only [M]; rw [Nat.gcd_mul_left,Nat.cast_mul]
    have h := mul_le_mul ax dh (Nat.cast_nonneg _) (by positivity)
    rw [mul_assoc,← pow_add] at h
    refine h.trans ((mul_le_mul_of_nonneg_right x2 (pow_nonneg xp.le _)).trans ?_)
    rw [mul_comm,← pow_succ]
    apply (pow_le_pow_right₀ x1 de).trans
    exact pow_le_pow_left₀ xp.le xy 80
  have hh := base M R U (A*h) ru (x2.trans xy) gd (cap.trans (mul_le_mul_of_nonneg_left yl (by norm_num))) u' uu
  have eqp (p : ℕ) (pc : p.Coprime N) :
      ZMod.stdAddChar (((A*h:ℕ):ZMod M)*(u'*(p:ZMod M)⁻¹))=ZMod.stdAddChar ((h:ZMod N)*(u*(p:ZMod N)⁻¹)) := by
    rw [scaled_character A h ap rfl nM,map_mul (ZMod.castHom nM (ZMod N)),project_inverse nM p ((lift p).mpr pc)]
    simp [u']
  have cond : (Ioc R U).filter (fun p => p.Prime ∧ p.Coprime M)=(Ioc R U).filter (fun p => p.Prime ∧ p.Coprime N) := by
    apply filter_congr; intro p _; rw [lift]
  rw [cond] at hh
  have eqS := sum_congr (s₁:=(Ioc R U).filter (fun p => p.Prime ∧ p.Coprime N)) rfl
    (fun p hp => congrArg (fun z : ℂ => (Real.log p:ℂ)*z) (eqp p (mem_filter.mp hp).2.2))
  rw [← eqS]; exact hh.trans ((mul_le_mul_of_nonneg_left cost cp.le).trans_eq (by ring))

theorem stretched_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (N R U h : ℕ) [NeZero N], Even N → R≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → (N.gcd h:ℝ)≤X^18 → (U:ℝ)≤2*X^1002 → ∀ u : ZMod N, IsUnit u →
    ‖∑ p ∈ (Ioc R U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(u*(p:ZMod N)⁻¹))‖≤C*X^983 := by
  exact lift_prime_frequency 1 18 (by decide)

#print axioms stretched_prime_frequency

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

section
variable (ok : ℕ → Prop) (D H B : ℕ)
variable (prefixBound : ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N], L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    ok N → 2≤X → ((N.gcd h:ℕ):ℝ)≤X^D → (U:ℝ)≤2*X^H → ∀ b : ZMod N, IsUnit b →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹))‖≤C*X^B)
include prefixBound

/-- A sampled energy test in the prime variable, at the original modulus. -/
private lemma tested_prime_frequency_local :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    ok N → 2≤X → ((N.gcd h:ℕ):ℝ)≤X^D → (U:ℝ)≤2*X^H → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s → (U:ℝ)*s≤4 →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^B := by
  obtain ⟨C,cp,base⟩ := prefixBound
  refine ⟨4*C,by positivity,?_⟩
  intro N L U h inst X valid x2 gcd cap b ub g v hv prim support unit s sn us
  let w (n : ℕ) : ℂ := if n.Prime ∧ n.Coprime N then
    (Real.log n:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(n:ZMod N)⁻¹)) else 0
  have xn : 0<X := by linarith
  have pre (j : ℕ) (hj : j≤U) : ‖∑ n ∈ Ioc L j,w n‖≤C*X^B := by
    by_cases lj : L≤j
    · dsimp only [w]; rw [← sum_filter]
      exact base N L j h lj valid x2 gcd ((show (j:ℝ)≤U by exact_mod_cast hj).trans cap) b ub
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
  have cut := partial_sum_test L U f w (C*X^B) pre
  have eqSum : (∑ n ∈ Ioc L U,f n*w n)=∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹))) := by
    rw [sum_filter]; apply sum_congr rfl; intro p _; dsimp only [w,f]; split_ifs <;> simp
  rw [← eqSum]
  exact cut.trans ((mul_le_mul_of_nonneg_right (by change ‖g ((U:ℝ)*s)‖+_≤4; linarith : ‖f U‖+(∑ j ∈ range U,‖f j-f (j+1)‖)≤4)
    (by positivity : 0≤C*X^B)).trans_eq (by ring))


/-- Uniform energy testing at any nonnegative scale. Support truncates the
prime interval before the variation estimate is applied. -/
private lemma tested_from_prefixes :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    ok N → 2≤X → ((N.gcd h:ℕ):ℝ)≤X^D → (U:ℝ)≤2*X^H → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^B := by
  classical
  obtain ⟨C,cp,h⟩ := tested_prime_frequency_local ok D H B prefixBound
  refine ⟨C,cp,?_⟩
  intro N L U i inst X valid x2 gi uX b ub g v hv prim zero unit s sn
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
    rw [eq]; exact h N L V i valid x2 gi ((show (V:ℝ)≤U by exact_mod_cast y).trans uX) b ub g v hv prim zero unit s sn (by linarith)
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,norm_zero]; exact mul_nonneg cp.le (pow_nonneg (by linarith) _)

end

/-- Energy testing at the original conductor and prime cutoffs. -/
theorem critical_tested_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → ((N.gcd h:ℕ):ℝ)≤X^80 → (U:ℝ)≤2*X^1001 → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^982 := by
  obtain ⟨C,cp,short⟩ := critical_prime_frequency
  have pre := tested_from_prefixes (fun _ => True) 80 1001 982
    ⟨C,cp,fun N L U h inst lu _ => short N L U h lu⟩
  obtain ⟨C',cp',result⟩ := pre
  exact ⟨C',cp',fun N L U h inst => result N L U h trivial⟩

#print axioms critical_tested_prime_frequency

/-- The lifted even-modulus estimate with the original energy test at every scale. -/
theorem stretched_tested_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    Even N → 2≤X → ((N.gcd h:ℕ):ℝ)≤X^18 → (U:ℝ)≤2*X^1002 → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^983 := by
  obtain ⟨C,cp,long⟩ := stretched_prime_frequency
  exact tested_from_prefixes Even 18 1002 983 ⟨C,cp,fun N L U h inst lu even => long N L U h even lu⟩

#print axioms stretched_tested_prime_frequency

/-- A larger dyadic lift trades four more powers of X in the frequency gcd
for four powers of X in the prime endpoint. -/
theorem wide_tested_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    Even N → 2≤X → ((N.gcd h:ℕ):ℝ)≤X^14 → (U:ℝ)≤2*X^1006 → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^987 := by
  obtain ⟨C,cp,long⟩ := lift_prime_frequency 5 14 (by decide)
  exact tested_from_prefixes Even 14 1006 987 ⟨C,cp,fun N L U h inst lu even => long N L U h even lu⟩

#print axioms wide_tested_prime_frequency

private lemma direct_tested_frequency (u e : ℕ)
    (base : ∃ C : ℝ, 0<C ∧ ∀ (N q L U : ℕ) [NeZero q], 0<N → q∣N → L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → (U:ℝ)≤2*X^u → ∀ a : ZMod q, IsUnit a →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹)‖ ≤ C*X^e) :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → ((N.gcd h:ℕ):ℝ)≤X^80 → (U:ℝ)≤2*X^u → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^e := by
  obtain ⟨C,cp,short⟩ := reduced_prime_frequency u e base
  have pre := tested_from_prefixes (fun _ => True) 80 u e
    ⟨C,cp,fun N L U h inst lu _ => short N L U h lu⟩
  obtain ⟨C',cp',result⟩ := pre
  exact ⟨C',cp',fun N L U h inst => result N L U h trivial⟩

/-- Energy testing on the longer interval without lifting the modulus. -/
theorem extended_tested_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → ((N.gcd h:ℕ):ℝ)≤X^80 → (U:ℝ)≤2*X^1064 → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^995 :=
  direct_tested_frequency 1064 995 long_prime_inverse

#print axioms extended_tested_prime_frequency

/-- Energy testing on the longer interval without lifting the modulus. -/
theorem inner_tested_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → ((N.gcd h:ℕ):ℝ)≤X^80 → (U:ℝ)≤2*X^1002 → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^957 :=
  direct_tested_frequency 1002 957 inner_prime_inverse

#print axioms inner_tested_prime_frequency

/-- Energy testing on the longer interval without lifting the modulus. -/
theorem middle_tested_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (N L U h : ℕ) [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → ((N.gcd h:ℕ):ℝ)≤X^80 → (U:ℝ)≤2*X^1046 → ∀ b : ZMod N, IsUnit b →
    ∀ (g v : ℝ → ℂ), MemLp v 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,v x) →
    (∀ x, 2≤x → g x=0) → (∫ x, ‖v x‖^2)≤1 → ∀ s : ℝ, 0≤s →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      g (p*s)*((Real.log p:ℂ)*ZMod.stdAddChar ((h:ZMod N)*(b*(p:ZMod N)⁻¹)))‖≤C*X^983 :=
  direct_tested_frequency 1046 983 middle_prime_inverse

#print axioms middle_tested_prime_frequency

end HypothesisS
