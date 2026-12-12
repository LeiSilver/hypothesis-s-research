module
public import InverseBox

/-! Dyadic summation and Vaughan weights in a sharp interval of products. -/

public section
open Finset Complex
namespace HypothesisS
variable {q : ℕ} [NeZero q]

-- Ordered dyadic blocks, before the number of blocks and coefficient sizes
-- are absorbed. The product cutoff is imposed at its actual integer endpoints.
private lemma clipped_product_block (a : ZMod q) (A B : Finset ℕ) (α β : ℕ → ℂ)
    (L U : ℕ) (lu : L≤U) (cap : ∀ x ∈ A, x<q) (pos : ∀ y ∈ B,0<y) :
    let lo (y : ℕ) := min q (L/y+1)
    let hi (y : ℕ) := min q (U/y+1)
    (∀ y,lo y≤hi y ∧ hi y≤q) ∧
    (∑ y ∈ B,β y*∑ x ∈ A, if L<x*y ∧ x*y≤U then α x*
      ZMod.stdAddChar ((x:ZMod q)⁻¹*(a*(y:ZMod q)⁻¹)) else 0) =
      clippedReciprocalBox a A B α β lo hi := by
  intro lo hi
  constructor
  · intro y; exact ⟨min_le_min_left _ (Nat.succ_le_succ (Nat.div_le_div_right lu)),min_le_left _ _⟩
  · unfold clippedReciprocalBox
    apply sum_congr rfl; intro y hy; congr 1
    apply sum_congr rfl; intro x hx
    have eq : (L<x*y ∧ x*y≤U) ↔ (lo y≤x ∧ x<hi y) := by
      dsimp only [lo,hi]; have cx := cap x hx; have py := pos y hy
      have ub := Nat.le_div_iff_mul_le (x:=x) (y:=U) py
      have lb := Nat.le_div_iff_mul_le (x:=x) (y:=L) py
      omega
    simp only [eq]

private lemma split_pairs (A B : Finset ℕ) (F : ℕ × ℕ → ℂ) (U : ℕ)
    (cut : ∀ p ∈ A ×ˢ B, U<p.1*p.2 → F p=0) (apos : ∀ x ∈ A,0<x) (bpos : ∀ y ∈ B,0<y) :
    let cells := range (Nat.log 2 U+1) ×ˢ range (Nat.log 2 U+1)
    let eligible := (A ×ˢ B).filter (fun p => p.1*p.2≤U)
    (∑ p ∈ A ×ˢ B,F p) = ∑ t ∈ cells,∑ p ∈ eligible.filter
      (fun p => (Nat.log 2 p.1,Nat.log 2 p.2)=t),F p := by
  intro cells eligible
  have filter : (∑ p ∈ A ×ˢ B,F p)=∑ p ∈ eligible,F p := by
    symm; apply sum_subset (filter_subset _ _)
    intro p hp hn; apply cut p hp
    exact lt_of_not_ge (fun he => hn (mem_filter.mpr ⟨hp,he⟩))
  rw [filter]; symm; apply sum_fiberwise_of_maps_to
  intro p hp; obtain ⟨ab,le⟩ := mem_filter.mp hp; obtain ⟨hx,hy⟩ := mem_product.mp ab
  have xc := (Nat.le_mul_of_pos_right p.1 (bpos _ hy)).trans le
  have yc := (Nat.le_mul_of_pos_left p.2 (apos _ hx)).trans le
  change (Nat.log 2 p.1,Nat.log 2 p.2)∈range (Nat.log 2 U+1) ×ˢ range (Nat.log 2 U+1)
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) xc)),
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) yc))⟩

private noncomputable def productBlock (a : ZMod q) (A B : Finset ℕ) (α β : ℕ → ℂ) (L U : ℕ) :=
  ∑ y ∈ B, β y*∑ x ∈ A, if L<x*y ∧ x*y≤U then
    α x*ZMod.stdAddChar ((x:ZMod q)⁻¹*(a*(y:ZMod q)⁻¹)) else 0

private lemma swap_block (a : ZMod q) (A B : Finset ℕ) (α β : ℕ → ℂ) (L U : ℕ) :
    productBlock a A B α β L U=productBlock a B A β α L U := by
  unfold productBlock; simp only [mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  rw [Nat.mul_comm y x]; split_ifs
  · rw [show (x:ZMod q)⁻¹*(a*(y:ZMod q)⁻¹)=(y:ZMod q)⁻¹*(a*(x:ZMod q)⁻¹) by ring]; ring
  · simp

private lemma dyadic_raw (cfg : InverseScale) (X : ℝ) (q : ℕ) [NeZero q] (x2 : 2≤X)
    (L U : ℕ) (lu : L≤U) (uX : (U:ℝ)≤2*X^cfg.u) (a : ZMod q) (A B : Finset ℕ)
    (α β : ℕ → ℂ) (ha : ∀ x ∈ A, X^cfg.m≤x ∧ x<q ∧ x.Coprime q ∧ ‖α x‖≤1)
    (hb : ∀ x ∈ B, X^cfg.m≤x ∧ x<q ∧ x.Coprime q ∧ ‖β x‖≤1)
    (C : ℝ) (cp : 0<C) (box : ∀ M V, X^cfg.m≤(M:ℕ) → M≤(V:ℕ) → (M:ℝ)*V≤4*X^cfg.u →
      ∀ (A B : Finset ℕ) (α β : ℕ → ℂ) (lo hi : ℕ → ℕ),
      (∀ x ∈ A, 0<x ∧ x≤M ∧ x<q ∧ x.Coprime q ∧ ‖α x‖≤1) →
      (∀ y ∈ B, 0<y ∧ y≤V ∧ y<q ∧ y.Coprime q ∧ ‖β y‖≤1) →
      (∀ y ∈ B, lo y≤hi y ∧ hi y≤q) →
      ‖clippedReciprocalBox a A B α β lo hi‖≤C) :
    ‖productBlock a A B α β L U‖≤((Nat.log 2 U+1:ℕ):ℝ)^2*C := by
  classical
  have xp : 0<X := by linarith
  have pos {n : ℕ} (le : X^cfg.m≤n) : 0<n := by exact_mod_cast (lt_of_lt_of_le (pow_pos xp _) le)
  let f (p : ℕ × ℕ) := if L<p.1*p.2 ∧ p.1*p.2≤U then
    β p.2*(α p.1*ZMod.stdAddChar ((p.1:ZMod q)⁻¹*(a*(p.2:ZMod q)⁻¹))) else 0
  let cells := range (Nat.log 2 U+1) ×ˢ range (Nat.log 2 U+1)
  let eligible := (A ×ˢ B).filter (fun p => p.1*p.2≤U)
  let cell (t : ℕ × ℕ) := eligible.filter (fun p => (Nat.log 2 p.1,Nat.log 2 p.2)=t)
  have discard (p : ℕ × ℕ) (_ : p∈A ×ˢ B) (gt : U<p.1*p.2) : f p=0 := by simp [f,gt.not_ge]
  have blocks := split_pairs A B f U discard (fun x h => pos (ha x h).1) (fun x h => pos (hb x h).1)
  have initial : productBlock a A B α β L U=∑ p ∈ A ×ˢ B,f p := by
    dsimp only [productBlock]; rw [sum_product,sum_comm]; apply sum_congr rfl
    intro y _; rw [mul_sum]; apply sum_congr rfl; intro x _; dsimp only [f]; split_ifs <;> simp
  have one (t : ℕ × ℕ) : ‖∑ p ∈ cell t,f p‖≤C := by
    by_cases non : (cell t).Nonempty
    · -- With x in [H,2H), every eligible y is at most U/H.
      obtain ⟨p,hp⟩ := non
      obtain ⟨he,idx⟩ := mem_filter.mp hp
      obtain ⟨ab,le⟩ := mem_filter.mp he
      obtain ⟨hx,hy⟩ := mem_product.mp ab
      obtain rfl := idx.symm
      let M := 2^(Nat.log 2 p.1+1)
      let H := 2^(Nat.log 2 p.1)
      let V := U/H
      have hpH : 0<H := by dsimp [H]; positivity
      let S := A.filter (fun x => Nat.log 2 x=Nat.log 2 p.1)
      let T := B.filter (fun y => Nat.log 2 y=Nat.log 2 p.2 ∧ y≤V)
      have st : cell (Nat.log 2 p.1,Nat.log 2 p.2)=(S ×ˢ T).filter (fun r => r.1*r.2≤U) := by
        ext r; simp only [cell,eligible,S,T,mem_filter,mem_product,Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨xr,yr⟩,cap⟩,ix,iy⟩
          have low : H≤r.1 := by dsimp only [H]; rw [← ix]; exact Nat.pow_log_le_self 2 (pos (ha _ xr).1).ne'
          have ub : r.2≤V := (Nat.le_div_iff_mul_le hpH).mpr ((Nat.mul_le_mul_right r.2 low).trans cap |> fun h => Nat.mul_comm H r.2 ▸ h)
          exact ⟨⟨⟨xr,ix⟩,yr,iy,ub⟩,cap⟩
        · tauto
      have ct : (∑ r ∈ cell (Nat.log 2 p.1,Nat.log 2 p.2),f r)=productBlock a S T α β L U := by
        rw [st]; unfold productBlock
        rw [sum_subset (filter_subset _ _) (by
          intro r hr hne; apply discard r; exact mem_product.mpr
            ⟨(mem_filter.mp (mem_product.mp hr).1).1,(mem_filter.mp (mem_product.mp hr).2).1⟩
          exact lt_of_not_ge (fun he => hne (mem_filter.mpr ⟨hr,he⟩)))]
        rw [sum_product,sum_comm]; apply sum_congr rfl; intro y _; rw [mul_sum]
        apply sum_congr rfl; intro x _; dsimp only [f]; split_ifs <;> simp
      rw [ct]
      have side (P : Finset ℕ) (γ : ℕ → ℂ) (n : ℕ)
          (hP : ∀ x ∈ P, X^cfg.m≤x ∧ x<q ∧ x.Coprime q ∧ ‖γ x‖≤1) :
          ∀ x ∈ P.filter (fun x => Nat.log 2 x=Nat.log 2 n),
          0<x ∧ x≤2^(Nat.log 2 n+1) ∧ x<q ∧ x.Coprime q ∧ ‖γ x‖≤1 := by
        intro x h; obtain ⟨hm,ix⟩ := mem_filter.mp h; obtain ⟨xm,xq,c,w⟩ := hP _ hm
        exact ⟨pos xm,ix ▸ (Nat.lt_pow_succ_log_self (by decide : 1<2) x).le,xq,c,w⟩
      have sa := side A α p.1 ha
      have sb (y : ℕ) (hy : y∈T) : 0<y ∧ y≤V ∧ y<q ∧ y.Coprime q ∧ ‖β y‖≤1 := by
        obtain ⟨yb,_,yv⟩ := mem_filter.mp hy
        exact ⟨pos (hb _ yb).1,yv,(hb _ yb).2⟩
      have m1 : X^cfg.m≤(M:ℝ) := (ha _ hx).1.trans (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) p.1).le)
      have yV : p.2≤V := (Nat.le_div_iff_mul_le hpH).mpr (calc
        p.2*H = H*p.2 := Nat.mul_comm _ _
        _ ≤ p.1*p.2 := Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (pos (ha _ hx).1).ne')
        _ ≤ U := le)
      have v1 : X^cfg.m≤(V:ℝ) := (hb _ hy).1.trans (by exact_mod_cast yV)
      have rawcap : M*V≤2*U := calc
        M*V = 2*((U/H)*H) := by dsimp [M,V,H]; rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self U H)
      have prod : (M:ℝ)*V≤4*X^cfg.u := by
        have h : (M:ℝ)*V≤2*U := by exact_mod_cast rawcap
        linarith
      rcases le_total M V with ord|ord
      · obtain ⟨bounds,eq⟩ := clipped_product_block a S T α β L U lu (fun x h => (sa x h).2.2.1) (fun x h => (sb x h).1)
        change ‖productBlock a S T α β L U‖≤C
        unfold productBlock; rw [eq]; exact box M V m1 ord prod S T α β _ _ sa sb (fun y _ => bounds y)
      · rw [swap_block]; obtain ⟨bounds,eq⟩ := clipped_product_block a T S β α L U lu (fun x h => (sb x h).2.2.1) (fun x h => (sa x h).1)
        unfold productBlock; rw [eq]; exact box V M v1 ord ((mul_comm (V:ℝ) (M:ℝ)).le.trans prod) T S β α _ _ sb sa (fun y _ => bounds y)
    · rw [not_nonempty_iff_eq_empty.mp non,sum_empty,norm_zero]; exact cp.le
  rw [initial,blocks]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun t (_ : t∈cells) => one t)).trans_eq
    (by simp [cells,sq,mul_assoc]))

private lemma count_log_cells (X : ℝ) (U : ℕ) (x2 : 2≤X) (uX : (U:ℝ)≤2*X^1026) :
    ((Nat.log 2 U+1:ℕ):ℝ)≤2055*X := by
  by_cases zero : U=0
  · subst U; norm_num; linarith
  have xp : 0<X := by linarith
  have ul : (2:ℝ)^(Nat.log 2 U)≤X^1027 :=
    (show (2:ℝ)^(Nat.log 2 U)≤U by exact_mod_cast Nat.pow_log_le_self 2 zero).trans (uX.trans (by rw [show X^1027=X*X^1026 by ring]; exact mul_le_mul_of_nonneg_right x2 (pow_nonneg (by linarith : 0≤X) 1026)))
  have logb := Real.log_le_log (by positivity) ul
  rw [Real.log_pow,Real.log_pow] at logb
  have lb : (1:ℝ)/2≤Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢; linarith
  have h := mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 U))
  push_cast; push_cast at logb
  linarith only [h,logb,Real.log_le_sub_one_of_pos xp,x2]

/-- Sum over an entire interval of products, with arbitrary bounded coefficients. -/
theorem scaled_product_boxes_dyadic (cfg : InverseScale) :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (q : ℕ) [NeZero q], 2≤X → X^920≤q → (q:ℝ)≤X^1000 →
    ∀ (L U : ℕ), L≤U → (U:ℝ)≤2*X^cfg.u → ∀ (a : ZMod q), IsUnit a →
    ∀ (A B : Finset ℕ) (α β : ℕ → ℂ),
    (∀ x ∈ A, X^cfg.m≤x ∧ x<q ∧ x.Coprime q ∧ ‖α x‖≤1) →
    (∀ y ∈ B, X^cfg.m≤y ∧ y<q ∧ y.Coprime q ∧ ‖β y‖≤1) →
    ‖∑ y ∈ B,β y*∑ x ∈ A, if L<x*y ∧ x*y≤U then
      α x*ZMod.stdAddChar ((x:ZMod q)⁻¹*(a*(y:ZMod q)⁻¹)) else 0‖ ≤ C*X^(cfg.e+3) := by
  obtain ⟨C,cp,boxes⟩ := scaled_clipped_reciprocal_box cfg
  refine ⟨2055^2*(1003*C),by positivity,?_⟩
  intro X q inst x2 qlo qhi L U lu uX a ua A B α β ha hb
  have xp : 0<X := by linarith
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have lg0 := Real.log_nonneg (show (1:ℝ)≤q by exact_mod_cast qp)
  have lq : 3+Real.log q≤1003*X := by
    have h := Real.log_le_log (show (0:ℝ)<q by exact_mod_cast qp) qhi
    rw [Real.log_pow] at h; push_cast at h
    linarith only [h,Real.log_le_sub_one_of_pos xp,x2]
  have K : 0<C*(3+Real.log q)*X^cfg.e := by positivity
  have h := dyadic_raw cfg X q x2 L U lu uX a A B α β ha hb _ K
    (fun M V xm mv bound => boxes X q M V x2 qlo qhi xm mv bound a ua)
  have b := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (count_log_cells X U x2 (uX.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1≤X) cfg.height) (by norm_num)))) 2)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lq cp.le) (pow_nonneg xp.le cfg.e)) K.le (by positivity)
  exact h.trans (b.trans_eq (by ring))

#print axioms scaled_product_boxes_dyadic

theorem critical_product_boxes_dyadic :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (q : ℕ) [NeZero q], 2≤X → X^920≤q → (q:ℝ)≤X^1000 →
    ∀ (L U : ℕ), L≤U → (U:ℝ)≤2*X^1001 → ∀ (a : ZMod q), IsUnit a →
    ∀ (A B : Finset ℕ) (α β : ℕ → ℂ),
    (∀ x ∈ A, X^99≤x ∧ x<q ∧ x.Coprime q ∧ ‖α x‖≤1) →
    (∀ y ∈ B, X^99≤y ∧ y<q ∧ y.Coprime q ∧ ‖β y‖≤1) →
    ‖∑ y ∈ B,β y*∑ x ∈ A, if L<x*y ∧ x*y≤U then
      α x*ZMod.stdAddChar ((x:ZMod q)⁻¹*(a*(y:ZMod q)⁻¹)) else 0‖ ≤ C*X^980 :=
  scaled_product_boxes_dyadic criticalScale

#print axioms critical_product_boxes_dyadic

theorem critical_product_boxes :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (q : ℕ) [NeZero q], 2≤X → X^920≤q → (q:ℝ)≤X^1000 →
    ∀ (L U : ℕ), L≤U → (U:ℝ)≤X^1001 → ∀ (a : ZMod q), IsUnit a →
    ∀ (A B : Finset ℕ) (α β : ℕ → ℂ),
    (∀ x ∈ A, X^99≤x ∧ x<q ∧ x.Coprime q ∧ ‖α x‖≤1) →
    (∀ y ∈ B, X^99≤y ∧ y<q ∧ y.Coprime q ∧ ‖β y‖≤1) →
    ‖∑ y ∈ B,β y*∑ x ∈ A, if L<x*y ∧ x*y≤U then
      α x*ZMod.stdAddChar ((x:ZMod q)⁻¹*(a*(y:ZMod q)⁻¹)) else 0‖ ≤ C*X^980 := by
  obtain ⟨C,cp,h⟩ := critical_product_boxes_dyadic
  refine ⟨C,cp,?_⟩
  intro X q inst x qlo qhi L U lu uX
  exact h X q x qlo qhi L U lu (uX.trans (by linarith [pow_nonneg (by linarith : 0≤X) 1001]))

#print axioms critical_product_boxes

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private noncomputable def longMu (T x : ℕ) : ℝ :=
  ∑ d ∈ x.divisors.filter (fun d => T<d), (μ d:ℝ)

private lemma weight_scales (X : ℝ) (q : ℕ) (e : ℕ) (hh : ∀ n, 0<n → n.divisors.card^1000≤e*n)
    (x2 : 2≤X) (qX : (q:ℝ)≤X^1000) (T n : ℕ) (np : 0<n) (nq : n<q) :
    |longMu T n|≤((e:ℝ)+1)*X ∧ |vonMangoldt n|≤1000*X := by
  have xp : 0<X := by linarith
  have cb : (n:ℝ)≤X^1000 := (show (n:ℝ)≤q by exact_mod_cast nq.le).trans qX
  have env : (n.divisors.card:ℝ)≤((e:ℝ)+1)*X := by
    apply le_of_pow_le_pow_left₀ (n:=1000) (by decide) (by positivity)
    rw [mul_pow]
    have ek : (e:ℝ)≤((e:ℝ)+1)^1000 := by
      have k : 1≤(e:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) e]
      exact (show (e:ℝ)≤e+1 by linarith).trans (le_self_pow₀ k (by decide))
    exact (show (n.divisors.card:ℝ)^1000≤(e:ℝ)*n by exact_mod_cast hh n np).trans
      (mul_le_mul ek cb (Nat.cast_nonneg _) (by positivity))
  constructor
  · calc
      _ ≤ ∑ _d ∈ n.divisors.filter (fun d => T<d),(1:ℝ) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => by exact_mod_cast abs_moebius_le_one (n:=d))
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact (show _≤(n.divisors.card:ℝ) by exact_mod_cast card_filter_le _ _).trans env
  · rw [abs_of_nonneg vonMangoldt_nonneg]
    refine vonMangoldt_le_log.trans ?_
    have h := Real.log_le_log (by exact_mod_cast np) cb
    rw [Real.log_pow] at h; push_cast at h; linarith [Real.log_le_sub_one_of_pos xp]

private lemma product_scale (a : ZMod q) (A B : Finset ℕ) (α β : ℕ → ℂ) (L U : ℕ)
    (c d : ℝ) (cp : 0<c) (dp : 0<d) :
    productBlock a A B α β L U=(c:ℂ)*d*productBlock a A B (fun n => α n/c) (fun n => β n/d) L U := by
  unfold productBlock; simp only [mul_sum]; apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _
  split_ifs <;> field_simp [show (c:ℂ)≠0 by exact_mod_cast cp.ne',show (d:ℂ)≠0 by exact_mod_cast dp.ne']; ring

private lemma weighted_blocks (cfg : InverseScale) :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (q : ℕ) [NeZero q], 2≤X → X^920≤q → (q:ℝ)≤X^1000 →
    ∀ (L U T : ℕ), L≤U → (U:ℝ)≤2*X^cfg.u → ∀ (a : ZMod q), IsUnit a →
    ∀ (A B : Finset ℕ), (∀ x ∈ A, X^cfg.m≤x ∧ x<q ∧ x.Coprime q) →
    (∀ y ∈ B, X^cfg.m≤y ∧ y<q ∧ y.Coprime q) →
    ‖productBlock a A B (fun n => (longMu T n:ℂ)) (fun n => (vonMangoldt n:ℂ)) L U‖≤C*X^(cfg.e+5) := by
  obtain ⟨C,cp,box⟩ := scaled_product_boxes_dyadic cfg
  obtain ⟨e,div⟩ := divisor_power_envelope 1000
  refine ⟨((e:ℝ)+1)*1000*C,by positivity,?_⟩
  intro X q inst x2 qlo qhi L U T lu uX a ua A B ha hb
  let c := ((e:ℝ)+1)*X
  let d := 1000*X
  have xp : 0<X := by linarith
  have c0 : 0<c := by dsimp [c]; positivity
  have d0 : 0<d := by dsimp [d]; positivity
  have wt (x : ℕ) (xx : X^cfg.m≤x) (xq : x<q) := weight_scales X q e div x2 qhi T x
    (by exact_mod_cast ((pow_pos xp cfg.m).trans_le xx)) xq
  rw [product_scale _ _ _ _ _ _ _ c d c0 d0,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos c0,abs_of_pos d0]
  have h := box X q x2 qlo qhi L U lu uX a ua A B (fun n => (longMu T n:ℂ)/c) (fun n => (vonMangoldt n:ℂ)/d)
    (fun x hx => by
      obtain ⟨b,r,co⟩ := ha x hx; refine ⟨b,r,co,?_⟩
      rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos c0,div_le_one c0]
      exact (wt x b r).1)
    (fun x hx => by
      obtain ⟨b,r,co⟩ := hb x hx; refine ⟨b,r,co,?_⟩
      rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos d0,div_le_one d0]
      exact (wt x b r).2)
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg c0.le d0.le)).trans_eq (by dsimp [c,d]; ring)

/-- The whole Type II part of the inverse sum, with both Vaughan factors and
the original coprimality screen. The same constant works for every interval. -/
theorem scaled_vaughan_inverse_tail_dyadic (cfg : InverseScale) :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (F q : ℕ) [NeZero q], 2≤X → q∣F →
    X^920≤q → (q:ℝ)≤X^1000 → ∀ L U T : ℕ, L≤U → (U:ℝ)≤2*X^cfg.u →
    X^cfg.m≤((T+1:ℕ):ℝ) → ∀ a : ZMod q, IsUnit a →
    ‖∑ n ∈ (Ioc L U).filter (fun n => n.Coprime F), (bilinearMark T n:ℂ)*inverseSample a n‖≤C*X^(cfg.e+5) := by
  obtain ⟨C,cp,bound⟩ := weighted_blocks cfg
  refine ⟨C,cp,?_⟩
  intro X F q inst x2 qF qlo qhi L U T lu uX tX a ua
  classical
  let S := (Ico (T+1) q).filter (fun x => x.Coprime F)
  let P := (S ×ˢ S).filter (fun p => L<p.1*p.2 ∧ p.1*p.2≤U)
  let I := (Ioc L U).filter (fun n => n.Coprime F)
  let weight (p : ℕ × ℕ) := (longMu T p.1:ℂ)*vonMangoldt p.2*inverseSample a (p.1*p.2)
  have memS {x : ℕ} : x ∈ S ↔ T<x ∧ x<q ∧ x.Coprime F := by simp [S,and_assoc]
  have prop (x : ℕ) (hx : x∈S) : X^cfg.m≤x ∧ x<q ∧ x.Coprime q := by
    obtain ⟨tx,xq,co⟩ := memS.mp hx
    exact ⟨tX.trans (by exact_mod_cast tx),xq,co.coprime_dvd_right qF⟩
  have factors {x y : ℕ} (tx : T<x) (ty : T<y) (h : x*y≤U) : x<q := by
    by_contra! le
    have h1 : X^920≤x := qlo.trans (by exact_mod_cast le)
    have h2 : X^cfg.m≤y := tX.trans (by exact_mod_cast ty)
    have xp : 1<X := by linarith
    have prod := mul_le_mul h1 h2 (pow_nonneg (by linarith : 0≤X) _) (Nat.cast_nonneg _)
    have cap := prod.trans ((show (x:ℝ)*y≤U by exact_mod_cast h).trans uX)
    rw [← pow_add] at cap
    have b : 2*X^cfg.u≤X^(cfg.u+1) := by rw [show X^(cfg.u+1)=X*X^cfg.u by ring]; exact mul_le_mul_of_nonneg_right x2 (pow_nonneg (by linarith : 0≤X) cfg.u)
    exact (pow_lt_pow_right₀ xp cfg.factors).not_ge (cap.trans b)
  have maps (p : ℕ × ℕ) (hp : p∈P) : p.1*p.2∈I := by
    obtain ⟨ab,intv⟩ := mem_filter.mp hp; obtain ⟨x,y⟩ := mem_product.mp ab
    exact mem_filter.mpr ⟨mem_Ioc.mpr intv,(memS.mp x).2.2.mul_left (memS.mp y).2.2⟩
  -- On a fixed product the first coordinate runs over exactly the divisors in bilinearMark.
  have fiber (n : ℕ) (hn : n∈I) :
      ∑ p ∈ P.filter (fun p => p.1*p.2=n), weight p=(bilinearMark T n:ℂ)*inverseSample a n := by
    obtain ⟨wi,co⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp wi
    have np : 0<n := by omega
    simp only [bilinearMark,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
    apply sum_bij' (fun p _ => p.1) (fun d _ => (d,n/d))
    · intro p hp
      obtain ⟨hp,eq⟩ := mem_filter.mp hp; obtain ⟨ab,_⟩ := mem_filter.mp hp
      obtain ⟨x,y⟩ := mem_product.mp ab; obtain ⟨tx,_,_⟩ := memS.mp x; obtain ⟨ty,_,_⟩ := memS.mp y
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.2,eq.symm⟩,np.ne'⟩,tx,by rw [← eq,Nat.mul_div_cancel_left _ (by omega : 0<p.1)]; exact ty⟩
    · intro d hd
      obtain ⟨dv,td,te⟩ := mem_filter.mp hd
      have ds := Nat.dvd_of_mem_divisors dv
      have eq := Nat.mul_div_cancel' ds
      have hcop : (d*(n/d)).Coprime F := by rwa [eq]
      have cop := Nat.coprime_mul_iff_left.mp hcop
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨memS.mpr ⟨td,factors td te (eq.symm ▸ hi),cop.1⟩,
        memS.mpr ⟨te,factors te td (by rw [Nat.mul_comm,eq]; exact hi),cop.2⟩⟩,?_⟩,eq⟩
      change L<d*(n/d) ∧ d*(n/d)≤U; rw [eq]; exact ⟨lo,hi⟩
    · intro p hp
      obtain ⟨hp,eq⟩ := mem_filter.mp hp
      have tx := (memS.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      exact Prod.ext rfl (by change n/p.1=p.2; rw [← eq,Nat.mul_div_cancel_left _ (by omega : 0<p.1)])
    · intro d _; rfl
    · intro p hp; obtain ⟨hp,eq⟩ := mem_filter.mp hp
      have tx := (memS.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      have ey : n/p.1=p.2 := by rw [← eq,Nat.mul_div_cancel_left _ (by omega : 0<p.1)]
      dsimp only [weight,longMu]; rw [eq,ey]; push_cast; simp only [sum_mul]
  have conv : (∑ p ∈ P,weight p)=∑ n ∈ I,(bilinearMark T n:ℂ)*inverseSample a n := by
    rw [← sum_fiberwise_of_maps_to maps]; exact sum_congr rfl fiber
  have split : productBlock a S S (fun x => (longMu T x:ℂ)) (fun y => (vonMangoldt y:ℂ)) L U =
      ∑ p ∈ P,weight p := by
    dsimp only [P,productBlock]; conv_rhs => rw [sum_filter,sum_product,sum_comm]
    apply sum_congr rfl; intro y hy; rw [mul_sum]; apply sum_congr rfl; intro x hx
    dsimp only [weight]; split_ifs
    · obtain ⟨r,rx⟩ := (ZMod.isUnit_iff_coprime _ _).mpr (prop x hx).2.2
      obtain ⟨s,sy⟩ := (ZMod.isUnit_iff_coprime _ _).mpr (prop y hy).2.2
      have invprod : ((r:ZMod q)*(s:ZMod q))⁻¹=(↑(s⁻¹):ZMod q)*↑(r⁻¹) := calc
        _ = ((↑(r*s):ZMod q))⁻¹ := rfl
        _ = ↑((r*s)⁻¹) := ZMod.inv_coe_unit _
        _ = _ := by rw [mul_inv_rev,Units.val_mul]
      rw [inverseSample,Nat.cast_mul,← rx,← sy,ite_eq_left (r.isUnit.mul s.isUnit),invprod,
        ZMod.inv_coe_unit,ZMod.inv_coe_unit]
      rw [show (↑(r⁻¹):ZMod q)*(a*↑(s⁻¹))=a*(↑(s⁻¹)*↑(r⁻¹)) by ring]; ring
    · simp
  rw [show (∑ n ∈ (Ioc L U).filter (fun n => n.Coprime F), (bilinearMark T n:ℂ)*inverseSample a n)=
      productBlock a S S (fun x => (longMu T x:ℂ)) (fun y => (vonMangoldt y:ℂ)) L U from (split.trans conv).symm]
  exact bound X q x2 qlo qhi L U T lu uX a ua S S prop prop

#print axioms scaled_vaughan_inverse_tail_dyadic

theorem critical_vaughan_inverse_tail_dyadic :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (F q : ℕ) [NeZero q], 2≤X → q∣F →
    X^920≤q → (q:ℝ)≤X^1000 → ∀ L U T : ℕ, L≤U → (U:ℝ)≤2*X^1001 →
    X^99≤((T+1:ℕ):ℝ) → ∀ a : ZMod q, IsUnit a →
    ‖∑ n ∈ (Ioc L U).filter (fun n => n.Coprime F), (bilinearMark T n:ℂ)*inverseSample a n‖≤C*X^982 :=
  scaled_vaughan_inverse_tail_dyadic criticalScale

#print axioms critical_vaughan_inverse_tail_dyadic

theorem critical_vaughan_inverse_tail :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (F q : ℕ) [NeZero q], 2≤X → q∣F →
    X^920≤q → (q:ℝ)≤X^1000 → ∀ L U T : ℕ, L≤U → (U:ℝ)≤X^1001 →
    X^99≤((T+1:ℕ):ℝ) → ∀ a : ZMod q, IsUnit a →
    ‖∑ n ∈ (Ioc L U).filter (fun n => n.Coprime F), (bilinearMark T n:ℂ)*inverseSample a n‖≤C*X^982 := by
  obtain ⟨C,cp,h⟩ := critical_vaughan_inverse_tail_dyadic
  refine ⟨C,cp,?_⟩
  intro X F q inst x qF qlo qhi L U T lu uX
  exact h X F q x qF qlo qhi L U T lu (uX.trans (by linarith [pow_nonneg (by linarith : 0≤X) 1001]))

#print axioms critical_vaughan_inverse_tail
end HypothesisS
