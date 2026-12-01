module

public import VaughanPacket
public import SquarefreePacket
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Proper prime powers in the complementary Vaughan sum at critical height. -/
public section

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace HypothesisS

-- For a fixed exponent k the finitely many primes below 2^k cost a constant.
private lemma exponent_envelope (k : ℕ) : ∃ C : ℕ, 1≤C ∧ ∀ e : ℕ, (e+1)^k≤C*2^e := by
  have van := tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ)<2 by norm_num)
  have ev := van.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨M,hM⟩ := eventually_atTop.1 ev
  refine ⟨(M+1)^k+2,by omega,?_⟩
  intro e
  by_cases h : M≤e+1
  · have v : ((e+1:ℕ):ℝ)^k/(2:ℝ)^(e+1)<1 := hM (e+1) h
    have num := (div_lt_iff₀ (by positivity : (0:ℝ)<2^(e+1))).1 v
    rw [one_mul] at num
    have n : (e+1)^k≤2^(e+1) := by exact_mod_cast num.le
    rw [pow_succ,mul_comm] at n
    exact n.trans (Nat.mul_le_mul_right _ (by omega))
  · exact (Nat.pow_le_pow_left (by omega : e+1≤M+1) k).trans
      ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))

/-- Uniform divisor bound with an integer exponent. -/
theorem divisor_power_envelope (k : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 0<n → n.divisors.card^k≤C*n := by
  obtain ⟨C,hC,localBd⟩ := exponent_envelope k
  refine ⟨C^(2^k),?_⟩
  intro n hn
  let S := n.primeFactors
  let w (p : ℕ) := if p<2^k then C else 1
  have primeBound (p : ℕ) (hp : p∈S) : (n.factorization p+1)^k ≤ w p*p^n.factorization p := by
    let e := n.factorization p
    have p2 := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases small : p<2^k
    · rw [show w p=C by simp [w,small]]
      exact (localBd e).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left p2 e))
    · rw [show w p=1 by simp [w,small],one_mul]
      have ex : e+1≤2^e := Nat.lt_two_pow_self
      exact (Nat.pow_le_pow_left ex k).trans (by
        rw [← pow_mul,Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_not_gt small) e)
  have boundC : (∏ p ∈ S,w p)≤C^(2^k) := by
    dsimp only [w]; rw [← prod_filter,prod_const]
    apply Nat.pow_le_pow_right hC
    rw [← card_range (2^k)]
    apply card_le_card; intro p hp; exact mem_range.mpr (by simpa using (mem_filter.mp hp).2)
  rw [Nat.card_divisors hn.ne',← prod_pow]
  exact (prod_le_prod primeBound).trans (by
    rw [prod_mul_distrib]
    change (∏ p ∈ S,w p) * (∏ p ∈ n.primeFactors,p^n.factorization p) ≤ _
    rw [← Nat.prod_primeFactors_pow_factorization hn.ne']
    exact Nat.mul_le_mul_right n boundC)

#print axioms divisor_power_envelope

/-- A square divisor with root above the given threshold. -/
@[expose] def hasLargeSquare (Y m : ℕ) : Prop := ∃ d, Y<d ∧ d^2∣m

private def productSquareHit (Y Z m : ℕ) : Prop := ∃ d ∈ Ioc Y Z, d^2∣m

private lemma square_hits {N : ℕ} (hn : 0<N) (B Y Z : ℕ) (hy : 0<Y) (u : ZMod N)
    (hu : IsUnit u) (E : Finset ℕ) (samples : ∀ m ∈ E, m≤B ∧ (m:ZMod N)=u)
    (hits : ∀ m ∈ E, productSquareHit Y Z m) :
    (E.card:ℝ)≤(B:ℝ)/(N*Y)+Z := by
  classical
  let R (d : ℕ) := E.filter (fun m => d^2∣m)
  have sub : E⊆(Ioc Y Z).biUnion R := by
    intro m hm; obtain ⟨d,hd,dv⟩ := hits m hm
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hm,dv⟩⟩
  have cnt : (E.card:ℝ)≤∑ d ∈ Ioc Y Z, ((R d).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  have row (d : ℕ) (hd : d∈Ioc Y Z) : ((R d).card:ℝ)≤(B:ℝ)/N*(1/(d:ℝ)^2)+1 := by
    by_cases nz : (R d).Nonempty
    · obtain ⟨m,hm⟩ := nz; obtain ⟨he,dd⟩ := mem_filter.mp hm
      have mc : m.Coprime N := (ZMod.isUnit_iff_coprime _ _).mp ((samples m he).2 ▸ hu)
      have count := divisor_row_card B N (d^2) hn (pow_pos (hy.trans (mem_Ioc.mp hd).1) 2) (mc.of_dvd_left dd) u (R d) (by
        intro k hk; obtain ⟨he,dv⟩ := mem_filter.mp hk; exact ⟨(samples k he).1,(samples k he).2,dv⟩)
      push_cast at count; exact count.trans_eq (by ring)
    · rw [not_nonempty_iff_eq_empty.mp nz]; simp; positivity
  have inv : (∑ d ∈ Ioc Y Z,1/(d:ℝ)^2)≤1/(Y:ℝ) := by
    by_cases yz : Y≤Z
    · simp only [one_div]
      exact (sum_Ioc_inv_sq_le_sub (α:=ℝ) hy.ne' yz).trans (sub_le_self _ (by positivity))
    · rw [Ioc_eq_empty (by omega),sum_empty]; positivity
  refine cnt.trans ((sum_le_sum row).trans ?_)
  rw [sum_add_distrib,← mul_sum]; simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  exact add_le_add ((mul_le_mul_of_nonneg_left inv (by positivity : 0≤(B:ℝ)/N)).trans_eq (by ring))
    (by exact_mod_cast Nat.sub_le Z Y)

-- For b = p^e, e ≥ 2, the square of p^(e/2) divides b and its cube dominates b.
private lemma power_square {b Y : ℕ} (hp : IsPrimePow b) (np : ¬b.Prime) (large : Y^3<b) :
    ∃ d, Y<d ∧ d^2∣b := by
  obtain ⟨p,e,pr,ep,rfl⟩ := (isPrimePow_nat_iff _).mp hp
  have two : 2≤e := by
    by_contra! h; have := show e=1 by omega
    exact np (by simpa [this] using pr)
  refine ⟨p^(e/2),?_,?_⟩
  · have le : p^e≤(p^(e/2))^3 := by rw [← pow_mul]; exact Nat.pow_le_pow_right pr.pos (by omega)
    by_contra! he
    exact large.not_ge (le.trans (Nat.pow_le_pow_left he _))
  · rw [← pow_mul]; exact pow_dvd_pow _ (by omega)

-- Split N between x-a and x+a. One resulting congruence has spacing at least √N.
private lemma roots_cover {N r : ℕ} (hn : 0<N) {u : ZMod N} (hu : IsUnit u) {a x : ℕ} (ax : a≤x)
    (ra : (r:ZMod N)*a^2=u) (rx : (r:ZMod N)*x^2=u) :
    ∃ d ∈ N.divisors, N≤d^2 ∧ ((x:ZMod d)=a ∨ (x:ZMod d)=-(a:ZMod d)) := by
  have ru := isUnit_of_mul_isUnit_left (show IsUnit ((r:ZMod N)*a^2) from ra ▸ hu)
  have sqeq := ru.mul_left_cancel (rx.trans ra.symm)
  have dv : N∣(x-a)*(x+a) := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast [Nat.cast_sub ax]; linear_combination sqeq)
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  rcases le_total f g with small|small
  · refine ⟨g,Nat.mem_divisors.mpr ⟨fg ▸ dvd_mul_left _ _,hn.ne'⟩,fg.trans_le (by
      simpa [sq] using Nat.mul_le_mul_right g small),Or.inr ?_⟩
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr dg
    push_cast at e; exact eq_neg_of_add_eq_zero_left e
  · refine ⟨f,Nat.mem_divisors.mpr ⟨fg ▸ dvd_mul_right _ _,hn.ne'⟩,fg.trans_le (by
      simpa [sq] using Nat.mul_le_mul_left f small),Or.inl ?_⟩
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr df
    rwa [Nat.cast_sub ax,sub_eq_zero] at e

private lemma roots_row (N r : ℕ) (hn : 0<N) (u : ZMod N) (hu : IsUnit u)
    (S : Finset ℕ) (row : ∀ x ∈ S,x≤2*N ∧ (r:ZMod N)*x^2=u) :
    S.card≤2*N.divisors.card*(2*N.sqrt+3) := by
  classical
  by_cases nz : S.Nonempty
  · let a := S.min' nz
    have ha := min'_mem S nz
    let D := N.divisors.filter (fun d => N≤d^2)
    let V (d : ℕ) (z : ZMod d) := S.filter (fun x : ℕ => (x:ZMod d)=z)
    let A (d : ℕ) := V d (a:ZMod d) ∪ V d (-(a:ZMod d))
    have sub : S⊆D.biUnion A := by
      intro x hx; obtain ⟨d,hd,large,e⟩ := roots_cover hn hu (min'_le _ _ hx) (row a ha).2 (row x hx).2
      exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,large⟩,mem_union.mpr
        (e.imp (fun l => mem_filter.mpr ⟨hx,l⟩) (fun l => mem_filter.mpr ⟨hx,l⟩))⟩
    have each (d : ℕ) (hd : d∈D) (z : ZMod d) : (V d z).card≤2*N.sqrt+3 := by
      have dd := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
      have dp := Nat.pos_of_dvd_of_pos dd hn
      let _ : NeZero d := ⟨dp.ne'⟩
      have large := (mem_filter.mp hd).2
      have small : N/d≤N.sqrt := Nat.le_sqrt'.mpr (by
        have q : N/d≤d := by
          apply Nat.le_of_mul_le_mul_right _ dp
          simpa [Nat.div_mul_cancel dd,sq] using large
        exact (show (N/d)^2≤N/d*d by simpa [sq] using Nat.mul_le_mul_left (N/d) q).trans (Nat.div_mul_le_self _ _))
      have card := card_le_card_of_injOn (s:=V d z) (t:=range (2*N.sqrt+3)) (fun x => x/d) (by
        intro x hx; change x/d ∈ range (2*N.sqrt+3); rw [mem_range]
        have xb := (row x (mem_filter.mp hx).1).1
        have rem := Nat.mod_lt N dp
        have id := Nat.mod_add_div N d
        apply (Nat.div_lt_iff_lt_mul dp).mpr
        nlinarith [Nat.mul_le_mul_left d small]) (by
        intro x hx y hy eq
        have same := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        have residues := (ZMod.natCast_eq_natCast_iff' x y d).mp same
        change x/d=y/d at eq
        calc
          x = x%d+d*(x/d) := (Nat.mod_add_div _ _).symm
          _ = y%d+d*(y/d) := by rw [eq,residues]
          _ = y := Nat.mod_add_div _ _)
      simpa using card
    calc
      _ ≤ ∑ d ∈ D,(A d).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _d ∈ D,2*(2*N.sqrt+3) := sum_le_sum (fun d hd =>
        (card_union_le _ _).trans (by linarith only [each d hd a,each d hd (-(a:ZMod d))]))
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have h := card_filter_le N.divisors (fun d => N≤d^2)
        exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)
  · simp [not_nonempty_iff_eq_empty.mp nz]

-- Beyond the direct divisor count, fix the small complement r in m = r*d².
private lemma large_square_products (N T : ℕ) (hn : 0<N) (ht : 0<T) (u : ZMod N) (hu : IsUnit u)
    (E : Finset ℕ) (samples : ∀ m ∈ E, 0<m ∧ m≤4*N^2 ∧ (m:ZMod N)=u)
    (hits : ∀ m ∈ E, ∃ d, (4*N^2/T).sqrt<d ∧ d^2∣m) :
    E.card ≤ T*(2*N.divisors.card*(2*N.sqrt+3)) := by
  classical
  let root (r : ℕ) := (Icc 1 (2*N)).filter (fun x : ℕ => (r:ZMod N)*x^2=u)
  let row (r : ℕ) := (root r).image (fun d => r*d^2)
  have cover : E ⊆ (Icc 1 T).biUnion row := by
    intro m hm; obtain ⟨d,large,dv⟩ := hits m hm
    obtain ⟨mp,mb,eq⟩ := samples m hm
    let r := m/d^2
    have fac : r*d^2=m := Nat.div_mul_cancel dv
    have rp : 0<r := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dv) mp
    have dp : 0<d := (Nat.zero_le _).trans_lt large
    have high : 4*N^2/T<d^2 := lt_of_not_ge (fun h => large.not_ge (Nat.le_sqrt'.mpr h))
    have rt : r≤T := by
      have bd := (Nat.div_lt_iff_lt_mul ht).mp high
      by_contra! bad
      exact bd.not_ge (((show d^2*T≤m by rw [← fac]; simpa [mul_comm] using Nat.mul_le_mul_right (d^2) bad.le).trans mb))
    have lim : d≤2*N := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2≠0)).mp
      (((Nat.le_of_dvd mp dv).trans mb).trans_eq (by ring))
    refine mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨rp,rt⟩,mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨dp,lim⟩,?_⟩,fac⟩⟩
    simpa only [Nat.cast_mul,Nat.cast_pow] using (show ((r*d^2:ℕ):ZMod N)=u by rw [fac,eq])
  calc
    _ ≤ ∑ r ∈ Icc 1 T,(row r).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _r ∈ Icc 1 T,2*N.divisors.card*(2*N.sqrt+3) := by
      apply sum_le_sum; intro r _
      exact card_image_le.trans (roots_row N r hn u hu (root r) (fun _ hx =>
        ⟨(mem_Icc.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩))
    _ = _ := by simp

/-- Absolute weight removed among the factorizations with fixed product and cofactor. -/
@[expose] noncomputable def discardedVaughanRow (T Y m q : ℕ) : ℝ := by
  classical
  exact ∑ b ∈ (m/q).divisors.filter
    (fun b => T<b ∧ T<m/q/b ∧ (¬b.Prime ∨ hasLargeSquare Y m)),
    |∑ d ∈ (m/q/b).divisors.filter (fun d => T<d), (μ d:ℝ)| * vonMangoldt b

/-- Absolute bilinear weight deleted at a single product.  A square hit deletes
the entire sample. At the other samples only nonprime von Mangoldt factors are deleted. -/
@[expose] noncomputable def discardedProductWeight (T Y m : ℕ) : ℝ :=
  ∑ q ∈ m.divisors, discardedVaughanRow T Y m q

private lemma supported_weight (T Y m : ℕ) (yt : Y^3≤T) (miss : ¬hasLargeSquare Y m) :
    discardedProductWeight T Y m=0 := by
  classical
  apply sum_eq_zero; intro q hq
  apply sum_eq_zero; intro b hb
  obtain ⟨bd,bl,_,cond⟩ := mem_filter.mp hb
  have zero : vonMangoldt b=0 := by
    apply vonMangoldt_eq_zero_iff.mpr; intro hp
    obtain ⟨d,dy,db⟩ := power_square hp (cond.resolve_right miss) (yt.trans_lt bl)
    exact miss ⟨d,dy,db.trans ((Nat.dvd_of_mem_divisors bd).trans
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hq)))⟩
  rw [zero,mul_zero]

-- Each of the choices q | m, b | m/q and d | m/q/b costs at most D.
private lemma sample_bound (T Y B m D : ℕ) (mp : 0<m) (mb : m≤B)
    (envelope : ∀ t, 0<t → t≤B → t.divisors.card≤D) :
    discardedProductWeight T Y m≤(D:ℝ)^3*Real.log B := by
  classical
  let F (q : ℕ) := (m/q).divisors.filter
    (fun b => T<b ∧ T<m/q/b ∧ (¬b.Prime ∨ hasLargeSquare Y m))
  have logB : 0≤Real.log B := Real.log_nonneg (by exact_mod_cast mp.trans_le mb)
  calc
    _ ≤ ∑ _q ∈ m.divisors, (D:ℝ)^2*Real.log B := by
      apply sum_le_sum; intro q hq
      have nm := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hq)
      have np := Nat.pos_of_dvd_of_pos nm mp
      have nb := (Nat.le_of_dvd mp nm).trans mb
      calc
        _ ≤ ∑ _b ∈ F q, (D:ℝ)*Real.log B := by
          apply sum_le_sum; intro b hb
          have bd := Nat.dvd_of_mem_divisors (mem_filter.mp hb).1
          have bp := Nat.pos_of_dvd_of_pos bd np
          have an := Nat.div_dvd_of_dvd bd
          have ap := Nat.pos_of_dvd_of_pos an np
          have ab := (Nat.le_of_dvd np an).trans nb
          have coeff : |∑ d ∈ (m/q/b).divisors.filter (fun d => T<d), (μ d:ℝ)|≤D := calc
            _ ≤ ∑ _d ∈ (m/q/b).divisors.filter (fun d => T<d),(1:ℝ) :=
              (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d _ => by exact_mod_cast abs_moebius_le_one (n:=d)))
            _ ≤ _ := by
              simp only [sum_const,nsmul_eq_mul,mul_one]
              exact_mod_cast (card_filter_le _ _).trans (envelope _ ap ab)
          exact mul_le_mul coeff (vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast bp)
            (show (b:ℝ)≤B by exact_mod_cast (Nat.le_of_dvd np bd).trans nb))) vonMangoldt_nonneg (Nat.cast_nonneg _)
        _ ≤ _ := by
          have card : (F q).card≤D := (card_filter_le _ _).trans (envelope _ np nb)
          simp only [sum_const,nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right (show ((F q).card:ℝ)≤D by exact_mod_cast card)
            (mul_nonneg (Nat.cast_nonneg _) logB)).trans_eq (by ring)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (show (m.divisors.card:ℝ)≤D by exact_mod_cast envelope m mp mb)
        (mul_nonneg (sq_nonneg _) logB)).trans_eq (by ring)

private lemma square_hit_total {N : ℕ} (hn : 0<N) (T Y : ℕ) (ht : 0<T) (hy : 0<Y)
    (u : ZMod N) (hu : IsUnit u) (A : Finset ℕ)
    (samples : ∀ m ∈ A,0<m ∧ m≤4*N^2 ∧ (m:ZMod N)=u) (hits : ∀ m ∈ A, hasLargeSquare Y m) :
    let B := 4*N^2
    let Z := (B/T).sqrt
    (A.card:ℝ)≤(B:ℝ)/(N*Y)+Z+T*(2*(N.divisors.card:ℝ)*(2*N.sqrt+3)) := by
  classical
  intro B Z
  let near := A.filter (productSquareHit Y Z)
  let far := A.filter (fun m => ¬productSquareHit Y Z m)
  have nc := square_hits hn B Y Z hy u hu near (by
    intro m hm; have e := (mem_filter.mp hm).1; exact (samples _ e).2)
    (fun _ hm => (mem_filter.mp hm).2)
  have fc := large_square_products N T hn ht u hu far (by
    intro m hm; have e := (mem_filter.mp hm).1; exact samples _ e) (by
    intro m hm; obtain ⟨ha,skip⟩ := mem_filter.mp hm
    obtain ⟨d,dy,dv⟩ := hits m ha
    exact ⟨d,lt_of_not_ge (fun dz => skip ⟨d,mem_Ioc.mpr ⟨dy,dz⟩,dv⟩),dv⟩)
  have ct : near.card+far.card=A.card := card_filter_add_card_filter_not ..
  have count := add_le_add nc (show (far.card:ℝ)≤T*(2*(N.divisors.card:ℝ)*(2*N.sqrt+3)) by exact_mod_cast fc)
  rw [← Nat.cast_add,ct] at count
  exact count

/-- Count samples containing a square divisor above Y² in a fixed unit class. -/
theorem square_hit_density :
    ∃ C : ℕ, 0<C ∧ ∀ N Y : ℕ, 0<N → 0<Y → Y^12≤N → ∀ (u : ZMod N), IsUnit u →
    ∀ E : Finset ℕ, (∀ m ∈ E, 0<m ∧ m≤4*N^2 ∧ (m:ZMod N)=u) →
    (∀ m ∈ E, hasLargeSquare Y m) → (E.card:ℝ)≤C*N/Y := by
  obtain ⟨A,env⟩ := divisor_power_envelope 4
  refine ⟨6+10*(A+1),by omega,?_⟩; intro N Y hn hy yn u hu E samples hits
  let B := 4*N^2
  let Z := (B/Y^2).sqrt
  have raw := square_hit_total hn (Y^2) Y (pow_pos hy _) hy u hu E samples hits
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have yr : 0<(Y:ℝ) := by exact_mod_cast hy
  have zcap : Z*Y≤2*N := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2≠0)).mp (calc
    _ = Z^2*Y^2 := mul_pow _ _ _
    _ ≤ B/Y^2*Y^2 := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
    _ ≤ B := Nat.div_mul_le_self _ _
    _ = _ := by dsimp [B]; ring)
  have root := Nat.sqrt_le' N
  have fourth : (Y^3*N.divisors.card*N.sqrt)^4≤((A+1)*N)^4 := calc
    _ = Y^12*N.divisors.card^4*(N.sqrt^2)^2 := by ring
    _ ≤ N*(A*N)*N^2 := Nat.mul_le_mul (Nat.mul_le_mul yn (env N hn)) (Nat.pow_le_pow_left root _)
    _ = A*N^4 := by ring
    _ ≤ (A+1)^4*N^4 := Nat.mul_le_mul_right _ ((Nat.le_succ A).trans (Nat.le_self_pow (by decide) _))
    _ = _ := (mul_pow _ _ _).symm
  have fc := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4≠0)).mp fourth
  have rp : 0<N.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega : 1^2≤N)
  have tail : Y^2*(2*N.divisors.card*(2*N.sqrt+3))*Y≤10*((A+1)*N) := calc
    _ ≤ Y^2*(2*N.divisors.card*(5*N.sqrt))*Y := by gcongr; omega
    _ = 10*(Y^3*N.divisors.card*N.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ fc
  apply (le_div_iff₀ yr).mpr
  refine (mul_le_mul_of_nonneg_right raw yr.le).trans ?_
  have zr : (Z:ℝ)*Y≤2*N := by exact_mod_cast zcap
  have tr : (Y:ℝ)^2*(2*(N.divisors.card:ℝ)*(2*N.sqrt+3))*Y≤10*((A+1:ℝ)*N) := by exact_mod_cast tail
  change ((B:ℝ)/(N*Y)+Z+((Y^2:ℕ):ℝ)*(2*(N.divisors.card:ℝ)*(2*N.sqrt+3)))*Y≤_
  dsimp only [B]; push_cast
  rw [add_mul,add_mul]
  have id : 4*(N:ℝ)^2/(N*Y)*Y=4*N := by field_simp
  rw [id]; linarith only [zr,tr]

#print axioms square_hit_density

open Classical in
private lemma deleted_mass {N : ℕ} (hn : 0<N) (T Y D : ℕ) (C : ℝ)
    (yt : Y^3≤T) (u : ZMod N) (envelope : ∀ t, 0<t → t≤4*N^2 → t.divisors.card≤D) :
    let B := 4*N^2
    let E := (Icc 1 B).filter (fun m : ℕ => (m:ZMod N)=u)
    ((E.filter (hasLargeSquare Y)).card:ℝ)≤C → (∑ m ∈ E,discardedProductWeight T Y m)≤
      C*((D:ℝ)^3*Real.log B) := by
  classical
  intro B E count
  let A := E.filter (hasLargeSquare Y)
  have hE (m : ℕ) (hm : m∈E) := mem_Icc.mp (mem_filter.mp hm).1
  have eq : (∑ m ∈ E,discardedProductWeight T Y m)=∑ m ∈ A,discardedProductWeight T Y m := by
    symm; apply sum_subset (filter_subset _ _); intro m he ha
    exact supported_weight T Y m yt (fun hit => ha (mem_filter.mpr ⟨he,hit⟩))
  have logB : 0≤Real.log B := Real.log_nonneg (by exact_mod_cast (show 0<B by dsimp [B]; positivity))
  rw [eq]
  calc
    _ ≤ ∑ _m ∈ A,(D:ℝ)^3*Real.log B := sum_le_sum (fun m hm =>
      sample_bound _ _ _ m D (hE _ (mem_filter.mp hm).1).1 (hE _ (mem_filter.mp hm).1).2 envelope)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right count (mul_nonneg (by positivity) logB)

private lemma log_block (h : ℕ) (hh : 0<h) (L : ℕ) : L+1≤h*(L/h+1) := by
  have a := Nat.mod_add_div L h
  have b := Nat.mod_lt L hh
  rw [Nat.mul_add,Nat.mul_one]; omega

-- On one dyadic block the elementary divisor estimate bounds every multiplicity by C U.
private lemma block_envelope (h : ℕ) (hh : 0<h) : ∃ C : ℕ, 0<C ∧ ∀ N : ℕ, 0<N →
    ∀ t : ℕ, 0<t → t≤4*N^2 → t.divisors.card≤C*2^(Nat.log 2 N/h) := by
  obtain ⟨A,env⟩ := divisor_power_envelope (2*h)
  let C := (A+1)*4*(2^h)^2
  have cp : 0<C := by dsimp [C]; positivity
  refine ⟨C,cp,?_⟩; intro N _ t tp size
  let L := Nat.log 2 N
  let U : ℕ := 2^(L/h)
  have nb : N≤2^h*U^h := calc
    _ ≤ 2^(L+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
    _ ≤ 2^(h*(L/h+1)) := Nat.pow_le_pow_right (by decide) (log_block h hh L)
    _ = _ := by dsimp only [U]; rw [Nat.mul_add,Nat.mul_one,pow_add,Nat.mul_comm h (L/h),pow_mul,Nat.mul_comm]
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by positivity : 2*h≠0)).mp
  calc
    _ ≤ A*t := env t tp
    _ ≤ (A+1)*(4*(2^h*U^h)^2) := Nat.mul_le_mul (by omega) (size.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left nb 2)))
    _ = C*U^(2*h) := by dsimp only [C]; rw [Nat.mul_comm 2 h,pow_mul]; ring
    _ ≤ C^(2*h)*U^(2*h) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by positivity) _)
    _ = _ := (mul_pow _ _ _).symm

private lemma block_log (h : ℕ) (hh : 0<h) (N : ℕ) (hn : 0<N) :
    Real.log (4*(N:ℝ)^2) ≤ (2*h+4:ℝ)*2^(Nat.log 2 N/h) := by
  let L := Nat.log 2 N
  let s := L/h
  have ub : 4*N^2≤2^(2*L+4) := calc
    _ ≤ 4*(2^(L+1))^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le 2)
    _ = _ := by rw [← pow_mul,show 2*L+4=(L+1)*2+2 by omega,pow_add]; ring
  have lg := Real.log_le_log (by positivity : 0<4*(N:ℝ)^2)
    (show 4*(N:ℝ)^2≤(2:ℝ)^(2*L+4) by exact_mod_cast ub)
  rw [Real.log_pow] at lg
  have l2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have a : L≤h*2^s := (Nat.le_succ L).trans ((log_block h hh L).trans (Nat.mul_le_mul_left h (Nat.lt_two_pow_self (n:=s))))
  refine lg.trans ((mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg _)).trans ?_)
  rw [mul_one]; exact_mod_cast (show 2*L+4≤(2*h+4)*2^s by
    nlinarith only [a,Nat.two_pow_pos s])

/-- Absolute loss from deleting products with a large square divisor and
requiring the von Mangoldt factor in every other bilinear term to be prime. -/
theorem critical_product_power_loss :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 0<N →
      let L := Nat.log 2 N
      let U : ℕ := 2^(L/6400000)
      let T := 2^(L/400000-1)
      let B := 4*N^2
      let Y := U^5
      6400000≤L → ∀ u : ZMod N, IsUnit u →
      (∑ m ∈ (Icc 1 B).filter (fun m : ℕ => (m:ZMod N)=u),discardedProductWeight T Y m)/N ≤ C/U := by
  classical
  let h : ℕ := 6400000
  obtain ⟨D,dp,env⟩ := block_envelope h (by decide)
  obtain ⟨C,cp,sparsity⟩ := square_hit_density
  refine ⟨(C:ℝ)*(D:ℝ)^3*(2*h+4),by positivity,?_⟩
  intro N hn L U T B Y big u hu
  have up : 0<U := Nat.two_pow_pos _
  have tp : 0<T := Nat.two_pow_pos _
  have yp : 0<Y := pow_pos up _
  have yt : Y^3≤T := by
    dsimp only [Y,U,T]; rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap : Y^12≤N := calc
    _ = 2^((L/6400000)*5*12) := by dsimp only [Y,U]; rw [← pow_mul,← pow_mul]; simp only [Nat.mul_assoc]
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ N := Nat.pow_log_le_self 2 hn.ne'
  have yr : 0<(Y:ℝ) := by exact_mod_cast yp
  have ur : 0<(U:ℝ) := by exact_mod_cast up
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have raw := deleted_mass hn T Y (D*U) (C*N/Y) yt u (env N hn) (sparsity N Y hn yp cap u hu _ (by
    intro m hm; obtain ⟨hi,eq⟩ := mem_filter.mp (mem_filter.mp hm).1
    exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,eq⟩) (fun _ hm => (mem_filter.mp hm).2))
  have lg : Real.log (B:ℝ)≤(2*h+4:ℝ)*U := by
    dsimp only [B,U,h,L]; push_cast
    simpa only [h,Nat.cast_ofNat] using block_log h (by decide) N hn
  apply (div_le_iff₀ nr).mpr
  refine raw.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lg (by positivity)) (by positivity)).trans_eq ?_)
  dsimp only [Y]; push_cast; field_simp

#print axioms critical_product_power_loss

/-- The surviving bilinear mark, with a prime b and the square-divisor exclusion. -/
@[expose] noncomputable def primeProductMark (T K Y q n : ℕ) : ℝ := by
  classical
  exact ∑ b ∈ (n.divisors.filter (fun b => T<b ∧ T<n/b ∧ K<q*b)).filter
    (fun b => b.Prime ∧ ¬hasLargeSquare Y (q*n)),
    (∑ d ∈ (n/b).divisors.filter (fun d => T<d), (μ d:ℝ))*vonMangoldt b

private lemma row_nn (T Y m q : ℕ) : 0≤discardedVaughanRow T Y m q :=
  sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) vonMangoldt_nonneg)

private lemma row_loss (T K Y q n : ℕ) (qp : 0<q) :
    |longProductMark T K q n-primeProductMark T K Y q n|≤discardedVaughanRow T Y (q*n) q := by
  classical
  let S := n.divisors.filter (fun b => T<b ∧ T<n/b ∧ K<q*b)
  let keep (b : ℕ) := b.Prime ∧ ¬hasLargeSquare Y (q*n)
  let a (b : ℕ) : ℝ := ∑ d ∈ (n/b).divisors.filter (fun d => T<d),(μ d:ℝ)
  let F (b : ℕ) := a b*vonMangoldt b
  change |(∑ b ∈ S,F b)-(∑ b ∈ S.filter keep,F b)|≤_
  rw [← S.sum_filter_add_sum_filter_not keep F,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  dsimp only [discardedVaughanRow]; rw [Nat.mul_div_cancel_left _ qp]
  simp only [F,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  apply sum_le_sum_of_subset_of_nonneg _ (fun b _ _ => mul_nonneg (abs_nonneg _) vonMangoldt_nonneg)
  intro b hb; obtain ⟨hS,hk⟩ := mem_filter.mp hb
  obtain ⟨bd,gt,ga,_⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨bd,gt,ga,by dsimp only [keep] at hk; tauto⟩

-- Map (q,n) to its product m = q*n before summing over the divisors q of m.
theorem cofactor_product_majorant {N : ℕ} (A B : ℕ) (cap : A≤B)
    (Q : Finset ℕ) (qp : ∀ q ∈ Q, 0<q) (u : ZMod N)
    (R : ℕ → ℕ → ℝ) (nn : ∀ m q,0≤R m q) :
    (∑ q ∈ Q, ∑ n ∈ classFactors 0 A q u,R (q*n) q) ≤
      ∑ m ∈ (Icc 1 B).filter (fun m : ℕ => (m:ZMod N)=u),∑ q ∈ m.divisors, R m q := by
  classical
  let E := (Icc 1 B).filter (fun m : ℕ => (m:ZMod N)=u)
  have one (q : ℕ) (hq : q∈Q) : (∑ n ∈ classFactors 0 A q u,R (q*n) q) ≤
      ∑ m ∈ E, if q∣m then R m q else 0 := by
    rw [← sum_filter]
    let S := classFactors 0 A q u
    have sub : S.image (fun n => q*n) ⊆ E.filter (fun m => q∣m) := by
      intro m hm; obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      obtain ⟨hi,eq⟩ := mem_filter.mp hn
      have pos := (Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1
      have lim := (Nat.le_div_iff_mul_le (qp q hq)).mp (mem_Ioc.mp hi).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (qp q hq) pos,
        (by simpa [mul_comm] using lim.trans cap)⟩,by simpa only [Nat.cast_mul] using eq⟩,dvd_mul_right _ _⟩
    calc
      _ = ∑ m ∈ S.image (fun n => q*n),R m q := by
        rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (qp q hq) e)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => nn ..)
  refine (sum_le_sum one).trans ?_
  rw [sum_comm]; apply sum_le_sum; intro m hm
  rw [← sum_filter]; apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => nn ..)
  intro q hq
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hm).1).1⟩

#print axioms cofactor_product_majorant

open MeasureTheory

theorem energy_test_bound (g h : ℝ → ℂ) (hh : MemLp h 2 volume)
    (primitive : ∀ a b, a≤b → g b-g a=∫ x in a..b,h x) (support : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖h x‖^2)≤1) (x : ℝ) (hx : 0≤x) : ‖g x‖≤2 := by
  by_cases high : 2≤x
  · simp [support x high]
  · have p : 0≤2-x := by linarith
    have e := sampled_shift_energy g h hh primitive 1 x (2-x) (2-x) p le_rfl
    simp only [sum_range_one,Nat.cast_zero,zero_mul,add_zero,add_sub_cancel,
      support 2 le_rfl,zero_sub,norm_neg] at e
    have ee := e.trans (mul_le_mul_of_nonneg_left unit p)
    nlinarith [norm_nonneg (g x)]

#print axioms energy_test_bound

/-- At a retained factorization the distinguished prime occurs just once in q*a*b. -/
theorem prime_product_coprime {Y q a b : ℕ} (yb : Y<b) (pr : b.Prime)
    (survives : ¬hasLargeSquare Y (q*(a*b))) : b.Coprime (q*a) := by
  apply pr.coprime_iff_not_dvd.mpr
  intro dv
  apply survives
  exact ⟨b,yb,by simpa [sq,mul_assoc] using Nat.mul_dvd_mul dv (dvd_refl b)⟩

#print axioms prime_product_coprime

/-- Tested ordinary-prime error for the surviving part of the physical packet. -/
@[expose] noncomputable def testedPrimeProductError {N : ℕ} (B T H K Y : ℕ) (W : ℝ)
    (Q : Finset ℕ) (z : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ q ∈ Q, testedCofactorSum B W {q} z g
    (fun n => if H<n then ordinaryMark n-primeProductMark T K Y q n else 0)

private lemma tested_change {N : ℕ} (A B T H K Y : ℕ) (cap : A≤B) (W : ℝ) (wp : 0≤W)
    (Q : Finset ℕ) (qp : ∀ q ∈ Q,0<q) (z : ZMod N) (g : ℝ → ℂ) (test : ∀ x, 0≤x → ‖g x‖≤2) :
    ‖testedPrimeProductError A T H K Y W Q z g-testedLongProductError A T H K W Q z g‖ ≤
      2*∑ m ∈ (Icc 1 B).filter (fun m : ℕ => (m:ZMod N)=z),discardedProductWeight T Y m := by
  classical
  simp only [testedPrimeProductError,testedLongProductError,testedCofactorSum,sum_singleton,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Q, ∑ n ∈ classFactors 0 A q z,2*discardedVaughanRow T Y (q*n) q := by
      apply sum_le_sum; intro q hq; refine (norm_sum_le _ _).trans (sum_le_sum ?_); intro n _
      rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      by_cases cut : H<n
      · simp only [cut,ite_true,sub_sub_sub_cancel_left]
        exact mul_le_mul (test _ (by positivity)) (row_loss T K Y q n (qp q hq)) (abs_nonneg _) (by norm_num)
      · simp only [cut,ite_false,sub_self,abs_zero,mul_zero]; exact mul_nonneg (by norm_num) (row_nn ..)
    _ ≤ _ := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (cofactor_product_majorant A B cap Q qp z (discardedVaughanRow T Y) (row_nn T Y)) (by norm_num)

/-- The original critical two-class test with a prime von Mangoldt factor,
after the short-product and square-divisor exclusions. -/
theorem critical_prime_product_energy :
    ∃ C : ℝ, 0<C ∧ ∀ N H : ℕ, 0<N → ∀ W : ℝ,
    (N:ℝ)^2≤2*W → 2*W≤4*(N:ℝ)^2+1 → ⌊(N:ℝ)^((1:ℝ)/100000)*Real.sqrt W⌋₊≤H →
    ∀ (Q : Finset ℕ) (u v : ZMod N), IsUnit u → IsUnit v →
    ∀ (g h : ℝ → ℂ), MemLp h 2 volume →
    (∀ a b, a≤b → g b-g a=∫ x in a..b,h x) → (∀ x, 2≤x → g x=0) →
    (∫ x, ‖h x‖^2)≤1 →
    let L := Nat.log 2 N
    let J := Nat.log 2 L+1
    let k := L/(3200000*J)
    let T := 2^(L/400000-1)
    let K := N/(T*L^16)
    let U : ℕ := 2^(L/6400000)
    let Y := U^5
    let B := ⌈2*W⌉₊-1
    64≤J → Q⊆Ioc (2^k) (4*N^2/(H+1)) →
      ‖testedPrimeProductError B T H K Y W Q u g-testedPrimeProductError B T H K Y W Q v g‖/N ≤
        100/(L:ℝ)^15+C/U := by
  obtain ⟨C,cp,loss⟩ := critical_product_power_loss
  refine ⟨4*C,by positivity,?_⟩
  intro N H hn W low high mark Q u v hu hv g h hh primitive support unit L J k T K U Y B big sector
  have wp : 0≤W := by nlinarith [sq_nonneg (N:ℝ)]
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have ceilcap : ⌈2*W⌉₊≤4*N^2+1 := Nat.ceil_le.mpr (by push_cast; exact high)
  have cap : B≤4*N^2 := by dsimp only [B]; omega
  have largeL : 6400000≤L := by
    by_contra! bad
    have upper := Nat.log_mono_right (b:=2) bad.le
    have val : Nat.log 2 6400000+1<64 := by decide
    dsimp only [J] at big; omega
  have qp (q : ℕ) (hq : q∈Q) := (Nat.zero_le _).trans_lt (mem_Ioc.mp (sector hq)).1
  let f (z : ZMod N) := testedPrimeProductError B T H K Y W Q z g
  let a (z : ZMod N) := testedLongProductError B T H K W Q z g
  have side (z : ZMod N) (hz : IsUnit z) : ‖f z-a z‖/N ≤ 2*(C/U) := by
    have comparison := tested_change B (4*N^2) T H K Y cap W wp Q qp z g (energy_test_bound g h hh primitive support unit)
    refine (div_le_div_of_nonneg_right comparison nr.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (loss N hn largeL z hz) (by norm_num)
  have old := critical_long_product_energy N H hn W low high mark Q u v hu hv g h hh primitive support unit big sector
  change ‖f u-f v‖/N≤_
  have eq : f u-f v=(a u-a v)+(f u-a u)-(f v-a v) := by abel
  rw [eq]
  refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _)) nr.le).trans ?_
  rw [add_div,add_div]
  exact (add_le_add (add_le_add old (side u hu)) (side v hv)).trans_eq (by ring)

#print axioms critical_prime_product_energy

end HypothesisS
