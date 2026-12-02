module
public import SharedMarkCancellation

/-! Unweighted counts of ordinary primes in consecutive blocks of a fixed
progression, with one count table for the whole critical height range. -/
public section
open Finset MeasureTheory ArithmeticFunction
open scoped Interval ArithmeticFunction.Moebius
namespace HypothesisS

/-- The clipped count depends only on the modulus, cutoff, block and residue. -/
@[expose] def criticalBlockPrimes {N : ℕ} (Q L j : ℕ) (c : ZMod N) : Finset ℕ :=
  (Ioc (j*L) ((j+1)*L)).filter (fun p : ℕ => Q<p ∧ p.Prime ∧ (p:ZMod N)=c)

private lemma block_count_cap {N : ℕ} [NeZero N] (Q H j : ℕ) (c : ZMod N) :
    (criticalBlockPrimes Q (H*N) j c).card≤H+1 := by
  have np := Nat.pos_of_ne_zero (NeZero.ne N)
  have bounds (p) (hp : p∈criticalBlockPrimes Q (H*N) j c) :
      j*H≤p/N ∧ p/N≤j*H+H := by
    have ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    constructor
    · apply (Nat.le_div_iff_mul_le np).mpr; simpa [Nat.mul_assoc] using lo.le
    · have e := Nat.div_le_div_right (c:=N) hi
      rw [← Nat.mul_assoc,Nat.mul_div_cancel _ np,Nat.add_mul,one_mul] at e; exact e
  have cast := card_le_card_of_injOn (s:=criticalBlockPrimes Q (H*N) j c) (t:=range (H+1))
    (fun p => p/N-j*H) (by
      intro p hp; have b := bounds p hp; apply mem_range.mpr; change p/N-j*H<H+1; omega) (by
      intro p hp q hq eq
      have a := bounds p hp; have b := bounds q hq
      change p/N-j*H=q/N-j*H at eq
      have quot : p/N=q/N := by omega
      have res := congrArg ZMod.val ((mem_filter.mp hp).2.2.2.trans (mem_filter.mp hq).2.2.2.symm)
      simp only [ZMod.val_natCast] at res
      calc
        p = p%N+N*(p/N) := (Nat.mod_add_div ..).symm
        _ = q%N+N*(q/N) := by rw [res,quot]
        _ = q := Nat.mod_add_div ..)
  simpa using cast

@[expose] noncomputable def gridVariation (f : ℕ → ℂ) (k : ℕ) : ℝ := ∑ i ∈ range k,‖f (i+1)-f i‖

lemma grid_variation_path (f : ℕ → ℂ) {k l : ℕ} (kl : k≤l) :
    ‖f l-f k‖≤gridVariation f l-gridVariation f k := by
  induction l,kl using Nat.le_induction with
  | base => simp
  | succ l _ ih =>
    have tri : ‖f (l+1)-f k‖≤‖f (l+1)-f l‖+‖f l-f k‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (f (l+1)) (f l) (f k)
    simp only [gridVariation,sum_range_succ] at ih ⊢
    linarith

#print axioms grid_variation_path

private lemma freeze_blocks {N : ℕ} [NeZero N] (Q H J : ℕ) (c : ZMod N) (f : ℕ → ℂ) :
    let L := H*N
    let P := criticalBlockPrimes Q L
    ‖(∑ j ∈ range J, ∑ p ∈ P j c,f p)-
       ∑ j ∈ range J,((P j c).card:ℂ)*f ((j+1)*L)‖ ≤ (H+1:ℕ)*gridVariation f (J*L) := by
  intro L P
  have mono : Monotone (gridVariation f) := by
    intro a b le
    exact sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => norm_nonneg _)
  have one (j : ℕ) : ‖(∑ p ∈ P j c,f p)-((P j c).card:ℂ)*f ((j+1)*L)‖≤
      (H+1:ℕ)*(gridVariation f ((j+1)*L)-gridVariation f (j*L)) := by
    rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    have delta := sub_nonneg.mpr (mono (Nat.mul_le_mul_right L (Nat.le_succ j)))
    calc
      _ ≤ ∑ p ∈ P j c,‖f p-f ((j+1)*L)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P j c,(gridVariation f ((j+1)*L)-gridVariation f (j*L)) := by
        apply sum_le_sum; intro p hp
        have ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
        rw [norm_sub_rev]
        exact (grid_variation_path f hi).trans (sub_le_sub_left (mono lo.le) _)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast block_count_cap Q H j c) delta
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => one j)).trans_eq ?_)
  rw [← mul_sum]
  congr 1
  induction J with
  | zero => simp [gridVariation]
  | succ j ih => rw [sum_range_succ,ih]; ring

/-- Total variation of unit-energy samples on a grid of length at most four. -/
lemma grid_variation_of_energy (g v : ℝ → ℂ) (hv : MemLp v 2 volume)
    (prim : ∀ a b, a≤b → g b-g a=∫ x in a..b,v x)
    (unit : (∫ x, ‖v x‖^2)≤1) (s : ℝ) (sn : 0≤s) (U : ℕ) (us : (U:ℝ)*s≤4) :
    gridVariation (fun k => g ((k:ℝ)*s)) U≤2 := by
  let b (k : ℕ) := g ((k:ℝ)*s)
  change (∑ k ∈ range U, ‖b (k+1)-b k‖)≤2
  have cs := sq_sum_le_card_mul_sum_sq (s:=range U) (f:=fun k => ‖b (k+1)-b k‖)
  rw [card_range] at cs
  have e := sampled_shift_energy g v hv prim U 0 s s sn le_rfl
  have diff (k : ℕ) : ‖g (0+k*s+s)-g (0+k*s)‖=‖b (k+1)-b k‖ := by dsimp [b]; push_cast; ring_nf
  simp_rw [diff] at e
  have limit := (mul_le_mul_of_nonneg_left (e.trans ((mul_le_mul_of_nonneg_left unit sn).trans_eq (mul_one _))) (Nat.cast_nonneg U)).trans us
  nlinarith only [cs,limit,sq_nonneg ((∑ k ∈ range U, ‖b (k+1)-b k‖)-2)]

#print axioms grid_variation_of_energy

private lemma log_test_variation (g v : ℝ → ℂ) (hv : MemLp v 2 volume)
    (prim : ∀ a b, a≤b → g b-g a=∫ x in a..b,v x) (right : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖v x‖^2)≤1) (s : ℝ) (sn : 0≤s) (U : ℕ) (up : 1≤U) (us : (U:ℝ)*s≤4) :
    gridVariation (fun p => (Real.log p:ℂ)*g ((p:ℝ)*s)) U ≤ 4*Real.log U := by
  let a (k : ℕ) := Real.log k
  let b (k : ℕ) := g ((k:ℝ)*s)
  have variation : ∑ k ∈ range U, ‖b (k+1)-b k‖≤2 :=
    grid_variation_of_energy g v hv prim unit s sn U us
  have inc (k : ℕ) : 0≤a (k+1)-a k := by
    by_cases hz : k=0
    · simp [a,hz]
    · exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast Nat.le_succ k))
  have tel (n : ℕ) : (∑ k ∈ range n, (a (k+1)-a k))=a n := by
    induction n with
    | zero => simp [a]
    | succ n ih => rw [sum_range_succ,ih]; ring
  have lU := Real.log_nonneg (by exact_mod_cast up : (1:ℝ)≤U)
  calc
    _ ≤ ∑ k ∈ range U,((Real.log U)*‖b (k+1)-b k‖+2*(a (k+1)-a k)) := by
      apply sum_le_sum; intro k hk
      have ku := mem_range.mp hk
      have pos : 1≤k+1 := by omega
      have logle := Real.log_le_log (by exact_mod_cast pos : 0<((k+1:ℕ):ℝ)) (by exact_mod_cast ku : ((k+1:ℕ):ℝ)≤U)
      have bb := energy_test_bound g v hv prim right unit ((k:ℝ)*s) (by positivity)
      change ‖(a (k+1):ℂ)*b (k+1)-(a k:ℂ)*b k‖≤_
      rw [show (a (k+1):ℂ)*b (k+1)-(a k:ℂ)*b k=(a (k+1):ℂ)*(b (k+1)-b k)+((a (k+1)-a k:ℝ):ℂ)*b k by push_cast; ring]
      refine (norm_add_le ..).trans (add_le_add ?_ ?_)
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pos))]
        exact mul_le_mul_of_nonneg_right logle (norm_nonneg _)
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inc k),mul_comm 2]
        exact mul_le_mul_of_nonneg_left bb (inc k)
    _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,tel]; dsimp only [a]; nlinarith only [mul_le_mul_of_nonneg_left variation lU]

@[expose] def primeSlice {N : ℕ} (Q U : ℕ) (c : ZMod N) :=
  (Ioc 0 U).filter (fun p : ℕ => Q<p ∧ p.Prime ∧ (p:ZMod N)=c)

private lemma collect_blocks {N : ℕ} (Q L J : ℕ) (c : ZMod N) (f : ℕ → ℂ) :
    (∑ j ∈ range J, ∑ p ∈ criticalBlockPrimes Q L j c, f p)=∑ p ∈ primeSlice Q (J*L) c,f p := by
  simp only [criticalBlockPrimes,primeSlice,sum_filter]
  induction J with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih]
    apply sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.mul_le_mul_right L (Nat.le_succ j))

@[expose] def blockNumber (B L t : ℕ) := B/t/L+1

@[expose] noncomputable def ordinaryTailRow {N : ℕ} (Q B t : ℕ) (W : ℝ) (c : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ p ∈ primeSlice Q (B/t) c, (Real.log p:ℂ)*g ((p:ℝ)*t/W)

@[expose] noncomputable def countTailRow {N : ℕ} (Q B L t : ℕ) (W : ℝ) (c : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ j ∈ range (blockNumber B L t),
    ((criticalBlockPrimes Q L j c).card:ℂ)*(Real.log ((j+1)*L:ℕ):ℂ)*g ((((j+1)*L:ℕ):ℝ)*t/W)

/-- Replacing prime locations and logarithms in one cofactor progression
by an endpoint costs one test variation times the maximal block occupancy. -/
theorem progression_block_error {N : ℕ} [NeZero N] (Q H t : ℕ) (W : ℝ) (c : ZMod N)
    (g v : ℝ → ℂ) (hv : MemLp v 2 volume)
    (prim : ∀ a b, a≤b → g b-g a=∫ x in a..b,v x) (right : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖v x‖^2)≤1) (wp : 1≤W) (hp : 0<H) (tp : 0<t)
    (small : H*N≤Q) (tq : t*Q≤⌊2*W⌋₊) :
    ‖ordinaryTailRow Q ⌊2*W⌋₊ t W c g-countTailRow Q ⌊2*W⌋₊ (H*N) t W c g‖≤
      ((H:ℝ)+1)*(4*Real.log (4*W)) := by
  let B := ⌊2*W⌋₊
  let L := H*N
  let J := blockNumber B L t
  let U := J*L
  let f (p : ℕ) := (Real.log p:ℂ)*g ((p:ℝ)*(t/W))
  have np := Nat.pos_of_ne_zero (NeZero.ne N)
  have lp : 0<L := Nat.mul_pos hp np
  have up : 1≤U := Nat.mul_pos (Nat.succ_pos _) lp
  have upper : B/t≤U := by
    have rem := Nat.mod_lt (B/t) lp
    have eq := Nat.mod_add_div (B/t) L
    dsimp [U,J,blockNumber]; rw [Nat.add_mul,one_mul,mul_comm (B/t/L)]; omega
  have product : U*t≤2*B := by
    have low := Nat.div_mul_le_self (B/t) L
    have less := Nat.mul_le_mul_right t low
    have known := Nat.div_mul_le_self B t
    have tail := (Nat.mul_le_mul_left t small).trans tq
    dsimp only [U,J,blockNumber]; rw [Nat.add_mul,one_mul,Nat.add_mul]
    rw [Nat.mul_comm t] at tail; change L*t≤B at tail; omega
  have realcap : (U:ℝ)*t≤4*W := by
    have r : (U:ℝ)*t≤2*(B:ℝ) := by exact_mod_cast product
    exact r.trans (by linarith only [Nat.floor_le (by linarith : 0≤2*W)])
  have den : 0<W := by linarith
  have us : (U:ℝ)*((t:ℝ)/W)≤4 := by rw [← mul_div_assoc]; exact (div_le_iff₀ den).mpr realcap
  have ub : (U:ℝ)≤4*W := (by simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast tp : (1:ℝ)≤t) (Nat.cast_nonneg U) : (U:ℝ)≤U*(t:ℝ)).trans realcap
  have extend : (∑ p ∈ primeSlice Q (B/t) c,f p)=∑ p ∈ primeSlice Q U c,f p := by
    apply sum_subset
    · intro p h; obtain ⟨range,inside⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp range).1,(mem_Ioc.mp range).2.trans upper⟩,inside⟩
    · intro p h out
      obtain ⟨range,inside⟩ := mem_filter.mp h
      have more : ¬p≤B/t := fun le => out (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp range).1,le⟩,inside⟩)
      have big := Nat.lt_of_floor_lt (lt_of_not_ge (more ∘ (Nat.le_div_iff_mul_le tp).mpr))
      dsimp [f]; rw [← mul_div_assoc,right _ ((le_div_iff₀ den).mpr (by exact_mod_cast big.le)),mul_zero]
  have raw := freeze_blocks Q H J c f
  dsimp only at raw
  rw [collect_blocks] at raw
  change ‖(∑ p ∈ primeSlice Q U c,f p)-_‖≤_ at raw
  rw [← extend] at raw
  have variation := log_test_variation g v hv prim right unit ((t:ℝ)/W) (by positivity) U up us
  have change : ‖ordinaryTailRow Q B t W c g-countTailRow Q B L t W c g‖≤((H+1:ℕ):ℝ)*gridVariation f U := by
    simpa only [ordinaryTailRow,countTailRow,f,J,U,L,mul_assoc,mul_div_assoc] using raw
  have logs := Real.log_le_log (by exact_mod_cast up : 0<(U:ℝ)) ub
  have vcap : gridVariation f U≤4*Real.log (4*W) := variation.trans (mul_le_mul_of_nonneg_left logs (by norm_num))
  exact change.trans (by push_cast; exact mul_le_mul_of_nonneg_left vcap (by positivity))

#print axioms progression_block_error

/-- Subsets and cofactor weights can include the original roughness test,
Möbius sum and input coprimality. -/
@[expose] noncomputable def primeTailByCofactor {N : ℕ} (Q B : ℕ) (W : ℝ)
    (T : Finset ℕ) (w : ℕ → ℂ) (r : ℕ → ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ t ∈ T,w t*ordinaryTailRow Q B t W (r t) g

@[expose] noncomputable def blockCountTail {N : ℕ} (Q B L : ℕ) (W : ℝ)
    (T : Finset ℕ) (w : ℕ → ℂ) (r : ℕ → ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ t ∈ T,w t*countTailRow Q B L t W (r t) g

/-- Simultaneous replacement for an arbitrary weighted selection of cofactors. -/
theorem cofactor_block_error {N : ℕ} [NeZero N] (Q H : ℕ) (W D : ℝ)
    (T : Finset ℕ) (w : ℕ → ℂ) (r : ℕ → ZMod N) (g v : ℝ → ℂ)
    (hv : MemLp v 2 volume) (prim : ∀ a b, a≤b → g b-g a=∫ x in a..b,v x)
    (right : ∀ x, 2≤x → g x=0) (unit : (∫ x, ‖v x‖^2)≤1)
    (wp : 1≤W) (hp : 0<H) (small : H*N≤Q)
    (sel : ∀ t ∈ T, 0<t ∧ t*Q≤⌊2*W⌋₊ ∧ ‖w t‖≤D) :
    ‖primeTailByCofactor Q ⌊2*W⌋₊ W T w r g-blockCountTail Q ⌊2*W⌋₊ (H*N) W T w r g‖≤
      T.card*(D*((H:ℝ)+1)*(4*Real.log (4*W))) := by
  rw [primeTailByCofactor,blockCountTail,←sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ T,D*((H:ℝ)+1)*(4*Real.log (4*W)) := by
      apply sum_le_sum; intro t ht
      obtain ⟨tp,tq,wt⟩ := sel t ht
      rw [← mul_sub,norm_mul,mul_assoc D]
      exact mul_le_mul wt (progression_block_error Q H t W (r t) g v hv prim right unit wp hp tp small tq)
        (norm_nonneg _) ((norm_nonneg _).trans wt)
    _ = _ := by simp [nsmul_eq_mul]

#print axioms cofactor_block_error

/-- One table with block length independent of height, test, residues and
cofactor weights throughout the critical window. -/
theorem critical_block_count_error {N : ℕ} [NeZero N] (W D : ℝ)
    (T : Finset ℕ) (w : ℕ → ℂ) (r : ℕ → ZMod N) (g v : ℝ → ℂ)
    (hv : MemLp v 2 volume) (prim : ∀ a b, a≤b → g b-g a=∫ x in a..b,v x)
    (right : ∀ x, 2≤x → g x=0) (unit : (∫ x, ‖v x‖^2)≤1) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let H := ⌊X⌋₊
    let B := ⌊2*W⌋₊
    2≤X → X^1999≤W → W≤X^2001 → 0≤D → D≤X^((1:ℝ)/100) →
    (∀ t ∈ T, 0<t ∧ t*Q≤B ∧ ‖w t‖≤D) →
    ‖primeTailByCofactor Q B W T w r g-blockCountTail Q B (H*N) W T w r g‖/Real.sqrt W≤
      3204800*X^((-48:ℝ)/100) := by
  intro X Q H B x2 wl wh dp dx sel
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have wp := (one_le_pow₀ x1 (n:=1999)).trans wl
  have wpos : 0<W := by linarith
  have sx := Real.sqrt_pos.mpr xp
  have sw := Real.sqrt_pos.mpr wpos
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have ql : X^1002≤(Q:ℝ) := by
    have floor := Nat.lt_floor_add_one (2*X^1002)
    change 2*X^1002<(Q:ℝ)+1 at floor
    linarith only [floor,one_le_pow₀ x1 (n:=1002)]
  have qp : 0<Q := by exact_mod_cast (pow_pos xp 1002).trans_le ql
  have hp : 0<H := Nat.le_floor (by simpa using x1)
  have hl : (H:ℝ)≤X := Nat.floor_le xp.le
  have length : H*N≤Q := by
    exact_mod_cast (calc (H:ℝ)*(N:ℝ)≤X*(N:ℝ) := by gcongr
                         _ = X^1001 := by rw [← scale]; ring
                         _ ≤ X^1002 := pow_le_pow_right₀ x1 (by decide)
                         _ ≤ _ := ql)
  have raw := cofactor_block_error Q H W D T w r g v hv prim right unit wp hp length sel
  have subset : T⊆Icc 1 (B/Q) := fun t ht => mem_Icc.mpr ⟨(sel t ht).1,(Nat.le_div_iff_mul_le qp).mpr (sel t ht).2.1⟩
  have cnt : T.card≤B/Q := by simpa using card_le_card subset
  have cq : (T.card:ℝ)*(Q:ℝ)≤2*W :=
    (by exact_mod_cast (Nat.le_div_iff_mul_le qp).mp cnt : (T.card:ℝ)*(Q:ℝ)≤B).trans (Nat.floor_le (by positivity))
  have root : Real.sqrt W≤X^1000*Real.sqrt X := Real.sqrt_le_iff.mpr ⟨by positivity, wh.trans_eq (by rw [mul_pow,Real.sq_sqrt xp.le]; ring)⟩
  have factor : ((H:ℝ)+1)*Real.sqrt X*Real.sqrt W≤2*(Q:ℝ) := calc
    _ ≤ (2*X)*Real.sqrt X*(X^1000*Real.sqrt X) := by gcongr; linarith only [hl,x1]
    _ = 2*X^1002 := by rw [show (2*X)*Real.sqrt X*(X^1000*Real.sqrt X)=2*X^1001*(Real.sqrt X)^2 by ring,Real.sq_sqrt xp.le]; ring
    _ ≤ _ := by gcongr
  have countScale : (T.card:ℝ)*((H:ℝ)+1)*Real.sqrt X≤4*Real.sqrt W := by
    apply le_of_mul_le_mul_right (a:=Real.sqrt W) _ sw
    calc
      _ = (T.card:ℝ)*(((H:ℝ)+1)*Real.sqrt X*Real.sqrt W) := by ring
      _ ≤ (T.card:ℝ)*(2*(Q:ℝ)) := by gcongr
      _ ≤ 4*W := by linarith only [cq]
      _ = _ := by nlinarith only [Real.sq_sqrt wpos.le]
  have logcap := Real.log_le_log (by positivity : 0<4*W) (calc
    4*W ≤ X^2*X^2001 := mul_le_mul (by nlinarith only [x2,sq_nonneg (X-2)]) wh (by positivity) (sq_nonneg _)
    _ = X^2003 := by ring)
  rw [Real.log_pow] at logcap
  have logsmall := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/100)
  have lg : 4*Real.log (4*W)≤801200*X^((1:ℝ)/100) := by push_cast at logcap; linarith only [logcap,logsmall]
  have main := mul_le_mul_of_nonneg_right countScale (mul_nonneg dp (mul_nonneg (by norm_num : (0:ℝ)≤4) (Real.log_nonneg (by linarith : 1≤4*W))))
  have nr := mul_le_mul_of_nonneg_right raw sx.le
  have mult : ‖primeTailByCofactor Q B W T w r g-blockCountTail Q B (H*N) W T w r g‖*Real.sqrt X ≤
      Real.sqrt W*(3204800*(X^((1:ℝ)/100)*X^((1:ℝ)/100))) := calc
    _ ≤ 4*Real.sqrt W*(D*(4*Real.log (4*W))) := by dsimp only [B]; linarith only [nr,main]
    _ ≤ 4*Real.sqrt W*(X^((1:ℝ)/100)*(801200*X^((1:ℝ)/100))) := by gcongr; exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    _ = _ := by ring
  have expo : X^((-48:ℝ)/100)=(X^((1:ℝ)/100)*X^((1:ℝ)/100))/Real.sqrt X := by
    rw [← Real.rpow_add xp,Real.sqrt_eq_rpow,← Real.rpow_sub xp]; norm_num
  rw [expo,← mul_div_assoc,div_le_div_iff₀ sw sx]; linarith only [mult]

#print axioms critical_block_count_error

@[expose] noncomputable def markedCofactors (N Q B Z a : ℕ) (D : ℝ) : Finset ℕ :=
  (Icc 1 (B/Q)).filter (fun t => D<(t:ℝ) ∧ ¬a∣t ∧ t.Coprime (primorial Z) ∧ t.Coprime N)

@[expose] noncomputable def cofactorMu (D : ℝ) (t : ℕ) : ℂ :=
  ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d => d∣t),(μ d:ℂ)

@[simp]
lemma cofactorMu_one (t : ℕ) : cofactorMu 1 t=1 := by simp [cofactorMu, sum_filter]

#print axioms cofactorMu_one

theorem cofactorMu_bound {D : ℝ} (dp : 0≤D) (t : ℕ) : ‖cofactorMu D t‖≤D := by
  let ds := (Icc 1 ⌊D⌋₊).filter (fun d => d∣t)
  have cd : ds.card≤⌊D⌋₊ := (card_le_card (filter_subset ..)).trans_eq (by simp)
  calc
    _ ≤ ∑ d ∈ ds,‖(μ d:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ ds,(1:ℝ) := sum_le_sum (fun d _ => by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d))
    _ = (ds.card:ℝ) := by simp
    _ ≤ _ := (by exact_mod_cast cd : (ds.card:ℝ)≤⌊D⌋₊).trans (Nat.floor_le dp)

#print axioms cofactorMu_bound

private lemma supported_grid_mem {N Q p t : ℕ} [NeZero N] {W : ℝ} (qp : 0<Q)
    (lo : Q<p) (tp : 0<t) (pt : p*t≤⌊2*W⌋₊) (wp : 0<W) :
    t<criticalGridEnd N Q 1 W := by
  have np := Nat.pos_of_ne_zero (NeZero.ne N)
  have cap := (div_le_iff₀ (by positivity : 0<(Q:ℝ)*N)).mp (Nat.le_ceil (2*W/((Q:ℝ)*N)))
  have high : (p:ℝ)*t≤2*W := (by exact_mod_cast pt : (p:ℝ)*t≤⌊2*W⌋₊).trans (Nat.floor_le (by positivity))
  have less := mul_lt_mul_of_pos_right (by exact_mod_cast lo : (Q:ℝ)<p) (by exact_mod_cast tp : 0<(t:ℝ))
  have strict : (Q:ℝ)*t < Q*((⌈2*W/((Q:ℝ)*N)⌉₊:ℝ)*N) := by linarith only [less,high,cap]
  have qr : 0<(Q:ℝ) := by exact_mod_cast qp
  simpa only [criticalGridEnd,Nat.cast_one,mul_one] using (show t<⌈2*W/((Q:ℝ)*N)⌉₊*N by exact_mod_cast lt_of_mul_lt_mul_left strict qr.le)

private lemma solve_class {N t p : ℕ} {u : ZMod N} (tc : t.Coprime N) :
    (p:ZMod N)*t=u ↔ (p:ZMod N)=u*(t:ZMod N)⁻¹ := by
  have inv := ZMod.coe_mul_inv_eq_one t tc
  constructor
  · rintro rfl; rw [mul_assoc,inv,mul_one]
  · intro eq; rw [eq,mul_assoc,mul_comm _ (t:ZMod N),inv,mul_one]

/-- The prime/cofactor support of the surviving row in both summation orders. -/
theorem surviving_pair_iff {N : ℕ} [NeZero N] (Q Z a : ℕ) (W D : ℝ)
    (u : ZMod N) (hu : IsUnit u) (wp : 0<W) (d1 : 1≤D) (qp : 0<Q) (zq : Z≤Q) (p t : ℕ) :
    let B := ⌊2*W⌋₊
    (p∈(Ioc Q B).filter (fun p => p.Prime ∧ p.Coprime N) ∧
     t∈(range (criticalGridEnd N Q 1 W)).filter (fun t : ℕ => (D<(t:ℝ) ∧ Z<(p*t).minFac ∧ (p:ZMod N)*t=u) ∧ ¬a∣t ∧ p*t≤B)) ↔
    p∈primeSlice Q (B/t) (u*(t:ZMod N)⁻¹) ∧ t∈markedCofactors N Q B Z a D := by
  intro B
  simp only [markedCofactors,primeSlice,mem_filter,mem_Ioc,mem_Icc,mem_range]
  constructor
  · rintro ⟨⟨⟨lo,_⟩,pr,_⟩,_,⟨dt,rough,row⟩,dv,pt⟩
    have tp : 1<t := by exact_mod_cast d1.trans_lt dt
    have tc := (ZMod.isUnit_iff_coprime t N).mp (isUnit_of_mul_isUnit_right (row ▸ hu))
    have cp := ((rough_primorial_iff _ _ (tp.trans_le (Nat.le_mul_of_pos_left t pr.pos))).mpr rough).of_dvd_left (dvd_mul_left t p)
    exact ⟨⟨⟨pr.pos,(Nat.le_div_iff_mul_le (by omega)).mpr pt⟩,lo,pr,(solve_class tc).mp row⟩,
      ⟨by omega,(Nat.le_div_iff_mul_le qp).mpr (by rw [mul_comm]; exact (Nat.mul_le_mul_right t lo.le).trans pt)⟩,dt,dv,cp,tc⟩
  · rintro ⟨⟨⟨_,pb⟩,lo,pr,res⟩,⟨tp,_⟩,dt,dv,cp,tc⟩
    have pt := (Nat.le_div_iff_mul_le tp).mp pb
    have row := (solve_class tc).mpr res
    have pc := (ZMod.isUnit_iff_coprime p N).mp (isUnit_of_mul_isUnit_left (row ▸ hu))
    have zp := zq.trans_lt lo
    have pf := pr.coprime_iff_not_dvd.mpr (fun h => zp.not_ge (pr.dvd_primorial_iff.mp h))
    have high : 1<p*t := pr.one_lt.trans_le (Nat.le_mul_of_pos_right p tp)
    exact ⟨⟨⟨lo,(Nat.le_mul_of_pos_right p tp).trans pt⟩,pr,pc⟩,
      supported_grid_mem qp lo tp pt wp,⟨dt,(rough_primorial_iff _ _ high).mp (pf.mul_left cp),row⟩,dv,pt⟩

#print axioms surviving_pair_iff

/-- Exact transposition of the surviving part of the manuscript's signed
prime band. The last incomplete cofactor interval is cut at physical support. -/
theorem surviving_band_by_cofactor {N : ℕ} [NeZero N] (Q Z a : ℕ) (W D : ℝ)
    (u : ZMod N) (hu : IsUnit u) (g : ℝ → ℂ) (right : ∀ x, 2≤x → g x=0)
    (wp : 0<W) (d1 : 1≤D) (qp : 0<Q) (zq : Z≤Q) :
    let B := ⌊2*W⌋₊
    signedMarkedBand Q B Z D W u g-sharedPrimeTail Q Z a D W u g=
      primeTailByCofactor Q B W (markedCofactors N Q B Z a D) (cofactorMu D)
        (fun t => u*(t:ZMod N)⁻¹) g := by
  classical
  intro B
  let P := (Ioc Q B).filter (fun p => p.Prime ∧ p.Coprime N)
  let V := range (criticalGridEnd N Q 1 W)
  let K (p t : ℕ) := D<(t:ℝ) ∧ Z<(p*t).minFac ∧ (p:ZMod N)*t=u
  let S (p : ℕ) := V.filter (fun t => K p t ∧ ¬a∣t ∧ p*t≤B)
  let M (p t : ℕ) := (Real.log p:ℂ)*(cofactorMu D t*g ((p:ℝ)*t/W))
  calc
    _ = ∑ p ∈ P, ∑ t ∈ S p,M p t := by
      rw [signedMarkedBand,sharedPrimeTail,←sum_sub_distrib]
      apply sum_congr rfl; intro p _
      rw [←mul_sub]; dsimp only [S,M]; rw [←mul_sum]; congr 1
      simp only [V,B,sum_filter,←sum_sub_distrib]
      apply sum_congr rfl; intro t _
      change (if K p t then _ else _) - (if D<(t:ℝ) ∧ a∣t ∧ Z<(p*t).minFac ∧ (p:ZMod N)*t=u then _ else _) = _
      by_cases good : K p t
      · have ⟨dt,rough,row⟩ := good
        by_cases dv : a∣t
        · simp [good,dt,rough,row,dv]
        · by_cases pt : p*t≤B
          · have hit : p*t≤⌊2*W⌋₊ := pt
            simp [good,dt,rough,row,dv,hit,cofactorMu,sum_filter]
          · have gt := Nat.lt_of_floor_lt (lt_of_not_ge pt)
            have zero := right ((p:ℝ)*t/W) ((le_div_iff₀ wp).mpr (by exact_mod_cast gt.le))
            simp [good,dt,rough,row,dv,zero]
      · have bad : ¬(D<(t:ℝ) ∧ a∣t ∧ Z<(p*t).minFac ∧ (p:ZMod N)*t=u) := fun h => good ⟨h.1,h.2.2⟩
        simp [good,bad]
    _ = ∑ t ∈ markedCofactors N Q B Z a D, ∑ p ∈ primeSlice Q (B/t) (u*(t:ZMod N)⁻¹),M p t := by
      exact sum_comm' (surviving_pair_iff Q Z a W D u hu wp d1 qp zq)
    _ = _ := by
      unfold primeTailByCofactor ordinaryTailRow; apply sum_congr rfl; intro t _
      rw [mul_sum]; apply sum_congr rfl; intro p _; dsimp only [M]; ring

#print axioms surviving_band_by_cofactor

/-- The unweighted block model for one class, using exactly the screened
cofactors that survive deletion of a prescribed divisor. -/
@[expose] noncomputable def markedBlockTail {N : ℕ} (Q B L Z a : ℕ) (D W : ℝ)
    (u : ZMod N) (g : ℝ → ℂ) : ℂ :=
  blockCountTail Q B L W (markedCofactors N Q B Z a D) (cofactorMu D) (fun t => u*(t:ZMod N)⁻¹) g

/-- Approximation of the full signed prime-tail difference by one height-independent
unweighted table, including the cost of erasing the prescribed cofactor divisor. -/
theorem critical_signed_block_table :
    ∃ C : ℝ, 0<C ∧ ∀ (N a : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    let L := ⌊X⌋₊*N
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    1<a → (a:ℝ)≤X^((198:ℝ)/100) →
    ∀ (u v : ZMod N), IsUnit u → IsUnit v → ∀ (g h : ℝ → ℂ),
    MemLp h 2 volume → (∀ l r, l≤r → g r-g l=∫ x in l..r,h x) →
    (∀ x, x≤1 → g x=0) → (∀ x, 2≤x → g x=0) → (∫ x, ‖h x‖^2)≤1 →
    ‖(signedMarkedBand Q B Z D W u g-signedMarkedBand Q B Z D W v g)-
      (markedBlockTail Q B L Z a D W u g-markedBlockTail Q B L Z a D W v g)‖/Real.sqrt W≤C*X^((-48:ℝ)/100) := by
  obtain ⟨C,cp,shared⟩ := critical_shared_prime_cancellation
  refine ⟨C+2*3204800,by linarith,?_⟩
  intro N a inst W D X Q Z B L even x2 wl wh d1 dx ap ax u v hu hv g h hh prim left right unit
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have wp : 0<W := (pow_pos xp 1999).trans_le wl
  have dp : 0≤D := by linarith
  have qp : 0<Q := Nat.le_floor (by push_cast; linarith only [one_le_pow₀ x1 (n:=1002)])
  have npos : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [← Real.rpow_mul_natCast npos.le]; norm_num
  have zq : Z≤Q := by
    apply Nat.floor_mono
    calc
      Real.log N/400000 ≤ (N:ℝ) := by linarith [Real.log_le_sub_one_of_pos npos]
      _ = X^1000 := scale.symm
      _ ≤ 2*X^1002 := by linarith only [pow_le_pow_right₀ x1 (by decide : 1000≤1002),pow_nonneg xp.le 1002]
  let A (z : ZMod N) := signedMarkedBand Q B Z D W z g
  let S (z : ZMod N) := sharedPrimeTail Q Z a D W z g
  let M (z : ZMod N) := markedBlockTail Q B L Z a D W z g
  let T := markedCofactors N Q B Z a D
  have sel (t) (ht : t∈T) : 0<t ∧ t*Q≤B ∧ ‖cofactorMu D t‖≤D := by
    obtain ⟨tp,tq⟩ := mem_Icc.mp (mem_filter.mp ht).1
    exact ⟨tp,(Nat.le_div_iff_mul_le qp).mp tq,cofactorMu_bound dp t⟩
  have one (z : ZMod N) (hz : IsUnit z) : ‖A z-S z-M z‖/Real.sqrt W≤3204800*X^((-48:ℝ)/100) := by
    dsimp only [A,S,M,markedBlockTail]
    rw [surviving_band_by_cofactor Q Z a W D z hz g right wp d1 qp zq]
    exact critical_block_count_error W D T (cofactorMu D) _ g h hh prim right unit x2 wl wh dp dx sel
  have cut := shared N a W D even x2 wl wh d1 dx ap ax u v hu hv g h hh prim left right unit
  change ‖S u-S v‖/Real.sqrt W≤_ at cut
  change ‖(A u-A v)-(M u-M v)‖/Real.sqrt W≤_
  have id : (A u-A v)-(M u-M v)=(A u-S u-M u)-(A v-S v-M v)+(S u-S v) := by ring
  rw [id]
  have tri := (norm_add_le ((A u-S u-M u)-(A v-S v-M v)) (S u-S v)).trans (add_le_add (norm_sub_le _ _) (le_refl _))
  have norm := div_le_div_of_nonneg_right tri (Real.sqrt_nonneg W)
  rw [add_div,add_div] at norm
  linarith only [norm,one u hu,one v hv,cut]

#print axioms critical_signed_block_table

open Filter

/-- A single ordinary-prime count table serves every small input and half-dyadic
critical packet; absolute normalized approximation errors are summable. -/
theorem mixed_block_table_packets :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let A := (Real.log N)^2*(Real.log (Real.log N))^4
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let L := ⌊X⌋₊*N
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
       (markedBlockTail Q ⌊2*W j⌋₊ L Z (s j n) (D j) (W j) (u j n) (g j n)-
        markedBlockTail Q ⌊2*W j⌋₊ L Z (s j n) (D j) (W j) (v j n) (g j n))‖/Real.sqrt (W j))
      ≤ C*X^((-46:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := critical_signed_block_table
  refine ⟨C,cp,?_⟩
  filter_upwards [sum_mixed_input_errors cp.le,sum_mixed_packet_errors cp.le] with N inputs heights
  intro inst X A Q Z L W even J D s u v g h packets tests
  apply heights J _ (fun j hj => (packets j hj).2.1)
  intro j hj
  apply inputs
  intro n hn big nx
  obtain ⟨sp,sn,hu,hv,hh,prim,left,right,unit⟩ := tests j hj n hn
  obtain ⟨wl,wh,d1,dx⟩ := packets j hj
  exact row N (s j n) (W j) (D j) even big wl wh d1 dx sp (((by exact_mod_cast sn : (s j n:ℝ)≤n).trans nx).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤X) (by norm_num : (98:ℝ)/100≤198/100)))
    (u j n) (v j n) hu hv (g j n) (h j n) hh prim left right unit

#print axioms mixed_block_table_packets

end HypothesisS
