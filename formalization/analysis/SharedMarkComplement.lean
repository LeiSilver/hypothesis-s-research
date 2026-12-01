module
public import RoughPrimeGrid
public import SignedCofactor
public import Mathlib.Data.Nat.Factorization.PrimePow

/-! Proper powers in a critical unit class and the logarithmic complement
of the shared-input contribution to the signed cofactor sum. -/
public section
open Finset
namespace HypothesisS

private lemma square_block_card {N B j : ℕ} (bp : 0<B) (short : B^3≤N)
    (v : ZMod N) (S : Finset ℕ)
    (inside : ∀ a ∈ S, a/B=j ∧ (a:ZMod N)^2=v) : S.card≤2 := by
  have no_three {a b c : ℕ} (ha : a∈S) (hb : b∈S) (hc : c∈S)
      (ab : a<b) (bc : b<c) : False := by
    obtain ⟨aj,ae⟩ := inside a ha
    obtain ⟨_,be⟩ := inside b hb
    obtain ⟨cj,ce⟩ := inside c hc
    have ca : c-a<B := by
      have ar := Nat.mod_add_div a B
      have cr := Nat.mod_add_div c B
      have cm := Nat.mod_lt c bp
      rw [aj] at ar
      rw [cj] at cr
      omega
    let d := (b-a)*(c-b)*(c-a)
    have dp : 0<d := Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt ab) (Nat.sub_pos_of_lt bc))
      (Nat.sub_pos_of_lt (ab.trans bc))
    have ds : d<B^3 := by
      calc
        _ ≤ B*B*(c-a) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
        _ < B*B*B := Nat.mul_lt_mul_of_pos_left ca (Nat.mul_pos bp bp)
        _ = _ := by ring
    have zd : (d:ZMod N)=0 := by
      dsimp only [d]
      push_cast [Nat.cast_sub ab.le,Nat.cast_sub bc.le,Nat.cast_sub (ab.trans bc).le]
      linear_combination ((c:ZMod N)-b)*(ae.trans be.symm) + ((b:ZMod N)-a)*(ce.trans be.symm)
    rw [ZMod.natCast_eq_zero_iff] at zd
    exact (ds.trans_le short).not_ge (Nat.le_of_dvd dp zd)
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
  rcases lt_or_gt_of_ne ab with h₁|h₁ <;> rcases lt_or_gt_of_ne ac with h₂|h₂ <;>
    rcases lt_or_gt_of_ne bc with h₃|h₃ <;> first
      | exact no_three ha hb hc (by omega) (by omega)
      | exact no_three ha hc hb (by omega) (by omega)
      | exact no_three hb ha hc (by omega) (by omega)
      | exact no_three hb hc ha (by omega) (by omega)
      | exact no_three hc ha hb (by omega) (by omega)
      | exact no_three hc hb ha (by omega) (by omega)

/-- In every block of B consecutive integers with B³ ≤ N a prescribed
quadratic residue has at most two roots. -/
theorem packet_square_root_count {N B H : ℕ} (bp : 0<B) (short : B^3≤N)
    (v : ZMod N) (S : Finset ℕ) (samples : ∀ a ∈ S, a≤H ∧ (a:ZMod N)^2=v) :
    S.card≤2*(H/B+1) := by
  let blocks := range (H/B+1)
  let row (j : ℕ) := S.filter (fun a => a/B=j)
  have cover : S⊆blocks.biUnion row := by
    intro a h
    exact mem_biUnion.mpr ⟨a/B,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (samples a h).1)),
      mem_filter.mpr ⟨h,rfl⟩⟩
  calc
    _ ≤ ∑ j ∈ blocks,(row j).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _j ∈ blocks,2 := sum_le_sum fun j _ => square_block_card bp short v _ (by
      intro a h
      obtain ⟨hm,eq⟩ := mem_filter.mp h
      exact ⟨eq,(samples a hm).2⟩)
    _ = _ := by simp [blocks,mul_comm]

#print axioms packet_square_root_count

private lemma critical_square_card {N : ℕ} [NeZero N] (X : ℝ) (x2 : 2≤X)
    (scale : X^1000=(N:ℝ)) (v : ZMod N) (S : Finset ℕ)
    (hs : ∀ q ∈ S, (q:ℝ)≤2*X^1001 ∧ (q:ZMod N)^2=v) :
    (S.card:ℝ)≤6*X^669 := by
  let B := ⌈X^332⌉₊
  let H := ⌊2*X^1001⌋₊
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have bl : X^332≤(B:ℝ) := Nat.le_ceil _
  have bp : 0<B := by exact_mod_cast (pow_pos xp 332).trans_le bl
  have bu : (B:ℝ)≤2*X^332 := (Nat.ceil_lt_add_one (pow_nonneg xp.le 332)).le.trans
    (by linarith only [one_le_pow₀ x1 (n:=332)])
  have cube : B^3≤N := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg B) bu 3
    have extra : 8≤X^4 := (by norm_num : (8:ℝ)≤2^4).trans (pow_le_pow_left₀ (by norm_num) x2 _)
    have h' := mul_le_mul_of_nonneg_left extra (pow_nonneg xp.le 996)
    rw [show X^996*X^4=X^1000 by ring,scale] at h'
    exact_mod_cast (calc ((B:ℝ)^3) ≤ (2*X^332)^3 := h
                         _ = X^996*8 := by ring
                         _ ≤ _ := h')
  have count := packet_square_root_count bp cube v S (H:=H) (by
    intro q h; exact ⟨Nat.le_floor (hs q h).1,(hs q h).2⟩)
  have quotient : ((H/B:ℕ):ℝ)≤2*X^669 := by
    have mult : ((H/B:ℕ):ℝ)*(B:ℝ)≤(H:ℝ) := by exact_mod_cast Nat.div_mul_le_self H B
    have prod := (mul_le_mul_of_nonneg_left bl (Nat.cast_nonneg (H/B))).trans
      (mult.trans (Nat.floor_le (by positivity : 0≤2*X^1001)))
    rw [show 2*X^1001=2*X^669*X^332 by ring] at prod
    exact le_of_mul_le_mul_right prod (pow_pos xp 332)
  have raw : (S.card:ℝ)≤2*(((H/B:ℕ):ℝ)+1) := by exact_mod_cast count
  linarith only [raw,quotient,one_le_pow₀ x1 (n:=669)]

/-- Absolute mass of all proper prime-power marks in a critical unit row,
allowing any subset, individual cofactors, and complex weights of norm at most one. -/
theorem critical_proper_power_tail {N : ℕ} [NeZero N] (W : ℝ) (u : ZMod N) (hu : IsUnit u)
    (E : Finset (ℕ × ℕ)) (t : ℕ × ℕ → ℕ) (w : ℕ × ℕ → ℂ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^1999≤W → W≤X^2001 →
    (∀ a ∈ E, a.1.Prime ∧ 2≤a.2 ∧ 0<t a ∧ (a.1:ℝ)^a.2*t a≤2*W ∧
      (a.1:ZMod N)^a.2*t a=u ∧ ‖w a‖≤1) →
    (∑ a ∈ E, ‖(Real.log a.1:ℂ)*w a‖)/Real.sqrt W≤10000000/X^107 := by
  intro X x2 wl wh data
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have scale : X^1000=(N:ℝ) := by
    dsimp only [X]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have cap (a) (h : a∈E) : (a.1:ℝ)^a.2≤X^2002 := by
    have ⟨_,_,tp,sz,_,_⟩ := data a h
    have one : (1:ℝ)≤t a := by exact_mod_cast tp
    have s := mul_le_mul_of_nonneg_left one (pow_nonneg (Nat.cast_nonneg a.1) a.2)
    rw [mul_one] at s
    calc
      _ ≤ 2*W := s.trans sz
      _ ≤ X*X^2001 := mul_le_mul x2 wh ((pow_pos xp _).trans_le wl).le xp.le
      _ = _ := by ring
  have logs (a) (h : a∈E) : (a.2:ℝ)*Real.log a.1≤2002*X := by
    have q := Real.log_le_log (pow_pos (by exact_mod_cast (data a h).1.pos) _) (cap a h)
    rw [Real.log_pow, Real.log_pow] at q
    exact q.trans (by push_cast; linarith [Real.log_le_sub_one_of_pos xp])
  have half : (1:ℝ)/2≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h; linarith
  let small := E.filter (fun a => (a.1:ℝ)≤X^890)
  let large := E.filter (fun a => ¬(a.1:ℝ)≤X^890)
  have small_bound : (small.card:ℝ)≤4004*X^891 := by
    have sub : small ⊆ (Icc 1 ⌊X^890⌋₊) ×ˢ (Icc 1 ⌊4004*X⌋₊) := by
      intro a ha
      obtain ⟨he,cut⟩ := mem_filter.mp ha
      have ⟨prime,iex,_,_,_,_⟩ := data a he
      have qlog : (1:ℝ)/2≤Real.log a.1 := half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast prime.two_le))
      have h := (mul_le_mul_of_nonneg_left qlog (Nat.cast_nonneg a.2)).trans (logs a he)
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨prime.pos,Nat.le_floor cut⟩,
        mem_Icc.mpr ⟨by omega,Nat.le_floor (by linarith only [h])⟩⟩
    have k := card_le_card sub
    simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at k
    have cast : (small.card:ℝ)≤(⌊X^890⌋₊:ℝ)*(⌊4004*X⌋₊:ℝ) := by exact_mod_cast k
    exact (cast.trans (mul_le_mul (Nat.floor_le (pow_nonneg xp.le _)) (Nat.floor_le (by positivity))
      (Nat.cast_nonneg _) (pow_nonneg xp.le _))).trans_eq (by ring)
  have large_data (a) (h : a∈large) : a.2=2 ∧ (a.1:ℝ)≤2*X^1001 ∧ (t a:ℝ)≤2*X^221 := by
    obtain ⟨he,cut⟩ := mem_filter.mp h
    have ⟨prime,iex,tp,sz,_,_⟩ := data a he
    have big : X^890<(a.1:ℝ) := lt_of_not_ge cut
    have qp : (1:ℝ)≤a.1 := by exact_mod_cast prime.pos
    have sq : a.2=2 := by
      by_contra ne
      have high := (pow_lt_pow_left₀ big (pow_nonneg xp.le 890) (by decide : (3:ℕ)≠0)).trans_le
        (pow_le_pow_right₀ qp (by omega : 3≤a.2))
      rw [← pow_mul] at high
      exact (high.trans_le (cap a he)).not_ge (pow_le_pow_right₀ x1 (by decide))
    rw [sq] at sz
    have qa : (a.1:ℝ)^2≤X^2002 := by simpa only [sq] using cap a he
    have qq : (a.1:ℝ)≤X^1001 := by
      apply (sq_le_sq₀ (Nat.cast_nonneg _) (pow_nonneg xp.le _)).mp
      simpa only [← pow_mul] using qa
    have lower := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg xp.le _) big.le 2)
      (Nat.cast_nonneg (t a))).trans (sz.trans (mul_le_mul_of_nonneg_left wh (by norm_num)))
    rw [show 2*X^2001=(X^890)^2*(2*X^221) by ring] at lower
    exact ⟨sq,by linarith only [qq,pow_nonneg xp.le 1001],le_of_mul_le_mul_left lower (by positivity)⟩
  let T := Icc 1 ⌊2*X^221⌋₊
  let roots (k : ℕ) := (Icc 1 ⌊2*X^1001⌋₊).filter (fun q : ℕ => (q:ZMod N)^2=u*(k:ZMod N)⁻¹)
  let row (k : ℕ) := (roots k).image (fun q => (q,2))
  have cover : large⊆T.biUnion row := by
    intro a h
    obtain ⟨eq,ub,tk⟩ := large_data a h
    obtain ⟨prime,_,tp,_,congr,_⟩ := data a (mem_filter.mp h).1
    rw [eq] at congr
    have unit := isUnit_of_mul_isUnit_right (show IsUnit ((a.1:ZMod N)^2*t a) by rw [congr]; exact hu)
    have cop := (ZMod.isUnit_iff_coprime _ _).mp unit
    have residue : (a.1:ZMod N)^2=u*(t a:ZMod N)⁻¹ := by
      rw [← congr, mul_assoc,ZMod.coe_mul_inv_eq_one _ cop,mul_one]
    exact mem_biUnion.mpr ⟨t a,mem_Icc.mpr ⟨tp,Nat.le_floor tk⟩,mem_image.mpr
      ⟨a.1,mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.pos,Nat.le_floor ub⟩,residue⟩,Prod.ext rfl eq.symm⟩⟩
  have total := (card_le_card cover).trans card_biUnion_le
  have ct : (large.card:ℝ)≤∑ k ∈ T,((row k).card:ℝ) := by exact_mod_cast total
  have per (k : ℕ) : ((row k).card:ℝ)≤6*X^669 := by
    have im : (row k).card≤(roots k).card := card_image_le
    refine (by exact_mod_cast im : ((row k).card:ℝ)≤(roots k).card).trans
      (critical_square_card X x2 scale (u*(k:ZMod N)⁻¹) (roots k) ?_)
    intro q h
    obtain ⟨hb,eq⟩ := mem_filter.mp h
    exact ⟨(by exact_mod_cast (mem_Icc.mp hb).2 : (q:ℝ)≤⌊2*X^1001⌋₊).trans
      (Nat.floor_le (by positivity)),eq⟩
  have large_bound : (large.card:ℝ)≤12*X^890 := by
    have ct' := ct.trans (sum_le_sum (fun k _ => per k))
    simp only [sum_const,nsmul_eq_mul,T,Nat.card_Icc,Nat.add_sub_cancel] at ct'
    exact (ct'.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))).trans_eq (by ring)
  have all_card : (E.card:ℝ)≤4016*X^891 := by
    have join : small.card+large.card=E.card := card_filter_add_card_filter_not ..
    have jr : (small.card:ℝ)+large.card=E.card := by exact_mod_cast join
    linarith only [jr,small_bound,large_bound,pow_le_pow_right₀ x1 (by decide : 890≤891)]
  have mass : (∑ a ∈ E, ‖(Real.log a.1:ℂ)*w a‖)≤10000000*X^892 := by
    calc
      _ ≤ ∑ _a ∈ E,2002*X := by
        apply sum_le_sum; intro a h
        have ⟨prime,ie,_,_,_,weight⟩ := data a h
        have lp := Real.log_nonneg (by exact_mod_cast prime.pos : (1:ℝ)≤a.1)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lp]
        have l := mul_le_mul_of_nonneg_right (show (1:ℝ)≤a.2 by exact_mod_cast (by omega : 1≤a.2)) lp
        rw [one_mul] at l
        exact ((mul_le_mul_of_nonneg_left weight lp).trans_eq (mul_one _)).trans (l.trans (logs a h))
      _ = (E.card:ℝ)*(2002*X) := by simp [nsmul_eq_mul]
      _ ≤ (4016*X^891)*(2002*X) := mul_le_mul_of_nonneg_right all_card (by positivity)
      _ ≤ _ := by nlinarith only [pow_nonneg xp.le 892]
  have root : X^999≤Real.sqrt W := (Real.le_sqrt (pow_nonneg xp.le _) ((pow_pos xp _).trans_le wl).le).mpr (by
    rw [← pow_mul]; exact (pow_le_pow_right₀ x1 (by decide)).trans wl)
  have wp := Real.sqrt_pos.mpr ((pow_pos xp _).trans_le wl)
  rw [div_le_div_iff₀ wp (pow_pos xp 107)]
  calc
    _ ≤ (10000000*X^892)*X^107 := mul_le_mul_of_nonneg_right mass (pow_nonneg xp.le 107)
    _ = 10000000*X^999 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left root (by norm_num)

#print axioms critical_proper_power_tail

open ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius Interval

/-- Actual pairs (outer factor, cofactor) in one unit class. Replacing the
ordinary prime weight by von Mangoldt has power-saving absolute cost. -/
theorem critical_mangoldt_tail {N : ℕ} [NeZero N] (W M : ℝ) (u : ZMod N) (hu : IsUnit u)
    (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℂ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^1999≤W → W≤X^2001 → 0≤M →
    (∀ a ∈ E, ⌊2*X^1001⌋₊<a.1 ∧ 0<a.2 ∧ (a.1:ℝ)*a.2≤2*W ∧
      (a.1:ZMod N)*a.2=u ∧ ‖w a‖≤M) →
    (∑ a ∈ E, ‖((vonMangoldt a.1-ordinaryMark a.1:ℝ):ℂ)*w a‖)/Real.sqrt W ≤
      M*(10000000/X^107) := by
  classical
  intro X x2 wl wh m0 data
  let S := E.filter (fun a => IsPrimePow a.1 ∧ ¬a.1.Prime)
  let code (a : ℕ × ℕ) := (a.1.minFac,a.1.factorization a.1.minFac)
  let cof (b : ℕ × ℕ) := (u*(((b.1^b.2:ℕ):ZMod N))⁻¹).val
  have decoded (a) (ha : a∈S) :
      (code a).1.Prime ∧ 2≤(code a).2 ∧ (code a).1^(code a).2=a.1 ∧ cof (code a)=a.2 := by
    obtain ⟨he,powr,np⟩ := mem_filter.mp ha
    obtain ⟨cut,tp,sz,row,_⟩ := data a he
    have one : a.1≠1 := powr.ne_one
    have prime := Nat.minFac_prime one
    have rep := powr.minFac_pow_factorization_eq
    have ie : 2≤a.1.factorization a.1.minFac := by
      by_contra! h
      rcases (show a.1.factorization a.1.minFac=0 ∨ a.1.factorization a.1.minFac=1 by omega) with iz|io
      · rw [iz,pow_zero] at rep; exact one rep.symm
      · rw [io,pow_one] at rep; exact np (rep ▸ prime)
    have pc := (ZMod.isUnit_iff_coprime a.1 N).mp (isUnit_of_mul_isUnit_left
      (show IsUnit ((a.1:ZMod N)*a.2) by rw [row]; exact hu))
    have eq := (critical_tail_cofactor W a.1 a.2 u wh cut sz pc row).2
    exact ⟨prime,ie,rep,by dsimp only [cof,code]; rw [rep]; exact eq.symm⟩
  have uniq : Set.InjOn code (S : Set _) := by
    intro a ha b hb eq
    have h := decoded a ha
    have k := decoded b hb
    rw [eq] at h
    exact Prod.ext (h.2.2.1.symm.trans k.2.2.1) (h.2.2.2.symm.trans k.2.2.2)
  have main := critical_proper_power_tail W u hu (S.image code) cof (fun _ => 1) x2 wl wh (by
    intro b h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨p,i,rep,cf⟩ := decoded a ha
    obtain ⟨_,tp,sz,row,_⟩ := data a (mem_filter.mp ha).1
    rw [cf]
    refine ⟨p,i,tp,?_,?_,by simp⟩
    · simpa only [← Nat.cast_pow,rep] using sz
    · simpa only [← Nat.cast_pow,rep] using row)
  rw [sum_image uniq] at main
  let diff (a : ℕ × ℕ) := ‖((vonMangoldt a.1-ordinaryMark a.1:ℝ):ℂ)*w a‖
  have restrict : ∑ a ∈ S,diff a=∑ a ∈ E,diff a := by
    apply sum_subset (filter_subset ..)
    intro a he hs
    have miss : ¬(IsPrimePow a.1 ∧ ¬a.1.Prime) := fun h => hs (mem_filter.mpr ⟨he,h⟩)
    by_cases p : a.1.Prime
    · simp [diff,ordinaryMark,p,vonMangoldt_apply_prime p]
    · have mv := vonMangoldt_eq_zero_iff.mpr (fun hp => miss ⟨hp,p⟩)
      simp [diff,ordinaryMark,p,mv]
  change (∑ a ∈ E,diff a)/Real.sqrt W≤_
  rw [← restrict]
  calc
    _ ≤ (∑ a ∈ S, M*‖(Real.log (code a).1:ℂ)*(1:ℂ)‖)/Real.sqrt W := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg W)
      apply sum_le_sum; intro a h
      obtain ⟨he,powr,np⟩ := mem_filter.mp h
      have bound := mul_le_mul_of_nonneg_left (data a he).2.2.2.2 (norm_nonneg (Real.log a.1.minFac:ℂ))
      simpa [diff,ordinaryMark,np,vonMangoldt_apply,powr,code,norm_mul,mul_comm M] using bound
    _ = M*((∑ a ∈ S, ‖(Real.log (code a).1:ℂ)*(1:ℂ)‖)/Real.sqrt W) := by rw [← mul_sum,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left main m0

#print axioms critical_mangoldt_tail

/-- Signed cofactor and Sobolev test of Theorem 12.50 on any selected
subset of the tail, including the original roughness and cofactor cuts. -/
theorem signed_mangoldt_tail {N : ℕ} [NeZero N] (W D : ℝ) (u : ZMod N) (hu : IsUnit u)
    (E : Finset (ℕ × ℕ)) (g v : ℝ → ℂ)
    (hv : MemLp v 2 volume) (prim : ∀ l r, l≤r → g r-g l=∫ x in l..r,v x)
    (right : ∀ x, 2≤x → g x=0) (energy : (∫ x, ‖v x‖^2)≤1) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^1999≤W → W≤X^2001 → 1≤D →
    (∀ a ∈ E, ⌊2*X^1001⌋₊<a.1 ∧ 0<a.2 ∧ (a.1:ℝ)*a.2≤2*W ∧ (a.1:ZMod N)*a.2=u) →
    (∑ a ∈ E, ‖((vonMangoldt a.1-ordinaryMark a.1:ℝ):ℂ)*
      ((∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d => d∣a.2),(μ d:ℂ))*g ((a.1:ℝ)*a.2/W))‖)/Real.sqrt W
       ≤ (2*D)*(10000000/X^107) := by
  intro X x2 wl wh d1 samples
  have dp : 0≤D := by linarith
  have wp := (pow_pos (show 0<X by linarith) 1999).trans_le wl
  apply critical_mangoldt_tail W (2*D) u hu E _ x2 wl wh (by positivity)
  intro a h
  have ⟨cut,tp,sz,row⟩ := samples a h
  refine ⟨cut,tp,sz,row,?_⟩
  let ds := (Icc 1 ⌊D⌋₊).filter (fun d => d∣a.2)
  have cd : ds.card≤⌊D⌋₊ := (card_le_card (filter_subset ..)).trans_eq (by simp)
  have m : ‖∑ d ∈ ds,(μ d:ℂ)‖≤D := calc
    _ ≤ ∑ d ∈ ds,‖(μ d:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ ds,(1:ℝ) := sum_le_sum (fun d _ => by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=d))
    _ = (ds.card:ℝ) := by simp
    _ ≤ _ := (by exact_mod_cast cd : (ds.card:ℝ)≤⌊D⌋₊).trans (Nat.floor_le dp)
  rw [norm_mul,mul_comm 2 D]
  exact mul_le_mul m (energy_test_bound g v hv prim right energy _ (by positivity)) (norm_nonneg _) dp

#print axioms signed_mangoldt_tail

lemma full_short_mu {s J : ℕ} (sp : 1<s) (sj : s≤J) :
    ∑ d ∈ (Icc 1 J).filter (fun d => d∣s),(μ d:ℝ)=0 := by
  have equal : (Icc 1 J).filter (fun d => d∣s)=s.divisors := by
    ext d; simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨_,dv⟩; exact ⟨dv,by omega⟩
    · rintro ⟨dv,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos dv (by omega),(Nat.le_of_dvd (by omega) dv).trans sj⟩,dv⟩
  rw [equal]
  have eq := congrArg (fun f : ArithmeticFunction ℝ => f s) (coe_moebius_mul_coe_zeta (R:=ℝ))
  change ((μ : ArithmeticFunction ℝ)*(ζ : ArithmeticFunction ℝ)) s=(1:ArithmeticFunction ℝ) s at eq
  rw [coe_mul_zeta_apply,one_apply_ne (by omega : s≠1)] at eq
  exact eq

#print axioms full_short_mu

private lemma prescribed_mangoldt {m b Q : ℕ} (mp : 0<m) :
    (∑ r ∈ m.divisors.filter (fun r => Q<r ∧ b∣m/r),vonMangoldt r) =
      if b∣m then Real.log (m/b:ℕ)-∑ r ∈ (m/b).divisors.filter (fun r => r≤Q),vonMangoldt r else 0 := by
  by_cases bm : b∣m
  · simp only [bm,ite_true]
    have quotient : 0<m/b := Nat.div_pos (Nat.le_of_dvd mp bm) (Nat.pos_of_dvd_of_pos bm mp)
    have equal : m.divisors.filter (fun r => Q<r ∧ b∣m/r)=(m/b).divisors.filter (fun r => Q<r) := by
      ext r; simp only [mem_filter,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨rm,_⟩,large,div⟩
        exact ⟨⟨(Nat.dvd_div_iff_mul_dvd bm).mpr (by simpa [mul_comm] using (Nat.dvd_div_iff_mul_dvd rm).mp div),quotient.ne'⟩,large⟩
      · rintro ⟨⟨dv,_⟩,large⟩
        have rm := dv.trans (Nat.div_dvd_of_dvd bm)
        exact ⟨⟨rm,mp.ne'⟩,large,(Nat.dvd_div_iff_mul_dvd rm).mpr
          (by simpa [mul_comm] using (Nat.dvd_div_iff_mul_dvd bm).mp dv)⟩
    rw [equal]
    have split := (m/b).divisors.sum_filter_add_sum_filter_not (fun r => Q<r) (fun r => vonMangoldt r)
    simp only [not_lt,vonMangoldt_sum] at split
    linarith
  · simp only [bm,ite_false]
    apply sum_eq_zero; intro r h
    obtain ⟨hr,_,dv⟩ := mem_filter.mp h
    exact (bm (dv.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr)))).elim

/-- At each sampled product, the entire part with input dividing the cofactor
has a logarithmic complement with no outer factors exceeding Q. -/
theorem shared_signed_complement (m n Q : ℕ) (D : ℝ) (mp : 0<m) (np : 2≤n) :
    (∑ r ∈ m.divisors.filter (fun r => Q<r ∧ n∣m/r ∧ D<(m/r:ℕ)),
      vonMangoldt r*(∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d => d∣m/r),(μ d:ℝ))) =
    ∑ d ∈ Icc 1 ⌊D⌋₊, (μ d:ℝ)*
      (if n.lcm d∣m then Real.log (m/(n.lcm d):ℕ)-
        ∑ r ∈ (m/(n.lcm d)).divisors.filter (fun r => r≤Q),vonMangoldt r else 0) := by
  let J := ⌊D⌋₊
  let U (s : ℕ) := ∑ d ∈ (Icc 1 J).filter (fun d => d∣s),(μ d:ℝ)
  let R := m.divisors.filter (fun r => Q<r ∧ n∣m/r)
  have cut : ∑ r ∈ R.filter (fun r => D<(m/r:ℕ)),vonMangoldt r*U (m/r)=
      ∑ r ∈ R,vonMangoldt r*U (m/r) := by
    apply sum_subset (filter_subset ..); intro r hr miss
    have low : (m/r:ℕ)≤D := le_of_not_gt (fun h => miss (mem_filter.mpr ⟨hr,h⟩))
    obtain ⟨rm,_,dv⟩ := mem_filter.mp hr
    have pos := Nat.div_pos (Nat.le_of_dvd mp (Nat.dvd_of_mem_divisors rm)) (Nat.pos_of_mem_divisors rm)
    rw [show U (m/r)=0 from full_short_mu (by have := Nat.le_of_dvd pos dv; omega) (Nat.le_floor low),mul_zero]
  have initial : m.divisors.filter (fun r => Q<r ∧ n∣m/r ∧ D<(m/r:ℕ))=
      R.filter (fun r => D<(m/r:ℕ)) := by ext; simp [R,and_assoc]
  rw [initial]
  change (∑ r ∈ R.filter _,vonMangoldt r*U (m/r))=_
  rw [cut]
  calc
    _ = ∑ d ∈ Icc 1 J,(μ d:ℝ)* ∑ r ∈ R.filter (fun r => d∣m/r),vonMangoldt r := by
      simp only [U,sum_filter,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro d _
      apply sum_congr rfl; intro r _
      by_cases h : d∣m/r <;> simp [h,mul_comm]
    _ = _ := by
      apply sum_congr rfl; intro d _
      have same : R.filter (fun r => d∣m/r)=m.divisors.filter (fun r => Q<r ∧ n.lcm d∣m/r) := by
        ext r; simp [R,Nat.lcm_dvd_iff,and_assoc]
      rw [same,prescribed_mangoldt mp]

#print axioms shared_signed_complement

end HypothesisS
