module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Removing repeated prime factors from large-mark counts in a unit progression. -/
public section

open Finset Real
namespace HypothesisS

private lemma weighted_prime_tail (j z : ℕ) (hz : 0<z) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q.Prime ∧ z<q ∧ q≤2^j*z) :
    (∑ q ∈ S, Real.log q / (q:ℝ)^2) ≤ 4*Real.log 4/z := by
  induction j generalizing z S with
  | zero =>
    have empty : S=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro q h; obtain ⟨_,lt,le⟩ := hs q h; simp at le; omega)
    rw [empty, sum_empty]; positivity
  | succ j ih =>
    let A := S.filter (fun q => q≤2*z)
    let D := S.filter (fun q => ¬q≤2*z)
    have zp : (0:ℝ)<z := by exact_mod_cast hz
    have logs : (∑ q ∈ A, Real.log q) ≤ Real.log 4*(2*(z:ℝ)) := by
      have sub : A ⊆ Nat.primesLE (2*z) := by
        intro q h
        exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp h).2,(hs q (mem_filter.mp h).1).1⟩
      refine (sum_le_sum_of_subset_of_nonneg sub (fun q h _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).pos))).trans ?_
      rw [← Chebyshev.theta_eq_sum_primesLE_log]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        Chebyshev.theta_le_log4_mul_x (x:=((2*z:ℕ):ℝ)) (by positivity)
    have block : (∑ q ∈ A, Real.log q/(q:ℝ)^2) ≤ 2*Real.log 4/z := calc
      _ ≤ ∑ q ∈ A, Real.log q/(z:ℝ)^2 := by
        apply sum_le_sum; intro q h
        obtain ⟨hp,lt,_⟩ := hs q (mem_filter.mp h).1
        have qz : (z:ℝ)≤q := by exact_mod_cast lt.le
        exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hp.pos))
          (by positivity) (by gcongr)
      _ = (∑ q ∈ A, Real.log q)/(z:ℝ)^2 := (sum_div _ _ _).symm
      _ ≤ (Real.log 4*(2*(z:ℝ)))/(z:ℝ)^2 := by gcongr
      _ = _ := by field_simp
    have tail := ih (2*z) (by omega) D (by
      intro q h
      obtain ⟨hS,hlarge⟩ := mem_filter.mp h
      obtain ⟨hp,_,upper⟩ := hs q hS
      exact ⟨hp,by omega,upper.trans_eq (by rw [pow_succ]; ring)⟩)
    have split := S.sum_filter_add_sum_filter_not (fun q => q≤2*z) (fun q : ℕ => Real.log q/(q:ℝ)^2)
    rw [← split]
    refine (add_le_add block tail).trans_eq ?_
    push_cast; field_simp; ring

lemma prime_square_tail (z B : ℕ) (hz : 2≤z) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q.Prime ∧ z<q ∧ q≤B) :
    (∑ q ∈ S, 1/(q:ℝ)^2) ≤ 4*Real.log 4/((z:ℝ)*Real.log z) := by
  have zp : (1:ℝ)<z := by exact_mod_cast (by omega : 1<z)
  have lp := Real.log_pos zp
  have upper : B≤2^B*z := by
    have h := Nat.lt_two_pow_self (n:=B)
    exact h.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have tail := weighted_prime_tail B z (by omega) S
    (fun q h => ⟨(hs q h).1,(hs q h).2.1,(hs q h).2.2.trans upper⟩)
  rw [← div_div, le_div_iff₀ lp, sum_mul]
  refine le_trans (sum_le_sum ?_) tail
  intro q h
  have le : (z:ℝ)≤q := by exact_mod_cast (hs q h).2.1.le
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  gcongr

#print axioms prime_square_tail

/-- Count multiples of a divisor coprime to the modulus in a single residue class. -/
theorem divisor_row_card (B N d : ℕ) (hN : 0<N) (hd : 0<d) (hc : d.Coprime N)
    (u : ZMod N) (S : Finset ℕ) (hs : ∀ m ∈ S, m≤B ∧ (m:ZMod N)=u ∧ d∣m) :
    (S.card:ℝ)≤(B:ℝ)/(N*d)+1 := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have inj := card_le_card_of_injOn (s:=S) (t:=range (B/(d*N)+1)) (fun m => m/d/N) (by
    intro m h
    change m/d/N ∈ range _
    rw [mem_range, Nat.div_div_eq_div_mul]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (hs m h).1)) (by
    intro m hm n hn h
    change m/d/N=n/d/N at h
    obtain ⟨_,mu,md⟩ := hs m hm
    obtain ⟨_,nu,nd⟩ := hs n hn
    have recover (k : ℕ) (hk : d∣k) (ku : (k:ZMod N)=u) :
        ((k/d:ℕ):ZMod N)=u*(d:ZMod N)⁻¹ := by
      have prod : ((k/d:ℕ):ZMod N)*(d:ZMod N)=u := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hk, ku]
      rw [← prod, mul_assoc, ZMod.coe_mul_inv_eq_one _ hc, mul_one]
    have rem := congrArg ZMod.val ((recover m md mu).trans (recover n nd nu).symm)
    simp only [ZMod.val_natCast] at rem
    have eq : m/d=n/d := by
      calc
        _ = m/d%N + N*(m/d/N) := (Nat.mod_add_div _ _).symm
        _ = n/d%N + N*(n/d/N) := by rw [rem,h]
        _ = _ := Nat.mod_add_div _ _
    simpa [Nat.div_mul_cancel md, Nat.div_mul_cancel nd] using congrArg (· * d) eq)
  rw [card_range] at inj
  have cast : (S.card:ℝ)≤((B/(d*N):ℕ):ℝ)+1 := by exact_mod_cast inj
  refine cast.trans (add_le_add_left ?_ _)
  apply (le_div_iff₀ (by positivity)).mpr
  have le : ((B/(d*N):ℕ):ℝ)*(d*N)≤B := by exact_mod_cast Nat.div_mul_le_self B (d*N)
  simpa only [mul_comm (N:ℝ) d] using le

#print axioms divisor_row_card

private lemma square_divisor_cut {B m d p : ℕ} (hm : 0<m) (mb : m≤B)
    (hp : p.Prime) (pd : p∣m) (large : B<p^2) (dd : d^2∣m) : d≤B.sqrt.sqrt := by
  have pc : p.Coprime d := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    exact (not_lt_of_ge ((Nat.le_of_dvd hm ((pow_dvd_pow_of_dvd hd 2).trans dd)).trans mb)) large)
  have prod := (Nat.le_of_dvd hm ((pc.symm.pow_left 2).mul_dvd_of_dvd_of_dvd dd pd)).trans mb
  have small : d^2≤p := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right p h.le]
  apply Nat.le_sqrt'.mpr
  apply Nat.le_sqrt'.mpr
  calc
    (d^2)^2 = d^2*d^2 := by ring
    _ ≤ d^2*p := Nat.mul_le_mul_left _ small
    _ ≤ _ := prod

private lemma repeated_prime_cover (B N z : ℕ) (u : ZMod N) (hu : IsUnit u)
    {m p : ℕ} (hm : 0<m) (mb : m≤B) (mu : (m:ZMod N)=u)
    (rough : ∀ q ∈ m.primeFactors, z<q) (hp : p.Prime) (pd : p∣m) (large : B<p^2)
    (bad : ¬Squarefree m) :
    ∃ q, q.Prime ∧ q.Coprime N ∧ z<q ∧ q≤B.sqrt.sqrt ∧ q^2∣m := by
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨q,hq,qd⟩ := bad
  have d : q∣m := (dvd_mul_right q q).trans qd
  have q2 : q^2∣m := by simpa only [sq] using qd
  have mc : m.Coprime N := (ZMod.isUnit_iff_coprime _ _).mp (mu ▸ hu)
  exact ⟨q,hq,mc.of_dvd_left d,rough q (Nat.mem_primeFactors.mpr ⟨hq,d,hm.ne'⟩),
    square_divisor_cut hm mb hp pd large q2,q2⟩

private lemma mark_norm_le {m p B : ℕ} {g : ℂ} (hm : 0<m) (mb : m≤B)
    (hp : p.Prime) (pd : p∣m) (hg : ‖g‖≤1) : ‖(Real.log p:ℂ)*g‖≤Real.log B := by
  have lp : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have pb : (p:ℝ)≤B := by exact_mod_cast (Nat.le_of_dvd hm pd).trans mb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg lp]
  exact (mul_le_mul_of_nonneg_left hg lp).trans ((mul_one _).le.trans (Real.log_le_log (by exact_mod_cast hp.pos) pb))

/-- Total contribution removed by requiring squarefree samples in a marked unit class.
The selected prime divisor may depend on the sample. The set E can impose any further
cuts on the sample or its mark. -/
theorem squarefree_marked_packet (B N z : ℕ) (hB : 1≤B) (hN : 0<N) (hz : 2≤z)
    (u : ZMod N) (hu : IsUnit u) (E : Finset ℕ) (p : ℕ → ℕ) (g : ℕ → ℂ)
    (samples : ∀ m ∈ E, 0<m ∧ m≤B ∧ (m:ZMod N)=u)
    (rough : ∀ m ∈ E, ∀ q ∈ m.primeFactors, z<q)
    (marks : ∀ m ∈ E, (p m).Prime ∧ p m∣m ∧ B<(p m)^2)
    (unit : ∀ m ∈ E, ‖g m‖≤1) :
    ‖(∑ m ∈ E, (Real.log (p m):ℂ)*g m) -
       ∑ m ∈ E.filter Squarefree, (Real.log (p m):ℂ)*g m‖ ≤
      Real.log B*((B:ℝ)/N*(4*Real.log 4/((z:ℝ)*Real.log z)) + B.sqrt.sqrt) := by
  classical
  let D := E.filter (fun m => ¬Squarefree m)
  let F := (Ioc z B.sqrt.sqrt).filter (fun q => q.Prime ∧ q.Coprime N)
  let row (q : ℕ) := E.filter (fun m => q^2∣m)
  have cover : D ⊆ F.biUnion row := by
    intro m h
    obtain ⟨hm,bad⟩ := mem_filter.mp h
    obtain ⟨pos,mb,mu⟩ := samples _ hm
    obtain ⟨pr,pd,large⟩ := marks _ hm
    obtain ⟨q,hq,hc,hzq,qb,qd⟩ := repeated_prime_cover B N z u hu pos mb mu (rough _ hm) pr pd large bad
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzq,qb⟩,hq,hc⟩,mem_filter.mpr ⟨hm,qd⟩⟩
  have c : D.card≤∑ q ∈ F, (row q).card := (card_le_card cover).trans card_biUnion_le
  have c' : (D.card:ℝ)≤∑ q ∈ F, ((row q).card:ℝ) := by exact_mod_cast c
  have each (q) (h : q∈F) : ((row q).card:ℝ)≤(B:ℝ)/N*(1/(q:ℝ)^2)+1 := by
    obtain ⟨_,hp,hc⟩ := mem_filter.mp h
    have bound := divisor_row_card B N (q^2) hN (pow_pos hp.pos 2) (hc.pow_left 2) u (row q) (by
      intro m hm; obtain ⟨he,hd⟩ := mem_filter.mp hm
      exact ⟨(samples m he).2.1,(samples m he).2.2,hd⟩)
    push_cast at bound
    exact bound.trans_eq (by ring)
  have num : (F.card:ℝ)≤B.sqrt.sqrt := by
    have sub : F ⊆ Icc 1 B.sqrt.sqrt := by
      intro q h
      have ⟨_,qb⟩ := mem_Ioc.mp (mem_filter.mp h).1
      exact mem_Icc.mpr ⟨(mem_filter.mp h).2.1.pos,qb⟩
    exact_mod_cast (by simpa using card_le_card sub : F.card≤B.sqrt.sqrt)
  have tail := prime_square_tail z B.sqrt.sqrt hz F (by
    intro q h; exact ⟨(mem_filter.mp h).2.1,mem_Ioc.mp (mem_filter.mp h).1⟩)
  have count := c'.trans (sum_le_sum each)
  rw [sum_add_distrib, ← mul_sum] at count
  simp only [sum_const, nsmul_eq_mul, mul_one] at count
  have split := E.sum_filter_add_sum_filter_not Squarefree (fun m : ℕ => (Real.log (p m):ℂ)*g m)
  rw [← split, add_sub_cancel_left]
  have wt (m : ℕ) (hm : m∈D) : ‖(Real.log (p m):ℂ)*g m‖≤Real.log B := by
    have he := (mem_filter.mp hm).1
    obtain ⟨pr,pd,_⟩ := marks _ he
    exact mark_norm_le (samples _ he).1 (samples _ he).2.1 pr pd (unit _ he)
  have logB := Real.log_nonneg (show 1≤(B:ℝ) by exact_mod_cast hB)
  calc
    _ ≤ ∑ m ∈ D, ‖(Real.log (p m):ℂ)*g m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ D, Real.log B := sum_le_sum wt
    _ = Real.log B*D.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (count.trans
      (add_le_add (mul_le_mul_of_nonneg_left tail (by positivity)) num)) logB

#print axioms squarefree_marked_packet

private lemma normalized_square_loss {B N z : ℕ} (hB : 1≤B) (hN : 0<N) (hz : 2≤z)
    (K : ℝ) (hk : Real.log B ≤ K*z) (critical : (B:ℝ)≤(N:ℝ)^2*Real.log z) :
    Real.log B*((B:ℝ)/N*(4*Real.log 4/((z:ℝ)*Real.log z)) + B.sqrt.sqrt)/Real.sqrt B ≤
      4*Real.log 4*K/Real.sqrt (Real.log z) + Real.log B/(B:ℝ)^((1:ℝ)/4) := by
  have bp : 0<(B:ℝ) := by exact_mod_cast hB
  have np : 0<(N:ℝ) := by exact_mod_cast hN
  have zp : (1:ℝ)<z := by exact_mod_cast (by omega : 1<z)
  have lp := Real.log_pos zp
  have logB := Real.log_nonneg (show (1:ℝ)≤B by exact_mod_cast hB)
  have root := Real.sqrt_pos.mpr bp
  have rl := Real.sqrt_pos.mpr lp
  have rbound : Real.sqrt B≤N*Real.sqrt (Real.log z) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by rwa [mul_pow, Real.sq_sqrt lp.le]⟩
  have ns (b : ℕ) : (b.sqrt:ℝ)≤Real.sqrt b := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.le_sqrt'.mp (le_refl b.sqrt)
  have fourth : (B.sqrt.sqrt:ℝ)≤(B:ℝ)^((1:ℝ)/4) := by
    refine (ns B.sqrt).trans ((Real.sqrt_le_sqrt (ns B)).trans_eq ?_)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul bp.le]; norm_num
  have cancelB : (B:ℝ)/Real.sqrt B=Real.sqrt B := (div_eq_iff root.ne').mpr (Real.mul_self_sqrt bp.le).symm
  have sql := Real.sq_sqrt lp.le
  have main :
      Real.log B*((B:ℝ)/N*(4*Real.log 4/((z:ℝ)*Real.log z)))/Real.sqrt B ≤
        4*Real.log 4*K/Real.sqrt (Real.log z) := calc
    _ = 4*Real.log 4*(Real.log B/(z:ℝ))*(Real.sqrt B/(N:ℝ))/(Real.log z) := by
      calc
        _ = 4*Real.log 4*(Real.log B/(z:ℝ))*(((B:ℝ)/Real.sqrt B)/(N:ℝ))/(Real.log z) := by ring
        _ = _ := by rw [cancelB]
    _ ≤ 4*Real.log 4*K*Real.sqrt (Real.log z)/(Real.log z) := by
      have h₁ := (div_le_iff₀ (by linarith : 0<(z:ℝ))).mpr hk
      have h₂ : Real.sqrt B/(N:ℝ)≤Real.sqrt (Real.log z) := (div_le_iff₀ np).mpr (by simpa [mul_comm] using rbound)
      have kpos : 0≤K := (div_nonneg logB (by linarith)).trans h₁
      gcongr
    _ = _ := by field_simp; rw [sql]
  have tail : Real.log B*(B.sqrt.sqrt:ℝ)/Real.sqrt B≤Real.log B/(B:ℝ)^((1:ℝ)/4) := calc
    _ ≤ Real.log B*(B:ℝ)^((1:ℝ)/4)/Real.sqrt B := by gcongr
    _ = _ := by
      have h : (B:ℝ)^((1:ℝ)/4)/Real.sqrt B=((B:ℝ)^((1:ℝ)/4))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub bp, ← Real.rpow_neg bp.le]; norm_num
      rw [mul_div_assoc, h, div_eq_mul_inv (Real.log B)]
  rw [mul_add, add_div]
  exact add_le_add main tail

/-- Arbitrary varying tests and prime selections lose o(sqrt B) when B≤N² log z
and the roughness cutoff grows at least proportionally to log B. -/
theorem critical_squarefree_packet_limit
    (B N z : ℕ → ℕ) (u : (i : ℕ) → ZMod (N i)) (E : ℕ → Finset ℕ)
    (p : ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℂ) (K : ℝ)
    (sizes : ∀ i, 1≤B i ∧ 0<N i ∧ 2≤z i ∧ Real.log (B i)≤K*z i ∧
      (B i:ℝ)≤(N i:ℝ)^2*Real.log (z i))
    (btop : Filter.Tendsto (fun i => (B i:ℝ)) Filter.atTop Filter.atTop)
    (ztop : Filter.Tendsto (fun i => (z i:ℝ)) Filter.atTop Filter.atTop)
    (hu : ∀ i, IsUnit (u i))
    (samples : ∀ i m, m∈E i → 0<m ∧ m≤B i ∧ (m:ZMod (N i))=u i)
    (rough : ∀ i m, m∈E i → ∀ q ∈ m.primeFactors, z i<q)
    (marks : ∀ i m, m∈E i → (p i m).Prime ∧ p i m∣m ∧ B i<(p i m)^2)
    (unit : ∀ i m, m∈E i → ‖g i m‖≤1) :
    Filter.Tendsto (fun i => ‖(∑ m ∈ E i, (Real.log (p i m):ℂ)*g i m) -
       ∑ m ∈ (E i).filter Squarefree, (Real.log (p i m):ℂ)*g i m‖ / Real.sqrt (B i))
        Filter.atTop (nhds 0) := by
  have upper (i : ℕ) := by
    obtain ⟨hb,hn,hz,hk,hc⟩ := sizes i
    exact (div_le_div_of_nonneg_right
      (squarefree_marked_packet _ _ _ hb hn hz _ (hu i) _ _ _ (samples i) (rough i) (marks i) (unit i))
      (Real.sqrt_nonneg (B i))).trans (normalized_square_loss hb hn hz K hk hc)
  have first : Filter.Tendsto (fun i => 4*Real.log 4*K/Real.sqrt (Real.log (z i)))
      Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ztop))
  have last : Filter.Tendsto (fun i => Real.log (B i)/(B i:ℝ)^((1:ℝ)/4)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero.comp btop
  apply squeeze_zero (fun i => by positivity) upper
  simpa only [add_zero] using first.add last

#print axioms critical_squarefree_packet_limit

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private lemma square_divisor_kernel {m : ℕ} (hm : 0<m) :
    ∃ h : ℕ, 0<h ∧ (∀ d : ℕ, d^2∣m ↔ d∣h) ∧ (Squarefree m ↔ h=1) := by
  obtain ⟨a,h,ap,hp,eq,sa⟩ := Nat.sq_mul_squarefree_of_pos hm
  have iff_dvd (d : ℕ) : d^2∣m ↔ d∣h := by
    constructor
    · intro dd
      have dp : d≠0 := by intro h0; subst d; simp at dd; omega
      have cmp := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 dp) hm.ne').mpr dd
      apply (Nat.factorization_le_iff_dvd dp hp.ne').mp
      intro q
      have hq := cmp q
      rw [← eq, Nat.factorization_mul (pow_ne_zero 2 hp.ne') ap.ne', Nat.factorization_pow,
        Nat.factorization_pow] at hq
      simp only [Finsupp.smul_apply, Finsupp.add_apply, nsmul_eq_mul] at hq
      have := sa.natFactorization_le_one q
      omega
    · intro dd
      exact (pow_dvd_pow_of_dvd dd 2).trans (eq ▸ dvd_mul_right (h^2) a)
  refine ⟨h,hp,iff_dvd,?_,?_⟩
  · intro sf
    have hh := sf h (by simpa only [← sq] using (iff_dvd h).mpr (dvd_refl h))
    exact Nat.isUnit_iff.mp hh
  · intro one; have am : a=m := by simpa [one] using eq
    exact am ▸ sa

private lemma square_indicator_sum {B m p : ℕ} (hm : 0<m) (mb : m≤B)
    (hp : p.Prime) (pd : p∣m) (large : B<p^2) :
    (∑ d ∈ Icc 1 B.sqrt.sqrt, (if d^2∣m then (μ d:ℂ) else 0)) =
      if Squarefree m then 1 else 0 := by
  obtain ⟨h,hh,cut,sf⟩ := square_divisor_kernel hm
  have indices : (Icc 1 B.sqrt.sqrt).filter (fun d => d^2∣m)=h.divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors, and_iff_left hh.ne']
    exact ⟨fun hd => (cut d).mp hd.2,fun dh => ⟨⟨Nat.pos_of_dvd_of_pos dh hh,
      square_divisor_cut hm mb hp pd large ((cut d).mpr dh)⟩,(cut d).mpr dh⟩⟩
  rw [← sum_filter,indices]
  simp only [sf]
  have H := congrArg (fun f : ArithmeticFunction ℤ => f h) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [coe_zeta_mul_apply,one_apply] at H
  split_ifs with H₁
  · rw [H₁]; simp
  · rw [ite_eq_right H₁] at H
    exact_mod_cast H

/-- Square-divisibility rows with the weight of the selected mark. -/
noncomputable def squareMarkRow (E : Finset ℕ) (p : ℕ → ℕ) (g : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ m ∈ E.filter (fun m => d^2∣m), (Real.log (p m):ℂ)*g m

private lemma square_count_expansion {B : ℕ} (E : Finset ℕ) (p : ℕ → ℕ) (g : ℕ → ℂ)
    (samples : ∀ m ∈ E, 0<m ∧ m≤B)
    (marks : ∀ m ∈ E, (p m).Prime ∧ p m∣m ∧ B<(p m)^2) :
    (∑ m ∈ E.filter Squarefree, (Real.log (p m):ℂ)*g m) =
      ∑ d ∈ Icc 1 B.sqrt.sqrt, (μ d:ℂ)*squareMarkRow E p g d := by
  classical
  unfold squareMarkRow
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  obtain ⟨hp,hd,large⟩ := marks m hm
  have ident := square_indicator_sum (samples _ hm).1 (samples _ hm).2 hp hd large
  calc
    _ = (if Squarefree m then (1:ℂ) else 0)*((Real.log (p m):ℂ)*g m) := by split_ifs <;> simp
    _ = _ := by
      rw [← ident,sum_mul]; apply sum_congr rfl
      intro d _; split_ifs <;> simp

/-- Truncating the exact squarefree projector at d≤K costs uniformly little even for
arbitrary selections of large marks. This bound does not require rough samples. -/
theorem truncated_squarefree_marked_packet (B N K : ℕ) (hB : 1≤B) (hN : 0<N) (hK : 0<K)
    (u : ZMod N) (hu : IsUnit u) (E : Finset ℕ) (p : ℕ → ℕ) (g : ℕ → ℂ)
    (samples : ∀ m ∈ E, 0<m ∧ m≤B ∧ (m:ZMod N)=u)
    (marks : ∀ m ∈ E, (p m).Prime ∧ p m∣m ∧ B<(p m)^2)
    (unit : ∀ m ∈ E, ‖g m‖≤1) :
    ‖(∑ m ∈ E.filter Squarefree, (Real.log (p m):ℂ)*g m) -
      ∑ d ∈ Icc 1 (min K B.sqrt.sqrt), (μ d:ℂ)*squareMarkRow E p g d‖ ≤
      Real.log B*((B:ℝ)/(N*K)+B.sqrt.sqrt) := by
  classical
  let H := B.sqrt.sqrt
  let f (d : ℕ) := (μ d:ℂ)*squareMarkRow E p g d
  have split : Icc 1 H = Icc 1 (min K H) ∪ Ioc K H := by ext d; simp; omega
  have disj : Disjoint (Icc 1 (min K H)) (Ioc K H) := by
    rw [disjoint_left]; intro d hd he
    have := mem_Icc.mp hd; have := mem_Ioc.mp he; omega
  rw [square_count_expansion E p g (fun m h => ⟨(samples m h).1,(samples m h).2.1⟩) marks]
  change ‖(∑ d ∈ Icc 1 H, f d) - ∑ d ∈ Icc 1 (min K H), f d‖≤_
  rw [split,sum_union disj,add_sub_cancel_left]
  have logB : 0≤Real.log B := Real.log_nonneg (by exact_mod_cast hB)
  have oneRow (d : ℕ) (hd : d∈Ioc K H) :
      ‖f d‖ ≤ Real.log B*((B:ℝ)/N*(1/(d:ℝ)^2)+1) := by
    let R := E.filter (fun m => d^2∣m)
    have dp : 0<d := lt_trans hK (mem_Ioc.mp hd).1
    have count : (R.card:ℝ)≤(B:ℝ)/N*(1/(d:ℝ)^2)+1 := by
      by_cases nonempty : R.Nonempty
      · obtain ⟨m,hm⟩ := nonempty
        obtain ⟨he,dd⟩ := mem_filter.mp hm
        have mc : m.Coprime N := (ZMod.isUnit_iff_coprime _ _).mp ((samples m he).2.2 ▸ hu)
        have bound := divisor_row_card B N (d^2) hN (pow_pos dp 2) (mc.of_dvd_left dd) u R (by
          intro k hk; obtain ⟨he,dd⟩ := mem_filter.mp hk
          exact ⟨(samples _ he).2.1,(samples _ he).2.2,dd⟩)
        push_cast at bound
        exact bound.trans_eq (by ring)
      · rw [not_nonempty_iff_eq_empty.mp nonempty]; simp; positivity
    have mob : ‖(μ d:ℂ)‖≤1 := by
      rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
    have wt (m : ℕ) (hm : m∈R) : ‖(Real.log (p m):ℂ)*g m‖≤Real.log B := by
      have he := (mem_filter.mp hm).1
      obtain ⟨pr,pd,_⟩ := marks _ he
      exact mark_norm_le (samples _ he).1 (samples _ he).2.1 pr pd (unit _ he)
    calc
      _ ≤ ‖squareMarkRow E p g d‖ := by
        dsimp only [f]; rw [norm_mul]; simpa using mul_le_mul_of_nonneg_right mob (norm_nonneg (squareMarkRow E p g d))
      _ ≤ ∑ m ∈ R, ‖(Real.log (p m):ℂ)*g m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ R, Real.log B := sum_le_sum wt
      _ = Real.log B*R.card := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left count logB
  have inv : (∑ d ∈ Ioc K H, 1/(d:ℝ)^2)≤1/(K:ℝ) := by
    by_cases kh : K≤H
    · simp only [one_div]
      exact (sum_Ioc_inv_sq_le_sub (α:=ℝ) hK.ne' kh).trans (sub_le_self _ (by positivity))
    · rw [Ioc_eq_empty (by omega),sum_empty]; positivity
  refine (norm_sum_le _ _).trans ((sum_le_sum oneRow).trans ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  apply mul_le_mul_of_nonneg_left _ logB
  have count : ((H-K:ℕ):ℝ)≤H := by exact_mod_cast Nat.sub_le H K
  exact add_le_add ((mul_le_mul_of_nonneg_left inv (by positivity : 0≤(B:ℝ)/N)).trans_eq (by ring)) count

#print axioms truncated_squarefree_marked_packet

/-- In the critical height range the signed two-class truncation error is power-saving
whenever K grows as a power and log B grows only logarithmically in the modulus. -/
theorem critical_squarefree_row_comparison (B N K : ℕ) (hB : 1≤B) (hN : 0<N) (hK : 0<K)
    (low : K^2≤B) (high : B≤N^2*K)
    (u : Bool → ZMod N) (hu : ∀ b, IsUnit (u b)) (E : Bool → Finset ℕ)
    (p : ℕ → ℕ) (g : ℕ → ℂ)
    (samples : ∀ b m, m∈E b → 0<m ∧ m≤B ∧ (m:ZMod N)=u b)
    (marks : ∀ b m, m∈E b → (p m).Prime ∧ p m∣m ∧ B<(p m)^2)
    (unit : ∀ b m, m∈E b → ‖g m‖≤1) :
    let sf := fun b => ∑ m ∈ (E b).filter Squarefree, (Real.log (p m):ℂ)*g m
    ‖(sf true-sf false) - ∑ d ∈ Icc 1 (min K B.sqrt.sqrt),
        (μ d:ℂ)*(squareMarkRow (E true) p g d-squareMarkRow (E false) p g d)‖ /
      Real.sqrt B ≤ 4*Real.log B/Real.sqrt K := by
  dsimp only
  let sf := fun b => ∑ m ∈ (E b).filter Squarefree, (Real.log (p m):ℂ)*g m
  let tr := fun b => ∑ d ∈ Icc 1 (min K B.sqrt.sqrt), (μ d:ℂ)*squareMarkRow (E b) p g d
  have err (b) : ‖sf b-tr b‖≤Real.log B*((B:ℝ)/(N*K)+B.sqrt.sqrt) :=
    truncated_squarefree_marked_packet B N K hB hN hK _ (hu b) _ _ _ (samples b) (marks b) (unit b)
  simp_rw [mul_sub, sum_sub_distrib]
  change ‖(sf true-sf false)-(tr true-tr false)‖/_≤_
  rw [show (sf true-sf false)-(tr true-tr false)=(sf true-tr true)-(sf false-tr false) by abel]
  have bp : 0<(B:ℝ) := by exact_mod_cast hB
  have np : 0<(N:ℝ) := by exact_mod_cast hN
  have kp : 0<(K:ℝ) := by exact_mod_cast hK
  have rb := Real.sqrt_pos.mpr bp
  have rk := Real.sqrt_pos.mpr kp
  have logB := Real.log_nonneg (show 1≤(B:ℝ) by exact_mod_cast hB)
  have bh : Real.sqrt B ≤ (N:ℝ)*Real.sqrt K := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt kp.le]; exact_mod_cast high
  have kh : (K:ℝ)≤Real.sqrt B := (Real.le_sqrt kp.le bp.le).mpr (by exact_mod_cast low)
  have ns (v : ℕ) : (v.sqrt:ℝ)≤Real.sqrt v := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast Nat.le_sqrt'.mp (le_refl v.sqrt))
  have hsmall : (B.sqrt.sqrt:ℝ)≤Real.sqrt (Real.sqrt B) := (ns _).trans (Real.sqrt_le_sqrt (ns _))
  have endpoint : (B.sqrt.sqrt:ℝ)*Real.sqrt K≤Real.sqrt B := calc
    _ ≤ Real.sqrt (Real.sqrt B)*Real.sqrt (Real.sqrt B) := by gcongr
    _ = _ := Real.mul_self_sqrt rb.le
  have density : (B:ℝ)/(N*K)*Real.sqrt K ≤ Real.sqrt B := by
    calc
      _ = Real.sqrt B*Real.sqrt B/((N:ℝ)*Real.sqrt K) := by
        rw [Real.mul_self_sqrt bp.le]; field_simp; rw [Real.sq_sqrt kp.le]
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left bh rb.le)
  have both := (norm_sub_le _ _).trans (add_le_add (err true) (err false))
  refine (div_le_div_of_nonneg_right both rb.le).trans ?_
  rw [div_le_div_iff₀ rb rk]
  calc
    _ = 2*Real.log B*((B:ℝ)/(N*K)*Real.sqrt K+(B.sqrt.sqrt:ℝ)*Real.sqrt K) := by ring
    _ ≤ 2*Real.log B*(Real.sqrt B+Real.sqrt B) := by gcongr
    _ = _ := by ring

#print axioms critical_squarefree_row_comparison

/-- A power bound for the comparison error at the square-divisor cutoff allowed by 12.50. -/
theorem critical_squarefree_cutoff_rate (N B : ℕ) (hN : 2≤N) (hB : 0<B)
    (high : B≤N^2*⌊(N:ℝ)^((1:ℝ)/200000)⌋₊) :
    4*Real.log B/Real.sqrt (⌊(N:ℝ)^((1:ℝ)/200000)⌋₊:ℕ) ≤
      20000000*(N:ℝ)^((-1:ℝ)/800000) := by
  let n := (N:ℝ)
  let K := ⌊n^((1:ℝ)/200000)⌋₊
  have n1 : 1≤n := by dsimp [n]; exact_mod_cast (by omega : 1≤N)
  have np : 0<n := by linarith
  have kp : 1≤K := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow n1 (by norm_num : 0≤(1:ℝ)/200000))
  have kr : (1:ℝ)≤K := by exact_mod_cast kp
  have dim : (K:ℝ)≤n := (Nat.floor_le (by positivity : 0≤n^((1:ℝ)/200000))).trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le n1 (by norm_num : (1:ℝ)/200000≤1))
  have density : n^((1:ℝ)/200000) ≤ 2*(K:ℝ) := by
    linarith [show n^((1:ℝ)/200000)<(K:ℝ)+1 from Nat.lt_floor_add_one _]
  have sk : n^((1:ℝ)/400000) ≤ 2*Real.sqrt K := calc
    _ = Real.sqrt (n^((1:ℝ)/200000)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul np.le]; norm_num
    _ ≤ Real.sqrt (2*(K:ℝ)) := Real.sqrt_le_sqrt density
    _ ≤ _ := Real.sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,Real.sq_sqrt (by positivity)]; nlinarith⟩
  have size : (B:ℝ)≤n^3 := calc
    _ ≤ n^2*K := by dsimp only [n,K]; exact_mod_cast high
    _ ≤ n^2*n := by gcongr
    _ = _ := by ring
  have logs := Real.log_le_log (by exact_mod_cast hB : 0<(B:ℝ)) size
  rw [Real.log_pow] at logs
  norm_num only [Nat.cast_ofNat] at logs
  have lg := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos np ((1:ℝ)/800000))
  rw [Real.log_rpow np] at lg
  have power : n^((1:ℝ)/800000) = n^((-1:ℝ)/800000)*n^((1:ℝ)/400000) := by
    rw [← Real.rpow_add np]; norm_num
  change 4*Real.log B/Real.sqrt K ≤ 20000000*n^((-1:ℝ)/800000)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
  calc
    _ ≤ 9600000*n^((1:ℝ)/800000) := by linarith
    _ = 9600000*n^((-1:ℝ)/800000)*n^((1:ℝ)/400000) := by rw [power]; ring
    _ ≤ 9600000*n^((-1:ℝ)/800000)*(2*Real.sqrt K) := by gcongr
    _ ≤ _ := by nlinarith [show 0≤n^((-1:ℝ)/800000)*Real.sqrt K by positivity]

#print axioms critical_squarefree_cutoff_rate

end HypothesisS
