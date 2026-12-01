module

public import SemiprimePacket

/-! Positive density of unit classes carrying semiprime mass at quadratic height. -/
public section
open Finset
namespace HypothesisS

/-- Subtract the two explicit Chebyshev estimates on a fourfold interval. -/
private lemma fourfold_prime_mass (x : ℕ) (large : 2^32≤x) :
    (x:ℝ)/2 ≤ ∑ p ∈ (Nat.primesLE (4*x)).filter (fun p => x<p), Real.log p := by
  have xp : (1:ℝ)≤x := by exact_mod_cast (by omega : 1≤x)
  let t := 4*(x:ℝ)
  have tp : 0<t := by dsimp [t]; linarith
  have t1 : 1≤t := by dsimp [t]; linarith
  have log2 : (1:ℝ)/2≤Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at this; linarith
  have l4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have fourth : 128≤t^((1:ℝ)/4) := calc
    (128:ℝ) = ((128:ℝ)^4)^((1:ℝ)/4) := by
      rw [← Real.rpow_natCast (128:ℝ) 4,← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by
      dsimp only [t]; exact_mod_cast (show 128^4≤4*x by norm_num at large ⊢; omega)) (by norm_num)
  have quarter := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos tp ((1:ℝ)/4))
  rw [Real.log_rpow tp] at quarter
  have roots : (Real.sqrt t*t^((1:ℝ)/4))*t^((1:ℝ)/4)=t := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add tp,← Real.rpow_add tp]; norm_num
  have loss : 16*(Real.sqrt t*t^((1:ℝ)/4))≤t/8 := by
    have := mul_le_mul_of_nonneg_left fourth (show 0≤Real.sqrt t*t^((1:ℝ)/4) by positivity)
    linarith
  have logs : Real.log (t+1)≤2*Real.log t := by
    have dim : t+1≤t*t := by dsimp [t]; nlinarith
    exact (Real.log_le_log (by positivity) dim).trans_eq (by rw [Real.log_mul tp.ne' tp.ne']; ring)
  have rt : 1≤Real.sqrt t := (Real.le_sqrt (by norm_num) tp.le).mpr (by simpa using t1)
  have lg := Real.log_nonneg t1
  have small : Real.log (t+1)+2*Real.sqrt t*Real.log t≤t/8 := calc
    _ ≤ 4*Real.sqrt t*Real.log t := by nlinarith [mul_le_mul_of_nonneg_right rt lg]
    _ ≤ 16*(Real.sqrt t*t^((1:ℝ)/4)) := by
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log t≤4*t^((1:ℝ)/4) by linarith) (Real.sqrt_nonneg t)]
    _ ≤ _ := loss
  have lo := Chebyshev.theta_ge (4*x)
  have hi := Chebyshev.theta_le_log4_mul_x (x:=(x:ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at lo hi
  push_cast at lo
  change t*Real.log 2-Real.log (t+1)-2*Real.sqrt t*Real.log t ≤ _ at lo
  rw [l4] at hi
  have split := (Nat.primesLE (4*x)).sum_filter_add_sum_filter_not (fun p => x<p) (fun p : ℕ => Real.log p)
  have eq : (Nat.primesLE (4*x)).filter (fun p => ¬x<p)=Nat.primesLE x := by
    ext p; simp only [mem_filter,Nat.mem_primesLE,not_lt]
    constructor
    · rintro ⟨⟨_,pr⟩,le⟩; exact ⟨le,pr⟩
    · rintro ⟨le,pr⟩; exact ⟨⟨by omega,pr⟩,le⟩
  rw [eq] at split
  dsimp [t] at small lo
  nlinarith [mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) x)]

private def blockPrimes (j N : ℕ) : Finset ℕ :=
  (Nat.primesLE (4^(j+1))).filter (fun q => 4^j<q ∧ q.Coprime N)

private lemma bad_log_mass (N : ℕ) (hn : 0<N) (F : Finset ℕ)
    (bad : ∀ p ∈ F, p.Prime ∧ ¬p.Coprime N) :
    (∑ p ∈ F, Real.log p)≤Real.log N := by
  have sub : F⊆N.primeFactors := by
    intro p hp; obtain ⟨pr,b⟩ := bad p hp
    exact Nat.mem_primeFactors.mpr ⟨pr,Classical.not_not.mp (fun nd => b (pr.coprime_iff_not_dvd.mpr nd)),hn.ne'⟩
  have dv : (∏ p ∈ F, p)∣N := (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd N)
  have pos : 0<∏ p ∈ F,p := prod_pos fun p hp => (bad p hp).1.pos
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (bad p hp).1.ne_zero),← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast Nat.le_of_dvd hn dv)

private lemma cofactor_block_lower (h j N : ℕ) (hh : 16≤h) (hj : h≤j) (jh : j<2*h)
    (hn : 0<N) (upper : N≤4^(4*h+4)) :
    1/(64*(h:ℝ))≤∑ q ∈ blockPrimes j N, 1/(q:ℝ) := by
  let x := 4^j
  let F := (Nat.primesLE (4*x)).filter (fun q => x<q)
  have hx : 2^32≤x := by
    change 4^16≤4^j; exact Nat.pow_le_pow_right (by decide) (by omega)
  have growth (i : ℕ) (hi : 16 ≤ i) : 32*(i+1)≤4^i := by
    induction i,hi using Nat.le_induction with
    | base => norm_num
    | succ i hi ih => rw [pow_succ]; omega
  have size : 32*(h+1)≤x := (growth h hh).trans (Nat.pow_le_pow_right (by decide) hj)
  have sizeR : 32*((h:ℝ)+1)≤x := by exact_mod_cast size
  have log4 : Real.log 4≤2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have logN := Real.log_le_log (by exact_mod_cast hn : 0<(N:ℝ)) (show (N:ℝ)≤(4:ℝ)^(4*h+4) by exact_mod_cast upper)
  rw [Real.log_pow] at logN
  have bad := bad_log_mass N hn (F.filter (fun q => ¬q.Coprime N)) (by
    intro p hp; exact ⟨Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
  have lgN : Real.log N≤(x:ℝ)/4 := by
    refine logN.trans ?_
    calc
      _ ≤ ((4*h+4:ℕ):ℝ)*2 := by gcongr
      _ ≤ _ := by push_cast; linarith
  have split := F.sum_filter_add_sum_filter_not (fun q => q.Coprime N) (fun q : ℕ => Real.log q)
  have full : (x:ℝ)/2≤∑ p ∈ F, Real.log p := fourfold_prime_mass x hx
  have clean : F.filter (fun q => q.Coprime N)=blockPrimes j N := by
    ext q; simp [F,x,blockPrimes,pow_succ,mul_comm (4:ℕ),and_assoc]
  rw [clean] at split
  have mass : (x:ℝ)/4≤∑ p ∈ blockPrimes j N, Real.log p := by linarith
  have pos : (0:ℝ)<x := by exact_mod_cast (by dsimp [x]; positivity : 0<x)
  have hp : (0:ℝ)<h := by exact_mod_cast (by omega : 0<h)
  have term (p : ℕ) (mem : p∈blockPrimes j N) : Real.log p ≤ 16*(h:ℝ)*x*(1/(p:ℝ)) := by
    have pr := Nat.prime_of_mem_primesLE (mem_filter.mp mem).1
    have cap := (Nat.mem_primesLE.mp (mem_filter.mp mem).1).1
    have pp : 0<(p:ℝ) := by exact_mod_cast pr.pos
    have logp := Real.log_le_log pp (show (p:ℝ)≤(4:ℝ)^(j+1) by exact_mod_cast cap)
    rw [Real.log_pow] at logp
    have mul : (p:ℝ)≤4*(x:ℝ) := by exact_mod_cast (cap.trans_eq (by dsimp [x]; rw [pow_succ,mul_comm]))
    have logbound : Real.log p≤4*h := calc
      _ ≤ ((j+1:ℕ):ℝ)*2 := logp.trans (by gcongr)
      _ ≤ _ := by exact_mod_cast (by omega : (j+1)*2≤4*h)
    rw [← div_eq_mul_one_div,_root_.le_div_iff₀ pp]
    nlinarith [mul_le_mul logbound mul (Nat.cast_nonneg (α:=ℝ) p) (by positivity : (0:ℝ)≤4*h)]
  have est := mass.trans (sum_le_sum term)
  rw [← mul_sum] at est
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [le_of_mul_le_mul_left (a:=(x:ℝ)) (show (x:ℝ)*(1/4)≤x*(16*h*(∑ q ∈ blockPrimes j N,1/(q:ℝ))) by linarith only [est]) pos]

/-- Prime cofactors in the interior sector that are coprime to the modulus. -/
def interiorPrimeCofactors (h N : ℕ) : Finset ℕ :=
  (Nat.primesLE (4^(2*h))).filter (fun q => 4^h<q ∧ q.Coprime N)

private lemma sector_mass_lower (h N : ℕ) (hh : 16≤h) (hn : 0<N) (upper : N≤4^(4*h+4)) :
    (1:ℝ)/64≤∑ q ∈ interiorPrimeCofactors h N, 1/(q:ℝ) := by
  classical
  let J := Ico h (2*h)
  have sub : (J.biUnion (fun j => blockPrimes j N))⊆interiorPrimeCofactors h N := by
    intro q hq; obtain ⟨j,hj,mem⟩ := mem_biUnion.mp hq
    obtain ⟨jl,ju⟩ := mem_Ico.mp hj
    obtain ⟨qp,lo,cop⟩ := mem_filter.mp mem
    obtain ⟨cap,prime⟩ := Nat.mem_primesLE.mp qp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨cap.trans (Nat.pow_le_pow_right (by decide) ju),prime⟩,
      (Nat.pow_le_pow_right (by decide) jl).trans_lt lo,cop⟩
  have dis : (J:Set ℕ).PairwiseDisjoint (fun j => blockPrimes j N) := by
    intro a _ b _ ne; apply disjoint_left.mpr; intro q qa qb
    have cap (j : ℕ) (hj : q∈blockPrimes j N) := (Nat.mem_primesLE.mp (mem_filter.mp hj).1).1
    have lo (j : ℕ) (hj : q∈blockPrimes j N) := (mem_filter.mp hj).2.1
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (lo b qb).not_ge ((cap a qa).trans (Nat.pow_le_pow_right (by decide) lt))
    · exact (lo a qa).not_ge ((cap b qb).trans (Nat.pow_le_pow_right (by decide) gt))
  calc
    _ = ∑ _j ∈ J, 1/(64*(h:ℝ)) := by
      have ct : J.card=h := by simp [J]; omega
      rw [sum_const,nsmul_eq_mul,ct]; field_simp [show (h:ℝ)≠0 by exact_mod_cast (by omega : h≠0)]
    _ ≤ ∑ j ∈ J, ∑ q ∈ blockPrimes j N, 1/(q:ℝ) := sum_le_sum fun j hj =>
      cofactor_block_lower h j N hh (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 hn upper
    _ = _ := (sum_biUnion dis).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => by positivity)

/-- Semiprimes on the critical product interval, classified by their smaller prime factor. -/
def interiorSemiprimes (h N : ℕ) : Finset ℕ :=
  (Ioc (N^2) (4*N^2)).filter (fun m => m.minFac ∈ interiorPrimeCofactors h N ∧ (m/m.minFac).Prime)

private lemma minFac_product {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (lt : q<p) :
    (q*p).minFac=q := by
  have le := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q p)
  have pr := Nat.minFac_prime (show q*p ≠ 1 by
    have := Nat.mul_le_mul hq.two_le hp.two_le; omega)
  rcases pr.dvd_mul.mp (Nat.minFac_dvd (q*p)) with left | right
  · exact (Nat.prime_dvd_prime_iff_eq pr hq).mp left
  · have := (Nat.prime_dvd_prime_iff_eq pr hp).mp right; omega

private lemma sector_row_lower (h N q : ℕ) (large : 2^32≤N) (cap : 4^(2*h)≤N)
    (hq : q∈interiorPrimeCofactors h N) :
    (N:ℝ)^2/4*(1/(q:ℝ)) ≤
      ∑ m ∈ (interiorSemiprimes h N).filter (fun m => m.minFac=q), Real.log (m/m.minFac : ℕ) := by
  obtain ⟨qp,_,_⟩ := mem_filter.mp hq
  obtain ⟨qc,qpr⟩ := Nat.mem_primesLE.mp qp
  have qn := qc.trans cap
  let x := N^2/q
  have nx : N≤x := (Nat.le_div_iff_mul_le qpr.pos).mpr (by simpa [sq] using Nat.mul_le_mul_left N qn)
  let P := (Nat.primesLE (4*x)).filter (fun p => x<p)
  have fac (p : ℕ) (mem : p∈P) : (q*p).minFac=q := minFac_product qpr
    (Nat.prime_of_mem_primesLE (mem_filter.mp mem).1) (qn.trans_lt (nx.trans_lt (mem_filter.mp mem).2))
  let E := (interiorSemiprimes h N).filter (fun m => m.minFac=q)
  have sub : P.image (fun p => q*p)⊆E := by
    intro m hm; obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨pb,pl⟩ := mem_filter.mp hp
    have lo : N^2<q*p := by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul qpr.pos).mp pl
    have up : q*p≤4*N^2 := calc
      _ ≤ q*(4*x) := Nat.mul_le_mul_left _ (Nat.mem_primesLE.mp pb).1
      _ = 4*(x*q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self _ _)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,up⟩,?_,?_⟩,fac p hp⟩
    · simpa only [fac p hp] using hq
    · simpa only [fac p hp,Nat.mul_div_cancel_left _ qpr.pos] using Nat.prime_of_mem_primesLE pb
  have mass := fourfold_prime_mass x (large.trans nx)
  have low : (N:ℝ)^2 ≤ 2*(x:ℝ)*q := by
    have lt := (Nat.div_lt_iff_lt_mul qpr.pos).mp (show N^2/q<x+1 by omega)
    have xpos : 0<x := by omega
    exact_mod_cast lt.le.trans (Nat.mul_le_mul_right q (by omega : x+1≤2*x))
  calc
    _ ≤ (x:ℝ)/2 := by
      rw [← div_eq_mul_one_div,div_le_iff₀ (show 0<(q:ℝ) by exact_mod_cast qpr.pos)]; linarith
    _ ≤ ∑ p ∈ P, Real.log p := mass
    _ = ∑ m ∈ P.image (fun p => q*p), Real.log (m/m.minFac : ℕ) := by
      rw [sum_image (fun p _ r _ eq => Nat.eq_of_mul_eq_mul_left qpr.pos eq)]
      apply sum_congr rfl; intro p hp; simp only [fac p hp,Nat.mul_div_cancel_left _ qpr.pos]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by
      intro m hm _; have pr := (mem_filter.mp (mem_filter.mp hm).1).2.2
      exact Real.log_nonneg (by exact_mod_cast pr.one_le))

private lemma interior_total_lower (h N : ℕ) (hh : 16≤h) (large : 2^32≤N)
    (cap : 4^(2*h)≤N) (upper : N≤4^(4*h+4)) :
    (N:ℝ)^2/256≤∑ m ∈ interiorSemiprimes h N, Real.log (m/m.minFac : ℕ) := by
  have mass := sector_mass_lower h N hh (by omega) upper
  calc
    _ = ((N:ℝ)^2/4)*(1/64) := by ring
    _ ≤ ((N:ℝ)^2/4)*∑ q ∈ interiorPrimeCofactors h N, 1/(q:ℝ) := by gcongr
    _ ≤ _ := by
      rw [mul_sum, ← sum_fiberwise_of_maps_to (s:=interiorSemiprimes h N)
        (t:=interiorPrimeCofactors h N) (g:=Nat.minFac) (fun m hm => (mem_filter.mp hm).2.1)
        (fun m => Real.log (m/m.minFac : ℕ))]
      exact sum_le_sum fun q hq => sector_row_lower h N q large cap hq

/-- The two adjacent product intervals are indexed by their upper-half flag. -/
def interiorSemiprimeHalf (h N : ℕ) (upper : Bool) : Finset ℕ :=
  (interiorSemiprimes h N).filter (fun m => if upper then 2*N^2<m else m≤2*N^2)

/-- Class mass normalized at the common upper endpoint of the two intervals. -/
noncomputable def interiorSemiprimeClassMass (h N : ℕ) (upper : Bool) (u : ℕ) : ℝ :=
  (N.totient:ℝ)/(2*(N:ℝ)^2) *
    ∑ m ∈ (interiorSemiprimeHalf h N upper).filter (fun m => m%N=u), Real.log (m/m.minFac : ℕ)

private lemma half_mem {h N m : ℕ} {b : Bool} (hm : m∈interiorSemiprimeHalf h N b) :
    m∈interiorSemiprimes h N := (mem_filter.mp hm).1

private lemma sample_unit {h N m : ℕ} (hn : 0<N) (cap : 4^(2*h)≤N)
    (hm : m∈interiorSemiprimes h N) : N.Coprime (m%N) := by
  obtain ⟨bounds,qmem,ppr⟩ := mem_filter.mp hm
  obtain ⟨qp,_,cop⟩ := mem_filter.mp qmem
  have qn := (Nat.mem_primesLE.mp qp).1.trans cap
  have fac := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have big : N<m/m.minFac := by
    by_contra! le
    have small := Nat.mul_le_mul qn le
    rw [fac,← sq] at small
    exact (mem_Ioc.mp bounds).1.not_ge small
  have pc := ppr.coprime_iff_not_dvd.mpr (fun d => big.not_ge (Nat.le_of_dvd hn d))
  apply Nat.Coprime.symm
  rw [ZMod.coprime_mod_iff_coprime]
  simpa only [fac] using cop.mul_left pc

private lemma class_mass_cap (h N u : ℕ) (b : Bool) (hn : 0<N) (hh : 16≤h)
    (expCap : 8*h≤Nat.log 2 N) (hu : N.Coprime u) : interiorSemiprimeClassMass h N b u≤16384 := by
  classical
  let T := Ico (2*h) (4*h)
  let E := (interiorSemiprimeHalf h N b).filter (fun m => m%N=u)
  let w (m : ℕ) : ℂ := (Real.log (m/m.minFac : ℕ) : ℝ)
  have norm (m : ℕ) (hm : m∈E) : ‖w m‖=Real.log (m/m.minFac : ℕ) := by
    have pr := (mem_filter.mp (half_mem (mem_filter.mp hm).1)).2.2
    dsimp [w]; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pr.one_le))]
  have bound := critical_semiprime_band_union (4*N^2) N hn (by nlinarith) le_rfl (u:ZMod N)
    ((ZMod.isUnit_iff_coprime _ _).mpr hu.symm) T E (by
      intro s hs; obtain ⟨lo,hi⟩ := mem_Ico.mp hs; omega) (fun m => m/m.minFac) Nat.minFac w
  have ub := bound (by
    intro m hm; obtain ⟨inHalf,eq⟩ := mem_filter.mp hm
    obtain ⟨interval,qmem,pr⟩ := mem_filter.mp (half_mem inHalf)
    obtain ⟨ml,mu⟩ := mem_Ioc.mp interval
    obtain ⟨qp,ql,_⟩ := mem_filter.mp qmem
    obtain ⟨qu,qPrime⟩ := Nat.mem_primesLE.mp qp
    have pow4 (d : ℕ) : 4^d=(2:ℕ)^(2*d) := by rw [pow_mul]; rfl
    rw [pow4] at ql qu
    let s := Nat.log 2 (m.minFac-1)
    have nz : m.minFac-1 ≠ 0 := by have := qPrime.two_le; omega
    have slo : 2*h≤s := (Nat.le_log_iff_pow_le (by decide) nz).mpr (by omega)
    have shi : s<4*h := (Nat.log_lt_iff_lt_pow (by decide) nz).mpr (by
      rw [show 4*h=2*(2*h) by omega]; omega)
    refine ⟨mu,by omega,?_,qPrime,⟨s,mem_Ico.mpr ⟨slo,shi⟩,?_,?_⟩,
      Nat.mul_div_cancel' (Nat.minFac_dvd m),pr,?_⟩
    · rw [← eq]; simp
    · have := Nat.pow_log_le_self 2 nz; dsimp [s]; omega
    · have := Nat.lt_pow_succ_log_self (by decide : 1<2) (m.minFac-1); dsimp [s]; omega
    · rw [norm m hm]; exact Real.log_le_log (by exact_mod_cast pr.pos)
        (by exact_mod_cast ((Nat.div_le_self m m.minFac).trans mu)))
  have hpos : 0<(h:ℝ) := by exact_mod_cast (by omega : 0<h)
  have cost : (∑ s ∈ T, (1/(s:ℝ)+1/((Nat.log 2 N:ℝ)-s)))≤4 := calc
    _ ≤ ∑ _s ∈ T, (1/(h:ℝ)+1/(h:ℝ)) := by
      apply sum_le_sum; intro s hs; obtain ⟨lo,hi⟩ := mem_Ico.mp hs
      apply add_le_add
      · exact one_div_le_one_div_of_le hpos (by exact_mod_cast (by omega : h≤s))
      · apply one_div_le_one_div_of_le hpos
        apply le_sub_iff_add_le.mpr; exact_mod_cast (by omega : h+s≤Nat.log 2 N)
    _ = _ := by
      have ct : T.card=2*h := by simp [T]; omega
      rw [sum_const,nsmul_eq_mul,ct]; push_cast; field_simp; ring
  have mass : (∑ m ∈ E, ‖w m‖)=∑ m ∈ E, Real.log (m/m.minFac : ℕ) := sum_congr rfl norm
  rw [mass] at ub
  have sqrt : Real.sqrt (4*(N:ℝ)^2)=2*N := by
    rw [show (4*(N:ℝ)^2)=(2*N)^2 by ring, Real.sqrt_sq (by positivity)]
  push_cast at ub; rw [sqrt] at ub
  change (N.totient:ℝ)/(2*(N:ℝ)^2)*(∑ m ∈ E, Real.log (m/m.minFac : ℕ))≤_
  calc
    _ = (N.totient:ℝ)/N*(∑ m ∈ E, Real.log (m/m.minFac : ℕ))/(2*N) := by ring
    _ ≤ _ := ub.trans (by linarith only [cost])

/-- A fixed positive fraction of unit classes have positive normalized semiprime mass
on the same one of the two critical product intervals, for every sufficiently large modulus. -/
theorem critical_semiprime_positive_density (N : ℕ) (large : 4^64≤N) :
    let h := Nat.log 4 N / 4
    ∃ b : Bool, N.totient ≤ 33554432 *
      (((range N).filter (fun u => N.Coprime u)).filter
        (fun u => (1:ℝ)/2048 ≤ interiorSemiprimeClassMass h N b u)).card := by
  classical
  let h := Nat.log 4 N / 4
  change ∃ b : Bool, _ ≤ 33554432 * (((range N).filter _).filter
    (fun u => (1:ℝ)/2048 ≤ interiorSemiprimeClassMass h N b u)).card
  have hn : 0<N := by omega
  have loglow := (Nat.le_log_iff_pow_le (by decide : 1<4) hn.ne').mpr large
  have hh : 16≤h := by dsimp [h]; omega
  have lcap : 4^(4*h)≤N := (Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega)).trans
    (Nat.pow_log_le_self 4 hn.ne')
  have cap : 4^(2*h)≤N := (Nat.pow_le_pow_right (by decide) (by omega)).trans lcap
  have upper : N≤4^(4*h+4) := (Nat.lt_pow_succ_log_self (by decide : 1<4) N).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega))
  have expCap : 8*h≤Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) hn.ne').mpr (by
    rw [show 8*h=2*(4*h) by omega,pow_mul]; exact lcap)
  let weight (m : ℕ) := Real.log (m/m.minFac : ℕ)
  have total := interior_total_lower h N hh (by omega) cap upper
  have split := (interiorSemiprimes h N).sum_filter_add_sum_filter_not (fun m => m≤2*N^2) weight
  have halves : (∑ m ∈ interiorSemiprimeHalf h N false, weight m)+(∑ m ∈ interiorSemiprimeHalf h N true, weight m)=
      ∑ m ∈ interiorSemiprimes h N, weight m := by simpa [interiorSemiprimeHalf,not_le] using split
  obtain ⟨b,hb⟩ : ∃ b : Bool, (N:ℝ)^2/512≤∑ m ∈ interiorSemiprimeHalf h N b, weight m := by
    change _ ≤ ∑ m ∈ interiorSemiprimes h N, weight m at total
    by_cases first : (N:ℝ)^2/512≤∑ m ∈ interiorSemiprimeHalf h N false, weight m
    · exact ⟨false,first⟩
    · exact ⟨true,by linarith only [total,halves,first]⟩
  let U := (range N).filter (fun u => N.Coprime u)
  have ct : U.card=N.totient := rfl
  let M := interiorSemiprimeClassMass h N b
  let G := U.filter (fun u => (1:ℝ)/2048≤M u)
  have eq : ∑ u ∈ U,M u = (N.totient:ℝ)/(2*(N:ℝ)^2)*(∑ m ∈ interiorSemiprimeHalf h N b, weight m) := by
    dsimp only [M,interiorSemiprimeClassMass,weight]; rw [← mul_sum]
    congr 1; apply sum_fiberwise_of_maps_to
    intro m hm; exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn), sample_unit hn cap (half_mem hm)⟩
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have avg : (N.totient:ℝ)/1024≤∑ u ∈ U,M u := by
    rw [eq]
    calc
      _ = (N.totient:ℝ)/(2*(N:ℝ)^2)*((N:ℝ)^2/512) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have budget : (∑ u ∈ U,M u)≤(N.totient:ℝ)/2048+(G.card:ℝ)*16384 := calc
    _ ≤ ∑ u ∈ U, ((1:ℝ)/2048+if u∈G then 16384 else 0) := by
      apply sum_le_sum; intro u hu
      by_cases good : u∈G
      · rw [ite_eq_left (t:=(16384:ℝ)) (e:=0) good]; have lim := class_mass_cap h N u b hn hh expCap (mem_filter.mp hu).2
        dsimp only [M]; linarith
      · rw [ite_eq_right (t:=(16384:ℝ)) (e:=0) good,add_zero]; exact le_of_lt (lt_of_not_ge (fun ge => good (mem_filter.mpr ⟨hu,ge⟩)))
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
      simp only [sum_const,nsmul_eq_mul,ct]; ring
  refine ⟨b,?_⟩
  change N.totient≤33554432*G.card
  exact_mod_cast (show (N.totient:ℝ)≤33554432*(G.card:ℝ) by linarith only [avg,budget])

#print axioms critical_semiprime_positive_density

end HypothesisS
