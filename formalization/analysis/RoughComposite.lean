module

public import PrimeProduct
public import CutSieve

/-! A positive rough-composite complement for the prime mark in a critical packet. -/
public section
open Finset ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction.Moebius
namespace HypothesisS

private lemma cut_log_prefix {N : ℕ} (hn : 0<N) (A B q D P X : ℕ) (bx : B≤X) (xp : 0<X)
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    let S := P.divisors.filter (fun d => d≤D)
    let row (z : ZMod N) (d : ℕ) := ∑ n ∈ (classFactors A B q z).filter (fun n => d∣n),Real.log n
    |(∑ d ∈ S,(μ d:ℝ)*row u d)-(∑ d ∈ S,(μ d:ℝ)*row v d)| ≤ 2*D*Real.log X := by
  intro S row
  have logX := Real.log_nonneg (show 1≤(X:ℝ) by exact_mod_cast xp)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ S,2*Real.log X := by
      apply sum_le_sum; intro d hd
      have dp := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
      rw [← mul_sub,abs_mul]
      have r : |row u d-row v d|≤2*Real.log X := by
        by_cases cap : d≤B
        · refine (marked_divisor_log hn A B q d dp cap u v hu hv).trans ?_
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast dp.trans_le cap) (by exact_mod_cast bx)) (by norm_num)
        · have empty (z : ZMod N) : (classFactors A B q z).filter (fun n => d∣n)=∅ := by
            apply eq_empty_iff_forall_notMem.mpr; intro n hh
            obtain ⟨hn,dv⟩ := mem_filter.mp hh
            have lim := mem_Ioc.mp (mem_filter.mp hn).1
            exact cap ((Nat.le_of_dvd ((Nat.zero_le _).trans_lt lim.1) dv).trans (lim.2.trans (Nat.div_le_self B q)))
          simp only [row,empty,sum_empty,sub_self,abs_zero]; positivity
      simpa using mul_le_mul (show |(μ d:ℝ)|≤1 by exact_mod_cast abs_moebius_le_one (n:=d)) r (abs_nonneg _) zero_le_one
    _ ≤ _ := by
      have sub : S⊆Icc 1 D := fun d hd => mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
      have ct : S.card≤D := by simpa using card_le_card sub
      simp only [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤D by exact_mod_cast ct) (by positivity : 0≤2*Real.log X)).trans_eq (by ring)


/-- Prime mark plus the positive logarithmic weight on its rough composite complement. -/
@[expose] noncomputable def compositeComplement (H y n : ℕ) : ℝ :=
  if H<n then ordinaryMark n+
    (if ¬n.Prime ∧ (∀ p ∈ Nat.primesLE y, ¬p∣n) then Real.log n else 0) else 0

private lemma complement_value (H y n : ℕ) (yh : y≤H) (cut : H<n) :
    compositeComplement H y n = if ∀ p ∈ Nat.primesLE y, ¬p∣n then Real.log n else 0 := by
  by_cases pr : n.Prime
  · have clean : ∀ p ∈ Nat.primesLE y, ¬p∣n := by
      intro p hp dv; obtain ⟨le,pp⟩ := Nat.mem_primesLE.mp hp
      have eq := (Nat.prime_dvd_prime_iff_eq pp pr).mp dv; omega
    rw [ite_eq_left clean]; simp [compositeComplement,ordinaryMark,pr,cut]
  · simp [compositeComplement,ordinaryMark,pr,cut]

private lemma rough_row {N : ℕ} (hn : 0<N) (A B q D k r X : ℕ)
    (hk : 0<k) (level : 2^(k*r)≤D) (xp : 0<X) (bx : B≤X)
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    let F := Nat.primesLE (2^k)
    let E (z : ZMod N) := classFactors A B q z
    let clean (z : ZMod N) := ∑ n ∈ (E z).filter (fun n => ∀ p ∈ F, ¬p∣n),Real.log n
    |clean u-clean v|≤Real.log X*(4*((B/q:ℕ):ℝ)/N*((k:ℝ)^16/(2:ℝ)^r)+4*D*(2^k:ℕ)) := by
  classical
  intro F E clean
  let S := (sieveProduct F).divisors.filter (fun d => d≤D)
  let model (z : ZMod N) := ∑ d ∈ S,(μ d:ℝ)*∑ n ∈ (E z).filter (fun n => d∣n),Real.log n
  let err := Real.log X*(((B/q:ℕ):ℝ)/N*(2*(k:ℝ)^16/(2:ℝ)^r)+D*(2^k:ℕ))
  have lg := Real.log_nonneg (show 1≤(X:ℝ) by exact_mod_cast xp)
  have side (z : ZMod N) (hz : IsUnit z) : |clean z-model z|≤err := by
    by_cases ne : (E z).Nonempty
    · obtain ⟨a,ha⟩ := ne
      have au := (mem_filter.mp ha).2
      have qu := isUnit_of_mul_isUnit_left (show IsUnit ((q:ZMod N)*a) from au ▸ hz)
      have un := isUnit_of_mul_isUnit_right (show IsUnit ((q:ZMod N)*a) from au ▸ hz)
      have raw := dyadic_weighted_sieve_rows (B/q) N D k r X hn hk xp level F
        (fun p hp => ⟨(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hp).1⟩) a un (E z)
        (fun n hh => ⟨(mem_Ioc.mp (mem_filter.mp hh).1).2,qu.mul_left_cancel ((mem_filter.mp hh).2.trans au.symm)⟩)
        (fun n => (Real.log n:ℂ)) (by
          intro n hh; have np := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hh).1).1
          rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast np))]
          have lim := (mem_Ioc.mp (mem_filter.mp hh).1).2.trans ((Nat.div_le_self B q).trans bx)
          exact Real.log_le_log (by exact_mod_cast np) (by exact_mod_cast lim))
      have conv : ‖((clean z-model z:ℝ):ℂ)‖≤err := by
        dsimp only [model,clean,S]; push_cast only [Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]; exact raw
      simpa only [Complex.norm_real,Real.norm_eq_abs] using conv
    · have eq := not_nonempty_iff_eq_empty.mp ne
      simp [clean,model,eq,err]; positivity
  have mid := cut_log_prefix hn A B q D (sieveProduct F) X bx xp u v hu hv
  have triangle := abs_sub_le (clean u) (model u) (clean v)
  have link := abs_sub_le (model u) (model v) (clean v)
  have d1 : (D:ℝ)≤D*(2^k:ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right D (Nat.two_pow_pos k)
  have cost := mul_le_mul_of_nonneg_right d1 lg
  have sv := side v hv; rw [abs_sub_comm] at sv
  change |model u-model v|≤_ at mid
  calc
    _ ≤ err+(2*D*Real.log X+err) := triangle.trans (add_le_add (side u hu) (link.trans (add_le_add mid sv)))
    _ ≤ err+(2*(D*(2^k:ℕ)*Real.log X)+err) := by linarith only [cost]
    _ = _ := by dsimp only [err]; ring

private lemma height_pow (N : ℕ) : 4*N^2≤2^(2*Nat.log 2 N+4) := calc
  _ ≤ 4*(2^(Nat.log 2 N+1))^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le 2)
  _ = _ := by rw [← pow_mul,show 2*Nat.log 2 N+4=(Nat.log 2 N+1)*2+2 by omega,pow_add]; ring

private lemma height_log (N : ℕ) (hn : 0<N) (lp : 0<Nat.log 2 N) :
    Real.log ((4*N^2:ℕ):ℝ)≤6*Nat.log 2 N := by
  let L := Nat.log 2 N
  have xp : 0<4*N^2 := by positivity
  have lg := Real.log_le_log (by exact_mod_cast xp : 0<((4*N^2:ℕ):ℝ))
    (show ((4*N^2:ℕ):ℝ)≤(2:ℝ)^(2*L+4) by exact_mod_cast height_pow N)
  rw [Real.log_pow] at lg
  have l2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  change _≤6*(L:ℝ)
  refine lg.trans ((mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg _)).trans ?_)
  push_cast; linarith [show 1≤(L:ℝ) by exact_mod_cast lp]

private lemma harmonic_dyadic (s : ℕ) :
    (∑ q ∈ Icc (1:ℕ) (2^s),1/(q:ℝ))≤s+1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have join : Icc (1:ℕ) (2^(s+1)) = Icc (1:ℕ) (2^s) ∪ Ioc (2^s:ℕ) (2^(s+1)) := by
      ext q; simp only [mem_Icc,mem_union,mem_Ioc,pow_succ]; have := Nat.two_pow_pos s; omega
    have dis : Disjoint (Icc (1:ℕ) (2^s)) (Ioc (2^s:ℕ) (2^(s+1))) := by
      rw [disjoint_left]; intro q h l; exact (mem_Ioc.mp l).1.not_ge (mem_Icc.mp h).2
    have step : (∑ q ∈ Ioc (2^s:ℕ) (2^(s+1)),1/(q:ℝ))≤1 := calc
      _ ≤ ∑ _q ∈ Ioc (2^s:ℕ) (2^(s+1)),1/((2^s:ℕ):ℝ) := by
        apply sum_le_sum; intro q h; apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact_mod_cast (mem_Ioc.mp h).1.le
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,pow_succ]
        rw [show 2^s*2-2^s=2^s by omega]; field_simp
    rw [join,sum_union dis]; push_cast; linarith


private lemma singleton_energy {N : ℕ} (hn : 0<N) (B X H q D k r : ℕ) (hk : 0<k)
    (level : 2^(k*r)≤D) (xp : 0<X) (bx : B≤X) (qp : 0<q) (yh : 2^k≤H)
    (W : ℝ) (w1 : 1≤W) (edge : 2*W≤(B+1:ℕ) ∧ ((B+1:ℕ):ℝ)≤3*W)
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) (g h : ℝ → ℂ) (hh : MemLp h 2 volume)
    (primitive : ∀ a b, a≤b → g b-g a=∫ x in a..b,h x) (support : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖h x‖^2)≤1) :
    let f := compositeComplement H (2^k)
    ‖testedCofactorSum B W {q} u g f-testedCofactorSum B W {q} v g f‖≤
      2*(Real.log X*(4*(X:ℝ)/N*((k:ℝ)^16/(2:ℝ)^r)*(1/(q:ℝ))+4*D*(2^k:ℕ))) := by
  intro f
  have lg := Real.log_nonneg (show 1≤(X:ℝ) by exact_mod_cast xp)
  apply cofactor_energy_of_prefix B W w1 edge _ (by simpa using qp) u v f _ (by positivity) _ g h hh primitive support unit
  intro j jb
  let F := Nat.primesLE (2^k)
  let E (z : ZMod N) := classFactors (max 0 (H*q)) j q z
  have row (z : ZMod N) : cofactorClassSum 0 j {q} z f=
      ∑ n ∈ (E z).filter (fun n => ∀ p ∈ F, ¬p∣n), Real.log n := by
    dsimp only [cofactorClassSum]; rw [sum_singleton,sum_filter]
    dsimp only [E]; rw [← classFactors_above_cutoff 0 j q H qp z,sum_filter]
    apply sum_congr rfl; intro n _
    by_cases cut : H<n
    · rw [ite_eq_left cut]; exact complement_value H _ n yh cut
    · simp only [f,compositeComplement,ite_eq_right cut]
  rw [row,row]
  have raw := rough_row hn (max 0 (H*q)) j q D k r X hk level xp (jb.trans bx) u v hu hv
  have divcap : ((j/q:ℕ):ℝ)≤(X:ℝ)/q := (le_div_iff₀ (by exact_mod_cast qp : 0<(q:ℝ))).mpr
    (by exact_mod_cast (Nat.div_mul_le_self j q).trans (jb.trans bx))
  refine raw.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) lg)
  calc
    _ ≤ 4*((X:ℝ)/q)/N*((k:ℝ)^16/(2:ℝ)^r) := by gcongr
    _ = _ := by ring

private lemma rough_level (L : ℕ) :
    let J := Nat.log 2 L+1
    64≤J → 0<L ∧ 64000032*J≤L/(16000000*J) := by
  intro J big
  have lp : 0<L := by
    by_contra! e; have eq := Nat.eq_zero_of_le_zero e
    dsimp only [J] at big; simp [eq] at big
  have grow (j : ℕ) (h : 63≤j) : (64000032*16000000)*(j+1)^2≤2^j := by
    induction j,h using Nat.le_induction with
    | base => norm_num
    | succ j h ih =>
      rw [pow_succ (2:ℕ) j]; have step : (j+1+1)^2≤2*(j+1)^2 := by nlinarith [Nat.mul_le_mul h h]
      nlinarith only [ih,step]
  refine ⟨lp,(Nat.le_div_iff_mul_le (by dsimp [J]; positivity)).mpr ?_⟩
  calc
    _ = (64000032*16000000)*J^2 := by ring
    _ ≤ 2^(Nat.log 2 L) := grow _ (by dsimp only [J] at big; omega)
    _ ≤ _ := Nat.pow_log_le_self 2 lp.ne'

set_option exponentiation.threshold 100000 in
private lemma critical_budget (N H : ℕ) (hn : 0<N) (W : ℝ) (low : (N:ℝ)^2≤2*W)
    (mark : ⌊(N:ℝ)^((1:ℝ)/100000)*Real.sqrt W⌋₊≤H) :
    let L := Nat.log 2 N
    let J := Nat.log 2 L+1
    let k := L/(16000000*J)
    let r := 40*J
    let D := 2^(k*r)
    64≤J → 0<L ∧ 0<k ∧ N*((D*2^k)*L^20)≤H := by
  intro L J k r D big
  obtain ⟨lp,large⟩ := rough_level L big
  change 64000032*J≤k at large
  have hk : 0<k := by omega
  have budget : 16000000*J≤L := by
    have pos : 0<16000000*J := by dsimp [J]; positivity
    exact (by simpa using (Nat.le_div_iff_mul_le pos).mp hk)
  refine ⟨lp,hk,?_⟩
  have kcap := Nat.div_mul_le_self L (16000000*J)
  change k*(16000000*J)≤L at kcap
  have ex1 : (k*(r+1))*200000≤L := calc
    _ ≤ k*(80*J)*200000 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp [r]; omega))
    _ = k*(16000000*J) := by ring
    _ ≤ _ := kcap
  have expCap : (1+k*(r+1)+20*J)*100000≤L := by nlinarith only [ex1,budget,big]
  have lc : L≤2^J := (Nat.lt_pow_succ_log_self (by decide : 1<2) L).le
  have bound : (2*((D*2^k)*L^20))^100000≤N := calc
    _ ≤ (2*((D*2^k)*(2^J)^20))^100000 := by gcongr
    _ = 2^((1+k*(r+1)+20*J)*100000) := by
      dsimp only [D]
      have exp : 1+k*(r+1)+20*J=1+(k*r+k+J*20) := by ring
      rw [exp,pow_mul (2:ℕ) (1+(k*r+k+J*20)) 100000,pow_add (2:ℕ) 1,
        pow_add (2:ℕ) (k*r+k),pow_add (2:ℕ) (k*r),pow_mul (2:ℕ) J 20,pow_one]
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) expCap
    _ ≤ N := Nat.pow_log_le_self 2 hn.ne'
  let A := (D*2^k)*L^20
  have root : 2*(A:ℝ)≤(N:ℝ)^((1:ℝ)/100000) := calc
    _ = ((2*(A:ℝ))^100000)^((1:ℝ)/100000) := by
      rw [← Real.rpow_natCast (2*(A:ℝ)) 100000,← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast bound) (by norm_num)
  have wp : 0≤W := by nlinarith [sq_nonneg (N:ℝ)]
  have wr : (N:ℝ)/2≤Real.sqrt W := (Real.le_sqrt (by positivity) wp).mpr (by nlinarith [sq_nonneg (N:ℝ)])
  change N*A≤H
  exact (Nat.le_floor (by push_cast; nlinarith only [mul_le_mul root wr (by positivity) (by positivity)])).trans mark


/-- The prime mark is the negative of a positive rough-composite count up to
a summable discrepancy, even with independent test functions and classes for each q. -/
theorem critical_composite_complement (N H : ℕ) (hn : 0<N) (W : ℝ)
    (low : (N:ℝ)^2≤2*W) (high : 2*W≤4*(N:ℝ)^2+1)
    (mark : ⌊(N:ℝ)^((1:ℝ)/100000)*Real.sqrt W⌋₊≤H)
    (Q : Finset ℕ) (sector : Q⊆Icc 1 (4*N^2/(H+1)))
    (u v : ℕ → ZMod N) (hu : ∀ q ∈ Q, IsUnit (u q)) (hv : ∀ q ∈ Q, IsUnit (v q))
    (g h : ℕ → ℝ → ℂ) (hh : ∀ q ∈ Q, MemLp (h q) 2 volume)
    (primitive : ∀ q ∈ Q, ∀ a b, a≤b → g q b-g q a=∫ x in a..b,h q x)
    (support : ∀ q ∈ Q, ∀ x, 2≤x → g q x=0) (unit : ∀ q ∈ Q, (∫ x, ‖h q x‖^2)≤1) :
    let L := Nat.log 2 N
    let J := Nat.log 2 L+1
    let k := L/(16000000*J)
    let B := ⌈2*W⌉₊-1
    let f := compositeComplement H (2^k)
    64≤J → (∑ q ∈ Q, ‖testedCofactorSum B W {q} (u q) (g q) f-
      testedCofactorSum B W {q} (v q) (g q) f‖)/N ≤ 1024/(L:ℝ)^19 := by
  intro L J k B f big
  let X := 4*N^2
  let r := 40*J
  let D := 2^(k*r)
  let y := 2^k
  have ⟨lp,hk,budget⟩ := critical_budget N H hn W low mark big
  change N*((D*y)*L^20)≤H at budget
  have lr : 1≤(L:ℝ) := by exact_mod_cast lp
  have lpos : 0<(L:ℝ) := by exact_mod_cast lp
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have yp : 0<y := Nat.two_pow_pos _
  have dp : 0<D := Nat.two_pow_pos _
  have yh : y≤H := (calc
    y ≤ D*y := Nat.le_mul_of_pos_left _ dp
    _ ≤ D*y*L^20 := Nat.le_mul_of_pos_right _ (pow_pos lp _)
    _ ≤ _ := Nat.le_mul_of_pos_left _ hn).trans budget
  have n2 : 2≤N := (show 2^1≤2^L from Nat.pow_le_pow_right (by decide) lp).trans (Nat.pow_log_le_self 2 hn.ne')
  have w1 : 1≤W := by nlinarith [show (2:ℝ)≤N by exact_mod_cast n2]
  have wp : 0<2*W := by linarith
  have edge : 2*W≤(B+1:ℕ) ∧ ((B+1:ℕ):ℝ)≤3*W := by
    have adj : B+1=⌈2*W⌉₊ := by dsimp only [B]; have := Nat.ceil_pos.mpr wp; omega
    rw [adj]; exact ⟨Nat.le_ceil _,by linarith [(Nat.ceil_lt_add_one wp.le).le]⟩
  have bc : B≤X := by
    have cc : ⌈2*W⌉₊≤4*N^2+1 := Nat.ceil_le.mpr (by push_cast; exact high)
    dsimp only [B,X]; omega
  have xp : 0<X := by dsimp [X]; positivity
  have large := height_pow N
  have logX : Real.log X≤6*L := height_log N hn lp
  have harm : (∑ q ∈ Q,1/(q:ℝ)) ≤ 7*L := calc
    _ ≤ ∑ q ∈ Icc (1:ℕ) (2^(2*L+4)),1/(q:ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro q hq; obtain ⟨pos,le⟩ := mem_Icc.mp (sector hq)
      exact mem_Icc.mpr ⟨pos,le.trans ((Nat.div_le_self X (H+1)).trans large)⟩
    _ ≤ ((2*L+4:ℕ):ℝ)+1 := harmonic_dyadic _
    _ ≤ _ := by push_cast; linarith
  have card : Q.card≤X/(H+1) := (card_le_card sector).trans (by simp [X])
  have qcap : Q.card*(D*y)*L^20≤4*N := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = Q.card*(N*((D*y)*L^20)) := by ring
      _ ≤ Q.card*(H+1) := Nat.mul_le_mul_left _ (budget.trans (Nat.le_succ _))
      _ ≤ X := (Nat.le_div_iff_mul_le (Nat.succ_pos H)).mp card
      _ = _ := by dsimp only [X]; ring
  have endpoint : (Q.card:ℝ)*D*y≤4*N/(L:ℝ)^20 := (le_div_iff₀ (pow_pos lpos _)).mpr
    (by simpa only [mul_assoc] using (show (Q.card:ℝ)*(D*y)*L^20≤4*N by exact_mod_cast qcap))
  have density : (k:ℝ)^16/(2:ℝ)^r≤1/(L:ℝ)^24 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have kl : k≤L := Nat.div_le_self _ _
    have lc : (L:ℝ)≤(2:ℝ)^J := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) L).le
    calc
      _ ≤ (L:ℝ)^16*L^24 := by gcongr
      _ = (L:ℝ)^40 := by ring
      _ ≤ ((2:ℝ)^J)^40 := by gcongr
      _ = _ := by rw [← pow_mul]; simp [r,mul_comm]
  let C := 4*(X:ℝ)/N*((k:ℝ)^16/(2:ℝ)^r)
  have est := sum_le_sum (fun q hq => singleton_energy hn B X H q D k r hk le_rfl xp bc
    (mem_Icc.mp (sector hq)).1 yh W w1 edge (u q) (v q) (hu q hq) (hv q hq)
    (g q) (h q) (hh q hq) (primitive q hq) (support q hq) (unit q hq))
  have raw : (∑ q ∈ Q, ‖testedCofactorSum B W {q} (u q) (g q) f-testedCofactorSum B W {q} (v q) (g q) f‖) ≤
      2*Real.log X*(C*(∑ q ∈ Q,1/(q:ℝ))+4*((Q.card:ℝ)*D*y)) := by
    refine est.trans_eq ?_
    simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    dsimp only [C,y]; ring
  have cc : C≤16*N/(L:ℝ)^24 := calc
    _ ≤ 4*(X:ℝ)/N*(1/(L:ℝ)^24) := mul_le_mul_of_nonneg_left density (by positivity)
    _ = _ := by dsimp only [X]; push_cast; field_simp; ring
  have gx := mul_le_mul cc harm (sum_nonneg (by intros; positivity)) (by positivity)
  have body := add_le_add gx (mul_le_mul_of_nonneg_left endpoint (show (0:ℝ)≤4 by norm_num))
  have lognonneg := Real.log_nonneg (show 1≤(X:ℝ) by exact_mod_cast xp)
  apply (div_le_iff₀ nr).mpr
  refine raw.trans ((mul_le_mul (mul_le_mul_of_nonneg_left logX (by norm_num : (0:ℝ)≤2)) body
    (by dsimp only [C]; positivity) (by positivity)).trans ?_)
  -- The harmonic loss has three spare powers of L. Since J ≥ 64, L ≥ 2.
  have two : 2≤L := by
    by_contra! bad; have lx : L=1 := by omega
    dsimp only [J] at big; simp [lx] at big
  have eight : (8:ℝ)≤(L:ℝ)^3 := by exact_mod_cast (Nat.pow_le_pow_left two 3)
  field_simp
  linarith only [eight]

#print axioms critical_composite_complement


/-- In a rough cofactor row every surviving full product has O(log log N)
prime factors, counted with multiplicity, including those in the composite mark. -/
theorem critical_composite_factor_count (N q n : ℕ) (qp : 0<q) (np : 0<n)
    (cap : q*n≤4*N^2) :
    let L := Nat.log 2 N
    let J := Nat.log 2 L+1
    let k := L/(16000000*J)
    64≤J → (∀ p ∈ Nat.primesLE (2^k), ¬p∣q) → (∀ p ∈ Nat.primesLE (2^k), ¬p∣n) →
      (q*n).primeFactorsList.length≤64000004*J ∧
      (1<q → 1<n → ¬n.Prime → Squarefree (q*n) → 3≤(q*n).primeFactors.card) := by
  intro L J k big qr nr
  obtain ⟨_,large⟩ := rough_level L big
  change 64000032*J≤k at large
  have hk : 0<k := by omega
  have jp : 0<J := Nat.succ_pos _
  have mass := List.pow_length_le_prod (q*n).primeFactorsList (2^k) (by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactorsList hp
    by_contra! small
    have mem := Nat.mem_primesLE.mpr ⟨small.le,pp⟩
    exact (pp.dvd_mul.mp (Nat.dvd_of_mem_primeFactorsList hp)).elim (qr _ mem) (nr _ mem))
  rw [Nat.prod_primeFactorsList (Nat.mul_pos qp np).ne',← pow_mul] at mass
  have top := height_pow N
  have exp := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (mass.trans (cap.trans top))
  have tr : L<(k+1)*(16000000*J) := by
    simpa only [k,Nat.mul_comm (16000000*J)] using Nat.lt_mul_div_succ L (by positivity : 0<16000000*J)
  have lc : L≤k*(32000000*J) := by
    nlinarith only [tr,Nat.mul_le_mul_right (16000000*J) (by omega : k+1≤k*2)]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hk
    nlinarith only [exp,lc,show 1≤k*J from Nat.mul_pos hk jp]
  · intro qbig nbig comp sf
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup sf.nodup_primeFactorsList,
      ← cardFactors_apply,cardFactors_mul qp.ne' np.ne']
    have f1 := cardFactors_pos_iff_one_lt.mpr qbig
    have f2 := cardFactors_pos_iff_one_lt.mpr nbig
    have notone := cardFactors_eq_one_iff_prime.not.mpr comp
    omega

#print axioms critical_composite_factor_count


private lemma divisor_length (m : ℕ) (mp : 0<m) : m.divisors.card≤2^m.primeFactorsList.length := by
  rw [Nat.card_divisors mp.ne']
  calc
    _ ≤ ∏ p ∈ m.primeFactors,2^m.factorization p := prod_le_prod (fun p _ => Nat.lt_two_pow_self)
    _ = _ := by
      rw [prod_pow_eq_pow_sum]
      congr 1
      simpa only [ArithmeticFunction.cardFactors_apply,Finsupp.sum,Nat.support_factorization] using
        (ArithmeticFunction.cardFactors_eq_sum_factorization (n:=m)).symm

/-- Ordinary-prime mark plus the positive rough-composite weight restricted
to squarefree full products. -/
@[expose] noncomputable def squarefreeComplement (H y q n : ℕ) : ℝ := by
  classical
  exact if H<n then ordinaryMark n+
    (if ¬n.Prime ∧ (∀ p ∈ Nat.primesLE y, ¬p∣n) ∧ Squarefree (q*n) then Real.log n else 0) else 0

private lemma squarefree_side {N : ℕ} (B X H y : ℕ) (bx : B≤X) (xp : 0<X)
    (W : ℝ) (wp : 0≤W) (Q : Finset ℕ) (qp : ∀ q ∈ Q,0<q)
    (qr : ∀ q ∈ Q,∀ p ∈ Nat.primesLE y, ¬p∣q) (z : ZMod N)
    (g : ℕ → ℝ → ℂ) (test : ∀ q ∈ Q,∀ x, 0≤x → ‖g q x‖≤2) :
    let E := (Icc 1 X).filter (fun m : ℕ => (m:ZMod N)=z)
    let bad (m : ℕ) := ¬Squarefree m ∧ ∀ p ∈ Nat.primesLE y, ¬p∣m
    (∑ q ∈ Q, ‖testedCofactorSum B W {q} z (g q) (squarefreeComplement H y q)-
      testedCofactorSum B W {q} z (g q) (compositeComplement H y)‖) ≤
      2*∑ m ∈ E.filter bad, (m.divisors.card:ℝ)*Real.log X := by
  classical
  intro E bad
  let R (m _q : ℕ) := if bad m then Real.log X else 0
  have lg := Real.log_nonneg (show 1≤(X:ℝ) by exact_mod_cast xp)
  have nn (m q : ℕ) : 0≤R m q := by dsimp only [R]; split_ifs <;> linarith
  have one (q : ℕ) (hq : q∈Q) (n : ℕ) (hw : n∈classFactors 0 B q z) :
      |squarefreeComplement H y q n-compositeComplement H y n|≤R (q*n) q := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hw).1
    have np := (Nat.zero_le _).trans_lt lo
    have nx := hi.trans ((Nat.div_le_self _ _).trans bx)
    dsimp only [squarefreeComplement,compositeComplement]
    by_cases cut : H<n
    · simp only [cut,ite_true,add_sub_add_left_eq_sub]
      by_cases keep : ¬n.Prime ∧ ∀ p ∈ Nat.primesLE y, ¬p∣n
      · rw [ite_eq_left keep]
        by_cases sf : Squarefree (q*n)
        · rw [ite_eq_left ⟨keep.1,keep.2,sf⟩,sub_self,abs_zero]; exact nn (q*n) q
        · have hit : bad (q*n) := ⟨sf,fun p hp dv =>
            ((Nat.prime_of_mem_primesLE hp).dvd_mul.mp dv).elim (qr q hq p hp) (keep.2 p hp)⟩
          rw [ite_eq_right (fun h => sf h.2.2),zero_sub,abs_neg,
            abs_of_nonneg (Real.log_nonneg (by exact_mod_cast np))]
          dsimp only [R]; rw [ite_eq_left hit]
          exact Real.log_le_log (by exact_mod_cast np) (by exact_mod_cast nx)
      · rw [ite_eq_right keep,ite_eq_right (fun h => keep ⟨h.1,h.2.1⟩),sub_self,abs_zero]; exact nn (q*n) q
    · simp only [ite_eq_right cut,sub_self,abs_zero]; exact nn (q*n) q
  have major := cofactor_product_majorant B X bx Q qp z R nn
  simp only [testedCofactorSum,sum_singleton,← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ Q,∑ n ∈ classFactors 0 B q z,2*R (q*n) q := by
      apply sum_le_sum; intro q hq; refine (norm_sum_le _ _).trans (sum_le_sum ?_); intro n hw
      rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (test q hq _ (by positivity)) (one q hq n hw) (abs_nonneg _) (by norm_num)
    _ ≤ 2*∑ m ∈ E,∑ q ∈ m.divisors,R m q := by
      simp_rw [← mul_sum]; exact mul_le_mul_of_nonneg_left major (by norm_num)
    _ = _ := by
      rw [sum_filter (s:=E) (p:=bad)]; congr 1; apply sum_congr rfl; intro m _
      by_cases hit : bad m <;> simp [R,hit,nsmul_eq_mul]


/-- For rough Q and a fixed pair of classes the positive model uses only
squarefree products q*n. The error is summed in absolute value over the cofactor rows. -/
theorem critical_squarefree_composite_complement :
    ∃ C : ℝ, 0<C ∧ ∀ N H : ℕ, 0<N → ∀ W : ℝ,
    (N:ℝ)^2≤2*W → 2*W≤4*(N:ℝ)^2+1 → ⌊(N:ℝ)^((1:ℝ)/100000)*Real.sqrt W⌋₊≤H →
    ∀ (Q : Finset ℕ), Q⊆Icc 1 (4*N^2/(H+1)) → ∀ (u v : ZMod N), IsUnit u → IsUnit v →
    ∀ (g h : ℕ → ℝ → ℂ), (∀ q ∈ Q, MemLp (h q) 2 volume) →
    (∀ q ∈ Q, ∀ a b, a≤b → g q b-g q a=∫ x in a..b,h q x) →
    (∀ q ∈ Q, ∀ x, 2≤x → g q x=0) → (∀ q ∈ Q, (∫ x, ‖h q x‖^2)≤1) →
    let L := Nat.log 2 N
    let J := Nat.log 2 L+1
    let k := L/(16000000*J)
    let y := 2^k
    let B := ⌈2*W⌉₊-1
    64≤J → (∀ q ∈ Q,∀ p ∈ Nat.primesLE y, ¬p∣q) →
      (∑ q ∈ Q, ‖testedCofactorSum B W {q} u (g q) (squarefreeComplement H y q)-
        testedCofactorSum B W {q} v (g q) (squarefreeComplement H y q)‖)/N ≤ C/(L:ℝ)^19 := by
  classical
  obtain ⟨A,ap,counts⟩ := square_hit_density
  refine ⟨1024+24*(A:ℝ),by positivity,?_⟩
  intro N H hn W low high mark Q sector u v hu hv g h hh primitive support unit L J k y B big qr
  have ⟨lp,budget⟩ := rough_level L big
  change 64000032*J≤k at budget
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have lr : 0<(L:ℝ) := by exact_mod_cast lp
  have yr : 0<(y:ℝ) := by exact_mod_cast Nat.two_pow_pos k
  let X := 4*N^2
  let M := 2^(64000004*J)
  have exp : M*L^20≤y := calc
    _ ≤ M*(2^J)^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) L).le _)
    _ ≤ _ := by dsimp only [M,y]; rw [← pow_mul,← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have yc : y^12≤N := calc
    _ = 2^(k*12) := by dsimp only [y]; rw [pow_mul]
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) (calc
      _ ≤ k*(16000000*J) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ L := Nat.div_mul_le_self _ _)
    _ ≤ N := Nat.pow_log_le_self 2 hn.ne'
  have xp : 0<X := by dsimp [X]; positivity
  have logX : Real.log X≤6*L := height_log N hn lp
  have bc : B≤X := by
    have z : ⌈2*W⌉₊≤4*N^2+1 := Nat.ceil_le.mpr (by push_cast; exact high)
    dsimp only [B,X]; omega
  let f (q : ℕ) (z : ZMod N) := testedCofactorSum B W {q} z (g q) (squarefreeComplement H y q)
  let a (q : ℕ) (z : ZMod N) := testedCofactorSum B W {q} z (g q) (compositeComplement H y)
  have side (z : ZMod N) (hz : IsUnit z) : (∑ q ∈ Q,‖f q z-a q z‖)/N≤12*A/(L:ℝ)^19 := by
    let E := (Icc 1 X).filter (fun m : ℕ => (m:ZMod N)=z)
    let F := E.filter (fun m => ¬Squarefree m ∧ ∀ p ∈ Nat.primesLE y, ¬p∣m)
    have samples (m : ℕ) (hm : m∈F) : 0<m ∧ m≤X ∧ (m:ZMod N)=z := by
      obtain ⟨hi,eq⟩ := mem_filter.mp (mem_filter.mp hm).1
      exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,eq⟩
    have num := counts N y hn (Nat.two_pow_pos _) yc z hz F samples (by
      intro m hm; obtain ⟨ns,rough⟩ := (mem_filter.mp hm).2
      rw [Nat.squarefree_iff_prime_squarefree] at ns; push Not at ns
      obtain ⟨p,pp,dv⟩ := ns
      refine ⟨p,lt_of_not_ge (fun le => rough p (Nat.mem_primesLE.mpr ⟨le,pp⟩) ((dvd_mul_right p p).trans dv)),?_⟩
      simpa [sq] using dv)
    have mult (m : ℕ) (hm : m∈F) : m.divisors.card≤M := by
      have input := samples m hm
      have len := critical_composite_factor_count N 1 m (by decide) input.1 (by simpa using input.2.1) big
        (fun p hp => (Nat.prime_of_mem_primesLE hp).not_dvd_one) (mem_filter.mp hm).2.2
      exact (divisor_length _ input.1).trans (Nat.pow_le_pow_right (by decide) (by simpa only [one_mul] using len.1))
    have raw := squarefree_side B X H y bc xp W (by linarith only [low,sq_nonneg (N:ℝ)]) Q
      (fun q hq => (mem_Icc.mp (sector hq)).1) qr z g (fun q hq => energy_test_bound (g q) (h q)
        (hh q hq) (primitive q hq) (support q hq) (unit q hq))
    have sumBd : (∑ m ∈ F,(m.divisors.card:ℝ)*Real.log X)≤(A*N/y)*(M*(6*L:ℝ)) := calc
      _ ≤ ∑ _m ∈ F,(M:ℝ)*(6*L) := sum_le_sum (fun m hm => mul_le_mul (by exact_mod_cast mult m hm) logX
        (Real.log_nonneg (by exact_mod_cast xp)) (Nat.cast_nonneg _))
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right num (by positivity)
    change (∑ q ∈ Q,‖f q z-a q z‖)≤2*∑ m ∈ F,(m.divisors.card:ℝ)*Real.log X at raw
    apply (div_le_iff₀ nr).mpr
    refine (raw.trans (mul_le_mul_of_nonneg_left sumBd (by norm_num))).trans ?_
    have mc : (M:ℝ)*L^20≤y := by exact_mod_cast exp
    field_simp
    linarith only [mc]
  have base := critical_composite_complement N H hn W low high mark Q sector (fun _ => u) (fun _ => v)
    (fun _ _ => hu) (fun _ _ => hv) g h hh primitive support unit big
  have each (q : ℕ) : ‖f q u-f q v‖≤‖a q u-a q v‖+‖f q u-a q u‖+‖f q v-a q v‖ := by
    rw [show f q u-f q v=(a q u-a q v)+(f q u-a q u)-(f q v-a q v) by abel]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have total := div_le_div_of_nonneg_right (sum_le_sum (fun q (_ : q∈Q) => each q)) nr.le
  simp only [sum_add_distrib,add_div] at total
  exact total.trans ((add_le_add (add_le_add base (side u hu)) (side v hv)).trans_eq (by ring))

#print axioms critical_squarefree_composite_complement



section ManyFactors

private lemma band_reciprocal (k b : ℕ) (kp : 0<k) (kb : k≤b) (F : Finset ℕ)
    (pr : ∀ p ∈ F, p.Prime ∧ 2^k<p ∧ p≤2^b) :
    (∑ p ∈ F, 1/(p:ℝ)) ≤ 8*((b:ℝ)-k)/k := by
  induction b, kb using Nat.le_induction generalizing F with
  | base =>
    have empty : F=∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by
      obtain ⟨_,lo,hi⟩ := pr p hp; omega)
    simp [empty]
  | succ b kb ih =>
    let A := F.filter (fun p => p≤2^b)
    let C := F.filter (fun p => ¬p≤2^b)
    have old := ih A (fun p hp => ⟨(pr p (mem_filter.mp hp).1).1,
      (pr p (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩)
    have new := reciprocal_dyadic_block C b (kp.trans_le kb) (fun p hp =>
      ⟨(pr p (mem_filter.mp hp).1).1,lt_of_not_ge (mem_filter.mp hp).2,(pr p (mem_filter.mp hp).1).2.2⟩)
    have cost : (∑ p ∈ C,1/(p:ℝ))≤8/(k:ℝ) :=
      (sum_le_sum (fun p (_ : p∈C) => div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) (Nat.cast_nonneg p))).trans
      (new.trans (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast kp) (by exact_mod_cast kb)))
    have eq := F.sum_filter_add_sum_filter_not (fun p => p≤2^b) (fun p : ℕ => 1/(p:ℝ))
    rw [← eq]; push_cast; exact (add_le_add old cost).trans_eq (by ring)

private lemma subset_row_moment (N r b : ℕ) (hn : 0<N) (room : (2^b)^r≤N)
    (F : Finset ℕ) (pr : ∀ p ∈ F, p.Prime ∧ p≤2^b) (u : ZMod N) (hu : IsUnit u)
    (E : Finset ℕ) (sample : ∀ m ∈ E, m≤4*N^2 ∧ (m:ZMod N)=u ∧
      ∃ S⊆F, S.card=r ∧ (∏ p ∈ S,p)∣m) (v : ℝ) (vp : 0<v) :
    (E.card:ℝ)*v^r ≤ 5*N*Real.exp (v*(∑ p ∈ F,1/(p:ℝ))) := by
  classical
  let T := F.powersetCard r
  let row (S : Finset ℕ) := E.filter (fun m => (∏ p ∈ S,p)∣m)
  have card : (E.card:ℝ) ≤ ∑ S ∈ T, ((row S).card:ℝ) := by
    have hit (m : ℕ) (hm : m∈E) : (1:ℝ)≤∑ S ∈ T, if (∏ p ∈ S,p)∣m then (1:ℝ) else 0 := by
      obtain ⟨S,sub,size,dv⟩ := (sample m hm).2.2
      have mem : S∈T := mem_powersetCard.mpr ⟨sub,size⟩
      simpa only [ite_eq_left dv] using single_le_sum
        (f:=fun S => if (∏ p ∈ S,p)∣m then (1:ℝ) else 0) (fun S _ => by positivity) mem
    have c := sum_le_sum hit
    rw [sum_comm] at c
    simpa only [row,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using c
  have row_est (S : Finset ℕ) (hs : S∈T) : ((row S).card:ℝ)≤5*N/(((∏ p ∈ S,p):ℕ):ℝ) := by
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hs
    have dp : 0<(∏ p ∈ S,p) := prod_pos (fun p hp => (pr p (sub hp)).1.pos)
    have dn : (∏ p ∈ S,p)≤N :=
      (prod_le_pow_card S id (2^b) (fun p hp => (pr p (sub hp)).2)).trans (size ▸ room)
    by_cases ne : (row S).Nonempty
    · obtain ⟨m,hm⟩ := ne
      obtain ⟨he,dv⟩ := mem_filter.mp hm
      have c := (ZMod.isUnit_iff_coprime m N).mp ((sample m he).2.1 ▸ hu)
      have h := divisor_row_card (4*N^2) N ((∏ p ∈ S,p)) hn dp (c.of_dvd_left dv) u (row S) (by
        intro t ht; obtain ⟨et,dt⟩ := mem_filter.mp ht; exact ⟨(sample t et).1,(sample t et).2.1,dt⟩)
      refine h.trans ?_
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]; have np : 0<(N:ℝ) := by exact_mod_cast hn
      have dd : 0<(((∏ p ∈ S,p):ℕ):ℝ) := by exact_mod_cast dp
      have cap : (((∏ p ∈ S,p):ℕ):ℝ)≤N := by exact_mod_cast dn
      field_simp; nlinarith
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp; positivity
  have euler : (∑ S ∈ T, ∏ p ∈ S, v/(p:ℝ))≤Real.exp (v*(∑ p ∈ F,1/(p:ℝ))) := calc
    _ ≤ ∑ S ∈ F.powerset, ∏ p ∈ S, v/(p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (fun S h => mem_powerset.mpr (mem_powersetCard.mp h).1)
        (fun _ _ _ => by positivity)
    _ = ∏ p ∈ F, (1+v/(p:ℝ)) := (prod_one_add _).symm
    _ ≤ ∏ p ∈ F, Real.exp (v/(p:ℝ)) := by
      apply prod_le_prod₀ (fun _ _ => by positivity); intro p _; linarith [Real.add_one_le_exp (v/(p:ℝ))]
    _ = _ := by rw [← Real.exp_sum, mul_sum]; congr 1; apply sum_congr rfl; intro p _; ring
  calc
    _ ≤ (∑ S ∈ T, 5*N/(((∏ p ∈ S,p):ℕ):ℝ))*v^r :=
      mul_le_mul_of_nonneg_right (card.trans (sum_le_sum row_est)) (by positivity)
    _ = (5*N)*∑ S ∈ T, ∏ p ∈ S, v/(p:ℝ) := by
      rw [sum_mul,mul_sum]; apply sum_congr rfl; intro S hs
      rw [prod_div_distrib,prod_const,(mem_powersetCard.mp hs).2]; simp only [Nat.cast_prod]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left euler (by positivity)


private lemma factor_subset (N m k a r J : ℕ) (mp : 0<m) (cap : m≤4*N^2)
    (kp : 0<k) (deg : 2*Nat.log 2 N+4≤k*(64000004*J))
    (budget : a*r≤16000000*J) (many : 81000000*J≤a*m.primeFactors.card) (jp : 0<J)
    (rough : ∀ p ∈ m.primeFactors, 2^k<p) :
    let F := (Nat.primesLE (2^(a*k))).filter (fun p => 2^k<p)
    ∃ S⊆F, S.card=r ∧ (∏ p ∈ S,p)∣m := by
  intro F
  let P := m.primeFactors
  let U := P.filter (fun p => p≤2^(a*k))
  let V := P.filter (fun p => ¬p≤2^(a*k))
  have dvdP (S : Finset ℕ) (sub : S⊆P) : (∏ p ∈ S,p)∣m :=
    (prod_dvd_prod_of_subset S P id sub).trans (Nat.prod_primeFactors_dvd _)
  have top : 2^((a*k)*V.card) ≤ 2^(2*Nat.log 2 N+4) := calc
    _ = ∏ _p ∈ V, 2^(a*k) := by rw [prod_const,pow_mul]
    _ ≤ (∏ p ∈ V,p) := prod_le_prod (fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
    _ ≤ _ := (Nat.le_of_dvd mp (dvdP V (filter_subset _ _))).trans (cap.trans (height_pow _))
  have big := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp top
  have vcap : a*V.card≤64000004*J := by
    apply Nat.le_of_mul_le_mul_left _ kp
    nlinarith only [big.trans deg]
  have cards : U.card+V.card=P.card := card_filter_add_card_filter_not _
  have enough : r≤U.card := by
    by_contra! lt
    have lo := Nat.mul_le_mul_left a lt.le
    change 81000000*J≤a*P.card at many
    rw [← cards,Nat.mul_add] at many
    omega
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq enough
  refine ⟨S,?_,size,dvdP S (sub.trans (filter_subset _ _))⟩
  intro p hp
  obtain ⟨inP,upper⟩ := mem_filter.mp (sub hp)
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨upper,Nat.prime_of_mem_primeFactors inP⟩,rough p inP⟩

/-- Absolute mass in a fixed unit class of critical rough products with many
distinct prime factors. The divisor count pays for all cofactor representations. -/
theorem critical_composite_many_factors (N a : ℕ) (hn : 0<N) (ap : 0<a)
    (u : ZMod N) (hu : IsUnit u) (E : Finset ℕ) :
    let L := Nat.log 2 N
    let J := Nat.log 2 L+1
    let k := L/(16000000*J)
    64≤J → 8*a*2^(16*a)≤J →
    (∀ m ∈ E, 0<m ∧ m≤4*N^2 ∧ (m:ZMod N)=u ∧
      (∀ p ∈ Nat.primesLE (2^k), ¬p∣m) ∧ 81000000*J≤a*m.primeFactors.card) →
    (∑ m ∈ E, (m.divisors.card:ℝ)*Real.log ((4*N^2:ℕ):ℝ))/N≤30/(L:ℝ)^19 := by
  classical
  intro L J k big small samples
  obtain ⟨lp,klo⟩ := rough_level L big
  change 64000032*J≤k at klo
  have kp : 0<k := by omega
  have jp : 0<J := by omega
  let r := 16000000*J/a
  let b := a*k
  let v := 2^(16*a)
  let F := (Nat.primesLE (2^b)).filter (fun p => 2^k<p)
  have ar : a*r≤16000000*J := Nat.mul_div_le _ _
  have kl : k*(16000000*J)≤L := Nat.div_mul_le_self _ _
  have lc0 : L<(k+1)*(16000000*J) := by
    simpa only [k,Nat.mul_comm (16000000*J)] using Nat.lt_mul_div_succ L (by positivity : 0<16000000*J)
  have lc : L≤k*(32000000*J) := by
    nlinarith only [lc0,Nat.mul_le_mul_right (16000000*J) (by omega : k+1≤k*2)]
  have deg : 2*L+4≤k*(64000004*J) := by nlinarith only [lc,Nat.mul_pos kp jp]
  have room : (2^b)^r≤N := by
    rw [← pow_mul]; refine (Nat.pow_le_pow_right (by decide : 0<2) ?_).trans (Nat.pow_log_le_self _ hn.ne')
    dsimp only [b]; nlinarith only [Nat.mul_le_mul_left k ar,kl]
  have pr (p : ℕ) (hp : p∈F) : p.Prime ∧ 2^k<p ∧ p≤2^b :=
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,(mem_filter.mp hp).2,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩
  have vp : 0<v := Nat.two_pow_pos _
  have raw := subset_row_moment N r b hn room F (fun p hp => ⟨(pr p hp).1,(pr p hp).2.2⟩) u hu E (by
    intro m hm; obtain ⟨mp,cap,unit,rough,many⟩ := samples m hm
    refine ⟨cap,unit,factor_subset N m k a r J mp cap kp deg ar many jp ?_⟩
    intro p hp; by_contra! smallp; exact rough p (Nat.mem_primesLE.mpr ⟨smallp,Nat.prime_of_mem_primeFactors hp⟩)
      (Nat.dvd_of_mem_primeFactors hp)) (v:ℝ) (by exact_mod_cast vp)
  have kb : k≤b := by change k≤a*k; simpa only [one_mul] using Nat.mul_le_mul_right k (show 1≤a from ap)
  have sumBd : (∑ p ∈ F, 1/(p:ℝ))≤8*a := by
    refine (band_reciprocal k b kp kb F pr).trans ?_
    apply (div_le_iff₀ (by exact_mod_cast kp : 0<(k:ℝ))).mpr
    dsimp only [b]; push_cast; nlinarith [show (0:ℝ)≤k by positivity]
  have expBd : Real.exp ((v:ℝ)*∑ p ∈ F,1/(p:ℝ))≤(2:ℝ)^(2*J) := by
    have budget : (v:ℝ)*(8*a)≤J := by exact_mod_cast (by simpa [v,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using small : v*(8*a)≤J)
    have lg := Real.one_sub_inv_le_log_of_pos (x:=(2:ℝ)) (by norm_num)
    have l2 : 1≤2*Real.log 2 := by linarith
    rw [← Real.exp_log (by positivity : 0<(2:ℝ)^(2*J)),Real.log_pow]
    apply Real.exp_le_exp.mpr
    refine ((mul_le_mul_of_nonneg_left sumBd (Nat.cast_nonneg v)).trans budget).trans ?_
    push_cast; nlinarith only [mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg J)]
  let M := 2^(64000004*J)
  have mass : (∑ m ∈ E, (m.divisors.card:ℝ)*Real.log ((4*N^2:ℕ):ℝ))≤E.card*((M:ℝ)*(6*L)) := by
    have lg := height_log N hn lp
    have nn := Real.log_nonneg (show (1:ℝ)≤((4*N^2:ℕ):ℝ) by exact_mod_cast (by positivity : 0<4*N^2))
    have each (m : ℕ) (hm : m∈E) : m.divisors.card≤M := by
      obtain ⟨mp,cap,_,rough,_⟩ := samples m hm
      have len := critical_composite_factor_count N 1 m (by decide) mp (by simpa using cap) big
        (fun p hp => (Nat.prime_of_mem_primesLE hp).not_dvd_one) rough
      exact (divisor_length m mp).trans (Nat.pow_le_pow_right (by decide) (by simpa only [one_mul] using len.1))
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=E) (fun m hm =>
      mul_le_mul (by exact_mod_cast each m hm : (m.divisors.card:ℝ)≤M) lg nn (Nat.cast_nonneg _))
  have aj : a≤J := by
    have h := Nat.mul_le_mul_left (8*a) (show 1≤v from vp)
    change 8*a*v≤J at small
    omega
  have rem : 16000000*J<a*(r+1) := Nat.lt_mul_div_succ _ ap
  have save : 2*J+64000004*J+20*J≤16*a*r := by
    change 16000000*J<a*(r+1) at rem
    simp only [Nat.mul_add,Nat.mul_one] at rem
    nlinarith only [rem,aj]
  have lc2 : L≤2^J := (Nat.lt_pow_succ_log_self (by decide : 1<2) L).le
  have powers : (2:ℝ)^(2*J)*(M:ℝ)*(L:ℝ)^20≤(v:ℝ)^r := by
    exact_mod_cast (calc
      2^(2*J)*M*L^20 ≤ 2^(2*J)*M*(2^J)^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lc2 _)
      _ = 2^(2*J+64000004*J+20*J) := by dsimp only [M]; rw [← pow_add,← pow_mul,← pow_add]; congr 1; ring
      _ ≤ v^r := by dsimp only [v]; rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) save)
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have lr : 0<(L:ℝ) := by exact_mod_cast lp
  have vr : 0<(v:ℝ)^r := by positivity
  have count := raw.trans (mul_le_mul_of_nonneg_left expBd (by positivity))
  have t := mul_le_mul_of_nonneg_right count (show 0≤(M:ℝ)*(L:ℝ)^20 by positivity)
  have z := mul_le_mul_of_nonneg_left powers (show (0:ℝ)≤5*N by positivity)
  apply (div_le_div_iff₀ nr (pow_pos lr _)).mpr
  refine (mul_le_mul_of_nonneg_right mass (pow_nonneg lr.le _)).trans ?_
  apply le_of_mul_le_mul_right (a:=(v:ℝ)^r) _ vr
  nlinarith only [t,z]

#print axioms critical_composite_many_factors

/-- Explicit growing compression parameter, including the floor. -/
theorem critical_factor_cutoff_parameter (J : ℕ) (big : 32≤Nat.log 2 J) :
    let a := Nat.log 2 J/32
    0<a ∧ Nat.log 2 J≤64*a ∧ 8*a*2^(16*a)≤J := by
  intro a
  have ap : 0<a := by dsimp only [a]; omega
  have jpos : 0<J := by by_contra! h; simp [show J=0 by omega] at big
  refine ⟨ap,by dsimp only [a]; omega,?_⟩
  calc
    _ ≤ 8*2^a*2^(16*a) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le))
    _ = 2^(3+a+16*a) := by rw [pow_add,pow_add]; norm_num
    _ ≤ 2^(Nat.log 2 J) := Nat.pow_le_pow_right (by decide) (by dsimp only [a]; omega)
    _ ≤ _ := Nat.pow_log_le_self _ jpos.ne'

#print axioms critical_factor_cutoff_parameter

@[expose] noncomputable def factorTailWeight (P : ℕ → Prop) (m : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if P m then x else 0

/-- Absolute weight removed from the cofactor rows. The complex multiplier can
depend independently on both factors, so tests and further restrictions are allowed. -/
theorem critical_many_factor_rows (N B a : ℕ) (hn : 0<N) (cap : B≤4*N^2) (ap : 0<a)
    (u : ZMod N) (hu : IsUnit u) (Q : Finset ℕ) (qp : ∀ q ∈ Q, 0<q)
    (w : ℕ → ℕ → ℂ) (bound : ∀ q ∈ Q, ∀ n ∈ classFactors 0 B q u, ‖w q n‖≤2) :
    let L := Nat.log 2 N
    let J := Nat.log 2 L+1
    let k := L/(16000000*J)
    let heavy (m : ℕ) := (∀ p ∈ Nat.primesLE (2^k), ¬p∣m) ∧ 81000000*J≤a*m.primeFactors.card
    64≤J → 8*a*2^(16*a)≤J →
    (∑ q ∈ Q, ∑ n ∈ classFactors 0 B q u, factorTailWeight heavy (q*n) (‖w q n‖*Real.log n))/N
      ≤60/(L:ℝ)^19 := by
  classical
  intro L J k heavy big small
  let X := 4*N^2
  let E := (Icc 1 X).filter (fun m : ℕ => (m:ZMod N)=u)
  let R (m _q : ℕ) := if heavy m then 2*Real.log X else 0
  have xp : 0<X := by dsimp only [X]; positivity
  have lg := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast xp)
  have nn (m q : ℕ) : 0≤R m q := by dsimp only [R]; split_ifs <;> linarith
  have raw := cofactor_product_majorant B X cap Q qp u R nn
  have compare (q : ℕ) (hq : q∈Q) :
      (∑ n ∈ classFactors 0 B q u, factorTailWeight heavy (q*n) (‖w q n‖*Real.log n))
        ≤ ∑ n ∈ classFactors 0 B q u, R (q*n) q := by
    apply sum_le_sum; intro n hw
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hw).1
    have np : 0<n := (Nat.zero_le _).trans_lt lo
    have nx : n≤X := hi.trans ((Nat.div_le_self _ _).trans cap)
    dsimp only [R,factorTailWeight]; split_ifs
    · exact mul_le_mul (bound q hq n hw) (Real.log_le_log (by exact_mod_cast np) (by exact_mod_cast nx))
        (Real.log_nonneg (by exact_mod_cast np)) (by norm_num)
    · exact le_rfl
  have count := critical_composite_many_factors N a hn ap u hu (E.filter heavy) big small (by
    intro m hm; obtain ⟨em,rough,many⟩ := mem_filter.mp hm
    obtain ⟨mi,unit⟩ := mem_filter.mp em
    exact ⟨(mem_Icc.mp mi).1,(mem_Icc.mp mi).2,unit,rough,many⟩)
  have eq : (∑ m ∈ E,∑ q ∈ m.divisors, R m q) =
      2*∑ m ∈ E.filter heavy, (m.divisors.card:ℝ)*Real.log X := by
    conv_rhs => rw [mul_sum,sum_filter]
    apply sum_congr rfl; intro m _
    dsimp only [R]; split_ifs <;> simp
    ring
  rw [show (Icc 1 X).filter (fun m : ℕ => (m:ZMod N)=u)=E from rfl,eq] at raw
  have bnd := div_le_div_of_nonneg_right ((sum_le_sum compare).trans raw) (Nat.cast_nonneg N)
  rw [mul_div_assoc] at bnd
  change (∑ m ∈ E.filter heavy,(m.divisors.card:ℝ)*Real.log X)/N≤30/(L:ℝ)^19 at count
  calc
    _ ≤ _ := bnd
    _ ≤ 2*(30/(L:ℝ)^19) := mul_le_mul_of_nonneg_left count (by norm_num)
    _ = 60/(L:ℝ)^19 := by ring

#print axioms critical_many_factor_rows

/-- The deleted squarefree composite mark in the original test. -/
@[expose] noncomputable def omittedCompositeMark (H y a J q n : ℕ) : ℝ := by
  classical
  exact factorTailWeight (fun m => (∀ p ∈ Nat.primesLE y, ¬p∣m) ∧ 81000000*J≤a*m.primeFactors.card)
    (q*n) (if H<n ∧ ¬n.Prime ∧ Squarefree (q*n) then Real.log n else 0)

/-- Rowwise absolute two-class error for the original marked composite count. -/
theorem critical_composite_tail_error (N B H a : ℕ) (hn : 0<N) (cap : B≤4*N^2) (ap : 0<a)
    (W : ℝ) (wp : 0≤W) (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v)
    (Q : Finset ℕ) (qp : ∀ q ∈ Q, 0<q) (g : ℕ → ℝ → ℂ)
    (bound : ∀ q ∈ Q,∀ x,0≤x → ‖g q x‖≤2) :
    let L := Nat.log 2 N
    let J := Nat.log 2 L+1
    let k := L/(16000000*J)
    let w := omittedCompositeMark H (2^k) a J
    64≤J → 8*a*2^(16*a)≤J →
    (∑ q ∈ Q, ‖testedCofactorSum B W {q} u (g q) (w q)-
      testedCofactorSum B W {q} v (g q) (w q)‖)/N≤120/(L:ℝ)^19 := by
  classical
  intro L J k w big small
  let heavy (m : ℕ) := (∀ p ∈ Nat.primesLE (2^k), ¬p∣m) ∧ 81000000*J≤a*m.primeFactors.card
  let G (q n : ℕ) := g q ((q:ℝ)*n/W)
  have side (z : ZMod N) (hz : IsUnit z) :
      (∑ q ∈ Q, ‖testedCofactorSum B W {q} z (g q) (w q)‖)/N≤60/(L:ℝ)^19 := by
    have raw := critical_many_factor_rows N B a hn cap ap z hz Q qp G
      (fun q hq n _ => bound q hq _ (by positivity)) big small
    refine (div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg N)).trans raw
    intro q _
    simp only [testedCofactorSum,sum_singleton]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro n hw
    have np : 0<n := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hw).1).1
    have lg := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast np)
    change ‖G q n*(w q n:ℂ)‖≤factorTailWeight heavy (q*n) (‖G q n‖*Real.log n)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    dsimp only [w,omittedCompositeMark,heavy,factorTailWeight]
    split_ifs <;> simp [abs_of_nonneg lg]
    positivity
  have tri := div_le_div_of_nonneg_right (sum_le_sum (s:=Q) (fun q _ =>
    norm_sub_le (testedCofactorSum B W {q} u (g q) (w q)) (testedCofactorSum B W {q} v (g q) (w q)))) (Nat.cast_nonneg N)
  rw [sum_add_distrib,add_div] at tri
  exact tri.trans ((add_le_add (side u hu) (side v hv)).trans_eq (by ring))

#print axioms critical_composite_tail_error

end ManyFactors

end HypothesisS
