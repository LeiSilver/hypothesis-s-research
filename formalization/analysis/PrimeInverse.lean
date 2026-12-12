module
public import VaughanInverse

/-! An ordinary-prime inverse sum for the critical mixed packet. -/

public section
open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius
namespace HypothesisS
variable {q : ℕ} [NeZero q]

-- Reindex a finite Dirichlet convolution over an interval, preserving the
-- original coprimality condition and the unit coefficient of the inverse phase.
private lemma inverse_convolution_rows (F L U K : ℕ) (qF : q∣F) (a : ZMod q) (ua : IsUnit a)
    (c b : ArithmeticFunction ℝ) (short : ∀ d, K<d → c d=0) :
    let D := (Icc 1 K).filter (fun d => d.Coprime F)
    (∀ d ∈ D, IsUnit (a*(d:ZMod q)⁻¹)) ∧
    (∑ n ∈ (Ioc L U).filter (fun n => n.Coprime F), ((c*b) n:ℂ)*inverseSample a n) =
      ∑ d ∈ D, (c d:ℂ)*∑ k ∈ (Ioc (L/d) (U/d)).filter (fun k => k.Coprime F),
        (b k:ℂ)*inverseSample (a*(d:ZMod q)⁻¹) k := by
  classical
  intro D
  have unit (d : ℕ) (hd : d∈D) := (ZMod.isUnit_iff_coprime _ _).mpr ((mem_filter.mp hd).2.coprime_dvd_right qF)
  constructor
  · intro d hd; obtain ⟨r,h⟩ := unit d hd
    rw [← h,ZMod.inv_coe_unit]; exact ua.mul (r⁻¹).isUnit
  let I := (Ioc L U).filter (fun n => n.Coprime F)
  let S (n : ℕ) := D.filter (fun d => d∣n)
  have conv (n : ℕ) (hn : n∈I) : (c*b) n=∑ d ∈ S n,c d*b (n/d) := by
    have lo := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have np := (Nat.zero_le _).trans_lt lo
    have co := (mem_filter.mp hn).2
    rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => c x*b y)]
    symm; apply sum_subset
    · intro d hd; exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,np.ne'⟩
    · intro d hd no
      by_cases small : d≤K
      · have dvd := Nat.dvd_of_mem_divisors hd
        apply False.elim; apply no
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvd np,small⟩,
          co.coprime_dvd_left dvd⟩,dvd⟩
      · rw [short _ (by omega),zero_mul]
  let term (d n : ℕ) := (c d:ℂ)*(b (n/d):ℂ)*inverseSample a n
  have unzip : (∑ n ∈ I, ((c*b) n:ℂ)*inverseSample a n)=
      ∑ d ∈ D, ∑ n ∈ I.filter (fun n => d∣n), term d n := by
    calc
      _ = ∑ n ∈ I,∑ d ∈ S n, term d n := by
        apply sum_congr rfl; intro n hn
        rw [conv n hn,Complex.ofReal_sum,sum_mul]; apply sum_congr rfl; intro d _
        dsimp only [term]; rw [Complex.ofReal_mul]
      _ = _ := by
        dsimp only [S]; simp only [sum_filter]; rw [sum_comm]
  rw [show (∑ n ∈ (Ioc L U).filter (fun n => n.Coprime F),((c*b) n:ℂ)*inverseSample a n)=_ from unzip]
  apply sum_congr rfl; intro d hd; rw [mul_sum]
  have dp := (mem_Icc.mp (mem_filter.mp hd).1).1
  have dc := (mem_filter.mp hd).2
  apply sum_bij' (fun n _ => n/d) (fun k _ => d*k)
  · intro n hn; obtain ⟨ni,dv⟩ := mem_filter.mp hn; obtain ⟨w,co⟩ := mem_filter.mp ni
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul dp).mpr ?_,Nat.div_le_div_right (mem_Ioc.mp w).2⟩,
      co.coprime_dvd_left (Nat.div_dvd_of_dvd dv)⟩
    rw [Nat.div_mul_cancel dv]; exact (mem_Ioc.mp w).1
  · intro k hk; obtain ⟨w,co⟩ := mem_filter.mp hk
    have lo := (Nat.div_lt_iff_lt_mul dp).mp (mem_Ioc.mp w).1
    have hi := (Nat.le_div_iff_mul_le dp).mp (mem_Ioc.mp w).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_comm k d ▸ lo,Nat.mul_comm k d ▸ hi⟩,
      dc.mul_left co⟩,dvd_mul_right _ _⟩
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro k _; exact Nat.mul_div_cancel_left _ dp
  · intro n hn
    have dv := (mem_filter.mp hn).2
    have cn := (mem_filter.mp (mem_filter.mp hn).1).2
    have ce := (cn.coprime_dvd_left (Nat.div_dvd_of_dvd dv)).coprime_dvd_right qF
    obtain ⟨r,h⟩ := unit d hd
    obtain ⟨s,j⟩ := (ZMod.isUnit_iff_coprime _ _).mpr ce
    have eq : (n:ZMod q)=(↑(r*s):ZMod q) := calc
      _ = ((d*(n/d):ℕ):ZMod q) := by rw [Nat.mul_div_cancel' dv]
      _ = _ := by rw [Nat.cast_mul,← h,← j,Units.val_mul]
    dsimp only [term,inverseSample]
    rw [eq,← j,← h,ite_eq_left (r*s).isUnit,ite_eq_left s.isUnit]
    have ip : ((↑(r*s):ZMod q))⁻¹=(↑(s⁻¹):ZMod q)*↑(r⁻¹) := calc
      _ = ↑((r*s)⁻¹) := ZMod.inv_coe_unit _
      _ = _ := by rw [mul_inv_rev,Units.val_mul]
    rw [ip,ZMod.inv_coe_unit,ZMod.inv_coe_unit,show a*((↑(s⁻¹):ZMod q)*↑(r⁻¹))=a*↑(r⁻¹)*↑(s⁻¹) by ring]; ring

private lemma ordinary_inverse_loss (F L U : ℕ) (up : 1≤U) (a : ZMod q) :
    ‖(∑ n ∈ (Ioc L U).filter (fun n => n.Coprime F),(vonMangoldt n:ℂ)*inverseSample a n)-
       (∑ n ∈ (Ioc L U).filter (fun n => n.Coprime F),(ordinaryMark n:ℂ)*inverseSample a n)‖ ≤
      2*Real.sqrt U*Real.log U := by
  let S := (Ioc L U).filter (fun n => n.Coprime F)
  let loss (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n
  have nn (n : ℕ) : 0≤loss n := by dsimp [loss]; split_ifs <;> simp [vonMangoldt_nonneg]
  have diff (n : ℕ) : vonMangoldt n-ordinaryMark n=loss n := by
    dsimp [ordinaryMark,loss]; split_ifs with h
    · simp [vonMangoldt_apply_prime h]
    · simp
  have point (n : ℕ) : ‖(vonMangoldt n:ℂ)*inverseSample a n-(ordinaryMark n:ℂ)*inverseSample a n‖≤loss n := by
    rw [← sub_mul,← Complex.ofReal_sub,diff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn n)]
    apply mul_le_of_le_one_right (nn n)
    dsimp only [inverseSample]; split_ifs
    · exact (Circle.norm_coe _).le
    · simp
  rw [← sum_sub_distrib]
  have small : S⊆Ioc 0 U := by intro n hn; obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hn).1; exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt lo,hi⟩
  have mass := Chebyshev.psi_sub_theta_eq_sum_not_prime (U:ℝ)
  rw [Nat.floor_natCast,sum_filter] at mass
  calc
    _ ≤ ∑ n ∈ S,loss n := (norm_sum_le _ _).trans (sum_le_sum fun n _ => point n)
    _ ≤ ∑ n ∈ Ioc 0 U,loss n := sum_le_sum_of_subset_of_nonneg small (fun n _ _ => nn n)
    _ = Chebyshev.psi U-Chebyshev.theta U := by rw [mass]; apply sum_congr rfl; intro n _; by_cases p : n.Prime <;> simp [loss,p]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast up)

open scoped ArithmeticFunction.zeta

private noncomputable def weightedInverse (N L U : ℕ) (a : ZMod q) (w : ℕ → ℝ) : ℂ :=
  ∑ n ∈ (Ioc L U).filter (fun n => n.Coprime N), (w n:ℂ)*inverseSample a n

private lemma weighted_row_norm (D : Finset ℕ) (f : ℕ → ℝ) (s : ℕ → ℂ)
    (B : ℝ) (cap : ∀ d ∈ D, |f d|≤B) :
    ‖∑ d ∈ D,(f d:ℂ)*s d‖≤B*∑ d ∈ D,‖s d‖ := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro d hd; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (cap d hd) (norm_nonneg _)

private lemma critical_short_terms (t : ℕ) (tl : 110≤t) (th : t≤120) :
    ∃ C : ℝ, 0<C ∧ ∀ (N q L U T : ℕ) [NeZero q], 0<N → q∣N →
    ∀ (a : ZMod q), IsUnit a → ∀ c g : ArithmeticFunction ℝ,
    (∀ d, |c d|≤1 ∧ (T<d → c d=0)) →
    (∀ d, |g d|≤Real.log d ∧ (T*T<d → g d=0)) →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → 0<U → (U:ℝ)≤2*X^1026 → (T:ℝ)≤X^t →
    ‖weightedInverse N L U a ⇑(c*ArithmeticFunction.log)‖+
      ‖weightedInverse N L U a ⇑(g*(ζ : ArithmeticFunction ℝ))‖≤C*X^(2*t+754) := by
  obtain ⟨C1,h1,logrows⟩ := length_log_type_one (2*t)
  obtain ⟨C2,h2,rows⟩ := length_type_one (2*t)
  refine ⟨1027*C1+240*C2,by positivity,?_⟩
  intro N q L U T inst hn qN a ua c g cs gs X x2 qlo up uX tX
  let D (K : ℕ) := (Icc 1 K).filter (fun d => d.Coprime N)
  let coeff (d : ℕ) := a*(d:ZMod q)⁻¹
  have qp := Nat.le_of_dvd hn qN
  have xp : 1≤X := by linarith
  have xn : 0≤X := by linarith
  have card (K : ℕ) : (D K).card≤K := (card_filter_le _ _).trans_eq (by simp)
  have tt : ((T*T:ℕ):ℝ)≤X^(2*t) := by
    push_cast; exact (mul_le_mul tX tX (Nat.cast_nonneg _) (pow_nonneg xn _)).trans_eq (by ring)
  have card1 : ((D T).card:ℝ)≤X^(2*t) := (show ((D T).card:ℝ)≤T by exact_mod_cast card T).trans
    (tX.trans (pow_le_pow_right₀ xp (by omega : t≤2*t)))
  have card2 := (show ((D (T*T)).card:ℝ)≤T*T by exact_mod_cast card (T*T)).trans (by simpa using tt)
  have ux2 : (U:ℝ)≤X^1027 := uX.trans (by rw [show X^1027=X*X^1026 by ring]; exact mul_le_mul_of_nonneg_right x2 (pow_nonneg xn 1026))
  -- Only the rows d ≤ X^110 can cost more than one full period.
  have lengths (K : ℕ) (small : ((D K).card:ℝ)≤X^(2*t)) :
      (∑ d ∈ D K,((U/d:ℕ):ℝ))≤3*q*X^(2*t) := by
    let F := (D K).filter (fun d : ℕ => (d:ℝ)≤X^110)
    have sub : F⊆Icc 1 ⌊X^110⌋₊ := fun d hd =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1,
        Nat.le_floor (mem_filter.mp hd).2⟩
    have size : (F.card:ℝ)≤X^110 :=
      (show (F.card:ℝ)≤⌊X^110⌋₊ by exact_mod_cast (card_le_card sub).trans_eq (by simp)).trans
        (Nat.floor_le (by positivity))
    have long (d : ℕ) (hd : d∈D K) :
        ((U/d:ℕ):ℝ)≤(q:ℝ)+(if (d:ℝ)≤X^110 then (U:ℝ) else 0) := by
      split_ifs with short
      · exact (show ((U/d:ℕ):ℝ)≤U by exact_mod_cast Nat.div_le_self U d).trans
          (le_add_of_nonneg_left (Nat.cast_nonneg _))
      rw [add_zero]
      have dp : 0<(d:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
      apply le_of_mul_le_mul_right _ dp
      calc
        _ ≤ (U:ℝ) := by exact_mod_cast Nat.div_mul_le_self U d
        _ ≤ X^1027 := ux2
        _ ≤ X^920*X^110 := by rw [←pow_add]; exact pow_le_pow_right₀ xp (by decide)
        _ ≤ _ := mul_le_mul qlo (le_of_not_ge short) (by positivity) (by positivity)
    have h : (F.card:ℝ)*U≤q*X^(2*t) := calc
      _ ≤ X^110*X^1027 := mul_le_mul size ux2 (by positivity) (by positivity)
      _ ≤ X^920*X^(2*t) := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ xp (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_right qlo (by positivity)
    apply (sum_le_sum long).trans
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    change ((D K).card:ℝ)*q+F.card*U≤_
    linarith only [h,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) q),
      show 0≤(q:ℝ)*X^(2*t) by positivity]
  have lg (d k : ℕ) (dp : 0<d) (le : (d:ℝ)≤X^k) : Real.log d≤k*X := by
    have h := Real.log_le_log (by exact_mod_cast dp) le
    rw [Real.log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0<X)]) (Nat.cast_nonneg _))
  obtain ⟨cu,ce⟩ := inverse_convolution_rows N L U T qN a ua c ArithmeticFunction.log (fun d => (cs d).2)
  obtain ⟨gu,ge⟩ := inverse_convolution_rows N L U (T*T) qN a ua g (ζ : ArithmeticFunction ℝ) (fun d => (gs d).2)
  let z (d : ℕ) := screenedInverseSum N (L/d) (U/d) (coeff d)
  let logz (d : ℕ) := ∑ n ∈ (Ioc (L/d) (U/d)).filter (fun n => n.Coprime N),(Real.log n:ℂ)*inverseSample (coeff d) n
  have le1 : ‖weightedInverse N L U a ⇑(c*ArithmeticFunction.log)‖ ≤ C1*X^(2*t+753)*Real.log U := by
    unfold weightedInverse; rw [ce]
    change ‖∑ d ∈ D T,(c d:ℂ)*logz d‖≤_
    refine (weighted_row_norm _ _ _ 1 (fun d _ => (cs d).1)).trans ?_
    rw [one_mul]
    exact logrows N q U hn qp _ _ _ coeff cu (fun d _ => Nat.div_le_self U d) card1 (lengths T card1)
  have eq2 : weightedInverse N L U a ⇑(g*(ζ : ArithmeticFunction ℝ))=∑ d ∈ D (T*T),(g d:ℂ)*z d := by
    unfold weightedInverse; rw [ge]; apply sum_congr rfl; intro d _; congr 1
    apply sum_congr rfl; intro k hk
    have nz := ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hk).1).1).ne'
    simp [natCoe_apply,zeta_apply_ne nz,coeff]
  have le2 : ‖weightedInverse N L U a ⇑(g*(ζ : ArithmeticFunction ℝ))‖ ≤ (240*X)*(C2*X^(2*t+753)) := by
    rw [eq2]; refine (weighted_row_norm _ _ _ (240*X) ?_).trans ?_
    · intro d hd; obtain ⟨dp,dt⟩ := mem_Icc.mp (mem_filter.mp hd).1
      exact (gs d).1.trans (lg d 240 dp ((show (d:ℝ)≤T*T by exact_mod_cast dt).trans ((by simpa using tt : (T:ℝ)*T≤X^(2*t)).trans (pow_le_pow_right₀ xp (by omega)))))
    · exact mul_le_mul_of_nonneg_left (rows N q hn qp _ _ _ coeff gu card2 (lengths (T*T) card2)) (by positivity)
  have ext := mul_le_mul_of_nonneg_left (lg U 1027 up ux2) (by positivity : 0≤C1*X^(2*t+753))
  exact (add_le_add (le1.trans ext) le2).trans_eq (by push_cast; ring)

private lemma weighted_mangoldt_split (N L U T : ℕ) (a : ZMod q) (c g : ArithmeticFunction ℝ) (tl : T≤L)
    (id : ∀ n, T<n → vonMangoldt n=(c*ArithmeticFunction.log) n-(g*(ζ : ArithmeticFunction ℝ)) n+bilinearMark T n) :
    weightedInverse N L U a vonMangoldt = weightedInverse N L U a ⇑(c*ArithmeticFunction.log)-
      weightedInverse N L U a ⇑(g*(ζ : ArithmeticFunction ℝ))+weightedInverse N L U a (bilinearMark T) := by
  unfold weightedInverse; rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl; intro n hn
  rw [id n (tl.trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1)]; push_cast; ring

private lemma ordinary_short_mass (N L U T : ℕ) (a : ZMod q) :
    let S := ((Ioc L U).filter (fun n => n.Coprime N)).filter (fun n => n≤T)
    ‖∑ n ∈ S,(ordinaryMark n:ℂ)*inverseSample a n‖ ≤ T*Real.log T := by
  intro S
  have sub : S⊆Icc 1 T := by
    intro n hn; obtain ⟨hi,nt⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hi).1).1,nt⟩
  have card : S.card≤T := (card_le_card sub).trans_eq (by simp)
  have lg0 : 0≤Real.log (T:ℝ) := by cases T with
    | zero => simp
    | succ t => exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le t))
  calc
    _ ≤ ∑ n ∈ S,‖(ordinaryMark n:ℂ)*inverseSample a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S,Real.log T := by
      apply sum_le_sum; intro n hn; obtain ⟨np,nt⟩ := mem_Icc.mp (sub hn)
      have logn := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast np)
      have bn := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast np) (show (n:ℝ)≤T by exact_mod_cast nt)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have val : ‖inverseSample a n‖≤1 := by dsimp [inverseSample]; split_ifs; exact (Circle.norm_coe _).le; simp
      refine (mul_le_of_le_one_right (abs_nonneg _) val).trans ?_
      dsimp only [ordinaryMark]; split_ifs <;> simp [abs_of_nonneg logn,bn,lg0]
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) lg0

/-- For every sufficiently large original modulus, every qualifying divisor
and unit numerator, and every sharp subinterval up to twice the critical
height, the ordinary-prime inverse sum has a uniform power saving. -/
private lemma prime_inverse_at (P : InverseScale) (t : ℕ) (tl : 110≤t) (tu : t≤120)
    (tm : P.m≤t) (budget : 2*t+754≤P.e+5) :
    ∃ C : ℝ, 0<C ∧ ∀ (N q L U : ℕ) [NeZero q], 0<N → q∣N → L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → (U:ℝ)≤2*X^P.u → ∀ a : ZMod q, IsUnit a →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹)‖ ≤ C*X^(P.e+5) := by
  classical
  obtain ⟨C1,c1,short⟩ := critical_short_terms t tl tu
  obtain ⟨C2,c2,tail⟩ := scaled_vaughan_inverse_tail_dyadic P
  refine ⟨C1+C2+2174,by positivity,?_⟩
  intro N q L U inst hn qN lu X x2 qlo uX a ua
  have xp : 1≤X := by linarith
  have xn : 0≤X := by linarith
  have mono {i j : ℕ} (h : i≤j) := pow_le_pow_right₀ xp h
  have qhi : (q:ℝ)≤X^1000 := by
    have eq : X^1000=(N:ℝ) := by dsimp only [X]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
    rw [eq]; exact_mod_cast Nat.le_of_dvd hn qN
  have cap := uX.trans (mul_le_mul_of_nonneg_left (mono P.height) (by norm_num))
  let T := ⌊X^t⌋₊
  have th : (T:ℝ)≤X^t := Nat.floor_le (pow_nonneg xn _)
  have tcut : X^P.m≤((T+1:ℕ):ℝ) := (mono tm).trans (by push_cast; exact (Nat.lt_floor_add_one _).le)
  have tp : 0<T := Nat.floor_pos.mpr (one_le_pow₀ xp)
  have thlog : Real.log T≤120*X := by
    have h := Real.log_le_log (by exact_mod_cast tp) (th.trans (mono tu)); rw [Real.log_pow] at h
    push_cast at h; linarith [Real.log_le_sub_one_of_pos (by linarith : 0<X)]
  have smallbd : (T:ℝ)*Real.log T≤120*X^(P.e+5) := by
    have bd := mul_le_mul (th.trans (mono tu)) thlog (Real.log_nonneg (by exact_mod_cast tp)) (pow_nonneg xn _)
    exact bd.trans ((show X^120*(120*X)=120*X^121 by ring).le.trans (mul_le_mul_of_nonneg_left (mono (by omega)) (by norm_num)))
  let I := (Ioc L U).filter (fun n => n.Coprime N)
  let f (n : ℕ) := (ordinaryMark n:ℂ)*inverseSample a n
  have primeEq : (∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹))=∑ n ∈ I,f n := by
    simp only [I,sum_filter]; apply sum_congr rfl; intro n _
    dsimp only [f,ordinaryMark,inverseSample]
    by_cases co : n.Coprime N
    · have unit := (ZMod.isUnit_iff_coprime _ _).mpr (co.coprime_dvd_right qN)
      by_cases pr : n.Prime <;> simp [unit,pr]
    · simp [co]
  have big : ‖∑ n ∈ I.filter (fun n => ¬n≤T), f n‖≤(C1+C2+2054)*X^(P.e+5) := by
    let H := max L T
    have rangeEq : I.filter (fun n => ¬n≤T)=(Ioc H U).filter (fun n => n.Coprime N) := by
      ext n; simp only [I,H,mem_filter,mem_Ioc,max_lt_iff]; omega
    rw [rangeEq]
    by_cases hu : H<U
    · have up : 0<U := (Nat.zero_le H).trans_lt hu
      obtain ⟨c,g,cs,gs,id⟩ := vaughan_short_convolutions T
      have k1 := short N q H U T hn qN a ua c g cs gs x2 qlo up cap th
      have k2 := tail X N q x2 qN qlo qhi H U T hu.le uX tcut a ua
      have bd : ‖weightedInverse N H U a vonMangoldt‖≤(C1+C2)*X^(P.e+5) := by
        rw [weighted_mangoldt_split N H U T a c g (le_max_right L T) id]
        refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        exact (add_le_add (k1.trans (mul_le_mul_of_nonneg_left (mono budget) c1.le)) k2).trans_eq (by ring)
      have u2 : (U:ℝ)≤X^1027 := cap.trans (by rw [show X^1027=X*X^1026 by ring]; exact mul_le_mul_of_nonneg_right x2 (pow_nonneg xn 1026))
      have sqrtU : Real.sqrt U≤X^514 := by
        rw [Real.sqrt_le_iff]; exact ⟨pow_nonneg xn _,u2.trans ((mono (by decide : 1027≤1028)).trans_eq (by ring))⟩
      have lg : Real.log U≤1027*X := by
        have h := Real.log_le_log (by exact_mod_cast up) u2; rw [Real.log_pow] at h; push_cast at h
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0<X)]
      have cost := mul_le_mul (mul_le_mul_of_nonneg_left sqrtU (by norm_num : (0:ℝ)≤2)) lg
        (Real.log_nonneg (by exact_mod_cast up)) (by positivity)
      have pp := ordinary_inverse_loss N H U up a
      change ‖weightedInverse N H U a vonMangoldt-weightedInverse N H U a ordinaryMark‖≤_ at pp
      change ‖weightedInverse N H U a ordinaryMark‖≤_
      have tri := norm_sub_le (weightedInverse N H U a vonMangoldt)
        (weightedInverse N H U a vonMangoldt-weightedInverse N H U a ordinaryMark)
      rw [sub_sub_cancel] at tri
      have ext := (pp.trans cost).trans ((show 2*X^514*(1027*X)=2054*X^515 by ring).le.trans
        (mul_le_mul_of_nonneg_left (mono (by omega : 515≤P.e+5)) (by norm_num)))
      exact tri.trans ((add_le_add bd ext).trans_eq (by ring))
    · rw [Ioc_eq_empty_of_le (by omega : U≤H),filter_empty,sum_empty,norm_zero]; positivity
  have small := (ordinary_short_mass N L U T a).trans smallbd
  rw [primeEq,← I.sum_filter_add_sum_filter_not (fun n => n≤T) f]
  exact (norm_add_le _ _).trans ((add_le_add small big).trans_eq (by ring))

theorem critical_prime_inverse :
    ∃ C : ℝ, 0<C ∧ ∀ (N q L U : ℕ) [NeZero q], 0<N → q∣N → L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → (U:ℝ)≤2*X^1001 → ∀ a : ZMod q, IsUnit a →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹)‖ ≤ C*X^982 :=
  prime_inverse_at criticalScale 110 (by decide) (by decide) (by decide) (by decide)

#print axioms critical_prime_inverse

theorem long_prime_inverse :
    ∃ C : ℝ, 0<C ∧ ∀ (N q L U : ℕ) [NeZero q], 0<N → q∣N → L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → (U:ℝ)≤2*X^1026 → ∀ a : ZMod q, IsUnit a →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹)‖ ≤ C*X^995 :=
  prime_inverse_at longScale 120 (by decide) (by decide) (by decide) (by decide)

#print axioms long_prime_inverse

/-- Arithmetic of the Poisson error after multiplying by the number of
short-divisor pairs and by the dyadic block count. -/
theorem critical_inverse_block_cost (N W : ℝ) (hn : 2≤N)
    (lo : N^((1999:ℝ)/1000)≤W) (hi : W≤N^((2001:ℝ)/1000)) :
    (1+Real.log (2*W))*N^((3:ℝ)/200+2/100000+982/1000)/Real.sqrt W
      ≤ 5000*N^(-(1:ℝ)/500) := by
  have np : 0<N := by linarith
  have wp : 0<W := (Real.rpow_pos_of_pos np _).trans_le lo
  have hp : 0<Real.sqrt W := Real.sqrt_pos.mpr wp
  have growth : N^((1999:ℝ)/2000)≤Real.sqrt W := by
    refine (Real.sqrt_le_sqrt lo).trans_eq' ?_
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul np.le]; norm_num
  let ε : ℝ := 3/6250
  have ep : 0<ε := by norm_num [ε]
  have one := Real.one_le_rpow (by linarith : 1≤N) ep.le
  have lN := Real.log_le_rpow_div np.le ep
  have lW := Real.log_le_log wp hi
  rw [Real.log_rpow np] at lW
  have l2 := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  have lb : 1+Real.log (2*W) ≤ 5000*N^ε := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) wp.ne']; dsimp only [ε] at lN one ⊢; linarith
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ (5000*N^ε)*N^((3:ℝ)/200+2/100000+982/1000) := mul_le_mul_of_nonneg_right lb (Real.rpow_nonneg np.le _)
    _ = (5000*N^(-(1:ℝ)/500))*N^((1999:ℝ)/2000) := by
      simp only [mul_assoc,← Real.rpow_add np]; dsimp only [ε]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left growth (by positivity)

#print axioms critical_inverse_block_cost

end HypothesisS
