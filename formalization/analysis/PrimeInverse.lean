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

/-- Above T³, the part of the short convolution with d > T is itself
a clipped Type II sum. Both variables stay in the original coprimality screen. -/
theorem outer_vaughan_rows (P : InverseScale) :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (N q L U T : ℕ) [NeZero q], 2≤X → q∣N →
    X^920≤q → (q:ℝ)≤X^1000 → T*T*T≤L → L≤U → (U:ℝ)≤2*X^P.u →
    X^P.m≤((T+1:ℕ):ℝ) → (T:ℝ)≤X^234 → ∀ a : ZMod q, IsUnit a →
    ∀ (B : Finset ℕ) (w : ℕ → ℂ), (∀ d ∈ B, T<d ∧ d≤T*T ∧ d.Coprime N ∧ ‖w d‖≤1) →
    ‖∑ d ∈ B, w d * screenedInverseSum N (L/d) (U/d) (a*(d:ZMod q)⁻¹)‖≤C*X^(P.e+3) := by
  obtain ⟨C,cp,box⟩ := scaled_product_boxes_dyadic P
  refine ⟨C,cp,?_⟩
  intro X N q L U T inst x2 qN qlo qhi cube lu cap cut bound a ua B w hw
  have x1 : 1<X := by linarith
  have xp : 0<X := by linarith
  let A := (Ico (T+1) q).filter (fun k => k.Coprime N)
  have minfac (n : ℕ) (tn : T<n) : X^P.m≤(n:ℝ) := cut.trans (by exact_mod_cast tn)
  have ha (k : ℕ) (hk : k∈A) :
      X^P.m≤(k:ℝ) ∧ k<q ∧ k.Coprime q ∧ ‖(1:ℂ)‖≤1 := by
    obtain ⟨mem,co⟩ := mem_filter.mp hk
    exact ⟨minfac k (mem_Ico.mp mem).1,(mem_Ico.mp mem).2,co.coprime_dvd_right qN,by simp⟩
  have hb (d : ℕ) (hd : d∈B) :
      X^P.m≤(d:ℝ) ∧ d<q ∧ d.Coprime q ∧ ‖w d‖≤1 := by
    obtain ⟨td,dt,co,nw⟩ := hw d hd
    refine ⟨minfac d td,?_,co.coprime_dvd_right qN,nw⟩
    have lt : (d:ℝ)<q := calc
      _ ≤ (T:ℝ)*T := by exact_mod_cast dt
      _ ≤ X^234*X^234 := mul_le_mul bound bound (by positivity) (by positivity)
      _ < X^920 := by rw [←pow_add]; exact pow_lt_pow_right₀ x1 (by decide)
      _ ≤ _ := qlo
    exact_mod_cast lt
  refine le_trans (le_of_eq ?_) (box X q x2 qlo qhi L U lu cap a ua A B (fun _ => 1) w ha hb)
  congr 1
  apply sum_congr rfl; intro d hd
  obtain ⟨td,dt,_,_⟩ := hw d hd
  have dp := (Nat.zero_le T).trans_lt td
  have rows : (Ioc (L/d) (U/d)).filter (fun k => k.Coprime N) =
      A.filter (fun k => L<k*d ∧ k*d≤U) := by
    ext k
    simp only [A,mem_filter,mem_Ioc,mem_Ico,Nat.div_lt_iff_lt_mul dp,Nat.le_div_iff_mul_le dp]
    constructor
    · rintro ⟨⟨lk,ku⟩,co⟩
      refine ⟨⟨⟨?_,?_⟩,co⟩,lk,ku⟩
      · by_contra! notLarge
        have kt : k≤T := by omega
        exact lk.not_ge ((Nat.mul_le_mul kt dt).trans ((Nat.mul_comm _ _).le.trans cube))
      · by_contra! large
        have lower := mul_le_mul (qlo.trans (show (q:ℝ)≤k by exact_mod_cast large))
          (minfac d td) (by positivity) (by positivity)
        have upper := (show (k:ℝ)*d≤U by exact_mod_cast ku).trans cap
        rw [← pow_add] at lower
        have stop : 2*X^P.u≤X^(P.u+1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_right x2 (by positivity)
        exact (pow_lt_pow_right₀ x1 P.factors).not_ge (lower.trans (upper.trans stop))
    · exact fun h => ⟨h.2,h.1.2⟩
  rw [screenedInverseSum,rows,←sum_filter]
  congr 1
  apply sum_congr rfl; intro k hk
  have uk := (ZMod.isUnit_iff_coprime _ _).mpr (ha k (mem_filter.mp hk).1).2.2.1
  rw [inverseSample,ite_eq_left uk,one_mul,
    mul_comm (a*(d:ZMod q)⁻¹) (k:ZMod q)⁻¹]

#print axioms outer_vaughan_rows

private lemma critical_short_terms (P : InverseScale) (t : ℕ) (tl : 202≤t) (th : t≤234)
    (budget : t+754≤P.e+5) :
    ∃ C : ℝ, 0<C ∧ ∀ (N q L U T : ℕ) [NeZero q], 0<N → q∣N →
    ∀ (a : ZMod q), IsUnit a → ∀ c g : ArithmeticFunction ℝ,
    (∀ d, |c d|≤1 ∧ (T<d → c d=0)) →
    (∀ d, |g d|≤Real.log d ∧ (T*T<d → g d=0)) →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → T*T*T≤L → L≤U → (U:ℝ)≤2*X^P.u →
    X^P.m≤((T+1:ℕ):ℝ) → (T:ℝ)≤X^t → 0<T →
    ‖weightedInverse N L U a ⇑(c*ArithmeticFunction.log)‖+
      ‖weightedInverse N L U a ⇑(g*(ζ : ArithmeticFunction ℝ))‖≤C*X^(P.e+5) := by
  obtain ⟨C1,h1,logrows⟩ := length_log_type_one t
  obtain ⟨C2,h2,rows⟩ := length_type_one t
  obtain ⟨C3,h3,outer⟩ := outer_vaughan_rows P
  refine ⟨1065*C1+468*C2+468*C3,by positivity,?_⟩
  intro N q L U T inst hn qN a ua c g cs gs X x2 qlo cube lu cap cut tX tp
  let D (K : ℕ) := (Icc 1 K).filter (fun d => d.Coprime N)
  let coeff (d : ℕ) := a*(d:ZMod q)⁻¹
  have qp := Nat.le_of_dvd hn qN
  have xp : 1≤X := by linarith
  have xn : 0<X := by linarith
  have mono {i j : ℕ} (h : i≤j) := pow_le_pow_right₀ xp h
  have qhi : (q:ℝ)≤X^1000 := by
    have h : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
    rw [h]; exact_mod_cast qp
  have card : ((D T).card:ℝ)≤X^t :=
    (show ((D T).card:ℝ)≤T by exact_mod_cast (card_filter_le _ _).trans_eq (by simp)).trans tX
  have tx := tX.trans (mono th)
  have tt : (T:ℝ)*T≤X^468 := (mul_le_mul tx tx (by positivity) (by positivity)).trans_eq (by ring)
  have ux : (U:ℝ)≤X^1065 := cap.trans ((mul_le_mul x2 (mono P.height) (by positivity)
    (by positivity)).trans_eq (by ring))
  have lg (d k : ℕ) (dp : 0<d) (le : (d:ℝ)≤X^k) : Real.log d≤k*X := by
    have h := Real.log_le_log (by exact_mod_cast dp) le
    rw [Real.log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos xn]) (Nat.cast_nonneg _))
  have lengths : (∑ d ∈ D T,((U/d:ℕ):ℝ))≤3*q*X^t := by
    have harm := harmonic_le_one_add_log T
    rw [harmonic_eq_sum_Icc] at harm
    push_cast at harm
    have cost : 1+Real.log T≤235*X := by
      have h := lg T 234 tp tx
      push_cast at h; linarith
    have cnt : (235:ℝ)≤X^8 := (by norm_num : (235:ℝ)≤2^8).trans (pow_le_pow_left₀ (by norm_num) x2 _)
    calc
      _ ≤ ∑ d ∈ Icc 1 T,((U/d:ℕ):ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
      _ ≤ ∑ d ∈ Icc 1 T,(U:ℝ)*(d:ℝ)⁻¹ := by
        apply sum_le_sum; intro d hd
        rw [←div_eq_mul_inv]
        exact (le_div_iff₀ (show 0<(d:ℝ) by exact_mod_cast (mem_Icc.mp hd).1)).mpr
          (by exact_mod_cast Nat.div_mul_le_self U d)
      _ ≤ X^1065*(X^8*X) := by
        rw [←mul_sum]
        exact mul_le_mul ux (harm.trans (cost.trans (mul_le_mul_of_nonneg_right cnt xn.le)))
          (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ X^920*X^t := by rw [←pow_succ,←pow_add,←pow_add]; exact mono (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : X^920≤3*q) (by positivity)
  obtain ⟨cu,ce⟩ := inverse_convolution_rows N L U T qN a ua c ArithmeticFunction.log (fun d => (cs d).2)
  obtain ⟨gu,ge⟩ := inverse_convolution_rows N L U (T*T) qN a ua g (ζ : ArithmeticFunction ℝ) (fun d => (gs d).2)
  let z (d : ℕ) := screenedInverseSum N (L/d) (U/d) (coeff d)
  let logz (d : ℕ) := ∑ n ∈ (Ioc (L/d) (U/d)).filter (fun n => n.Coprime N),(Real.log n:ℂ)*inverseSample (coeff d) n
  have le1 : ‖weightedInverse N L U a ⇑(c*ArithmeticFunction.log)‖ ≤ C1*X^(t+753)*Real.log U := by
    unfold weightedInverse; rw [ce]
    change ‖∑ d ∈ D T,(c d:ℂ)*logz d‖≤_
    refine (weighted_row_norm _ _ _ 1 (fun d _ => (cs d).1)).trans ?_
    rw [one_mul]
    exact logrows N q U hn qp _ _ _ coeff cu (fun d _ => Nat.div_le_self U d) card lengths
  let B := (D (T*T)).filter (fun d => ¬d≤T)
  have sub : D T ⊆ D (T*T) := by
    intro d hd
    obtain ⟨mem,co⟩ := mem_filter.mp hd
    obtain ⟨one,dt⟩ := mem_Icc.mp mem
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨one,dt.trans (Nat.le_mul_of_pos_right T tp)⟩,co⟩
  have eq2 : weightedInverse N L U a ⇑(g*(ζ : ArithmeticFunction ℝ))=
      (∑ d ∈ D T,(g d:ℂ)*z d) + ∑ d ∈ B,(g d:ℂ)*z d := by
    have sm : (D (T*T)).filter (fun d => d≤T)=D T := by
      ext d
      exact ⟨fun hd => mem_filter.mpr ⟨mem_Icc.mpr
        ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1,(mem_filter.mp hd).2⟩,
        (mem_filter.mp (mem_filter.mp hd).1).2⟩,
        fun hd => mem_filter.mpr ⟨sub hd,(mem_Icc.mp (mem_filter.mp hd).1).2⟩⟩
    unfold weightedInverse
    dsimp only [B]
    rw [ge,←sm,sum_filter_add_sum_filter_not]
    apply sum_congr rfl; intro d _; congr 1
    apply sum_congr rfl; intro k hk
    have nz := ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hk).1).1).ne'
    simp [natCoe_apply,zeta_apply_ne nz,coeff]
  have coeffBound (d : ℕ) (hd : d∈D (T*T)) : |g d|≤468*X := by
    obtain ⟨dp,dt⟩ := mem_Icc.mp (mem_filter.mp hd).1
    simpa using (gs d).1.trans (lg d 468 dp ((show (d:ℝ)≤T*T by exact_mod_cast dt).trans tt))
  have small : ‖∑ d ∈ D T,(g d:ℂ)*z d‖ ≤ (468*X)*(C2*X^(t+753)) := by
    refine (weighted_row_norm _ _ _ _ (fun d hd => coeffBound d (sub hd))).trans ?_
    exact mul_le_mul_of_nonneg_left (rows N q hn qp _ _ _ coeff (fun d hd => gu d (sub hd)) card lengths)
      (by positivity)
  let b := 468*X
  have bp : 0<b := by dsimp [b]; positivity
  let w (d : ℕ) := (g d:ℂ)/(b:ℂ)
  have big : ‖∑ d ∈ B,(g d:ℂ)*z d‖ ≤ (468*X)*(C3*X^(P.e+3)) := by
    have eq : (∑ d ∈ B,(g d:ℂ)*z d)=(b:ℂ)*∑ d ∈ B,w d*z d := by
      rw [mul_sum]; apply sum_congr rfl; intro d _
      dsimp [w]; field_simp [show (b:ℂ)≠0 by exact_mod_cast bp.ne']
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp]
    apply mul_le_mul_of_nonneg_left _ bp.le
    refine outer X N q L U T x2 qN qlo qhi cube lu cap cut tx a ua B w ?_
    intro d hd
    obtain ⟨mem,lt⟩ := mem_filter.mp hd
    refine ⟨lt_of_not_ge lt,(mem_Icc.mp (mem_filter.mp mem).1).2,(mem_filter.mp mem).2,?_⟩
    dsimp only [w]
    rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos bp,div_le_one bp]
    exact coeffBound d mem
  have up : 0<U := (show 0<T*T*T by positivity).trans_le (cube.trans lu)
  have ext := mul_le_mul_of_nonneg_left (lg U 1065 up ux) (by positivity : 0≤C1*X^(t+753))
  rw [eq2]
  refine (add_le_add (le1.trans ext) ((norm_add_le _ _).trans (add_le_add small big))).trans ?_
  push_cast
  calc
    _ = (1065*C1+468*C2)*X^(t+754)+468*C3*X^(P.e+4) := by ring
    _ ≤ (1065*C1+468*C2)*X^(P.e+5)+468*C3*X^(P.e+5) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mono budget) (by positivity))
        (mul_le_mul_of_nonneg_left (mono (by omega)) (by positivity))
    _ = _ := by ring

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
private lemma prime_inverse_at (P : InverseScale) (t : ℕ) (tl : 202≤t) (tu : t≤234)
    (tm : P.m≤t) (budget : t+754≤P.e+5) :
    ∃ C : ℝ, 0<C ∧ ∀ (N q L U : ℕ) [NeZero q], 0<N → q∣N → L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → (U:ℝ)≤2*X^P.u → ∀ a : ZMod q, IsUnit a →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹)‖ ≤ C*X^(P.e+5) := by
  classical
  obtain ⟨C1,c1,short⟩ := critical_short_terms P t tl tu budget
  obtain ⟨C2,c2,tail⟩ := scaled_vaughan_inverse_tail_dyadic P
  refine ⟨C1+C2+2832,by positivity,?_⟩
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
  let R := T*T*T
  have tr : T≤R := (Nat.le_mul_of_pos_right T tp).trans (Nat.le_mul_of_pos_right _ tp)
  have rp := tp.trans_le tr
  have rh : (R:ℝ)≤X^702 := by
    dsimp only [R]; push_cast
    have b := th.trans (mono tu)
    calc
      _ ≤ X^234*X^234*X^234 := by gcongr
      _ = _ := by ring
  have rlog : Real.log R≤702*X := by
    have h := Real.log_le_log (by exact_mod_cast rp) rh; rw [Real.log_pow] at h
    push_cast at h; linarith [Real.log_le_sub_one_of_pos (by linarith : 0<X)]
  have smallbd : (R:ℝ)*Real.log R≤702*X^(P.e+5) := by
    have bd := mul_le_mul rh rlog (Real.log_nonneg (by exact_mod_cast rp)) (pow_nonneg xn _)
    exact bd.trans ((show X^702*(702*X)=702*X^703 by ring).le.trans (mul_le_mul_of_nonneg_left (mono (by omega)) (by norm_num)))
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
  have big : ‖∑ n ∈ I.filter (fun n => ¬n≤R), f n‖≤(C1+C2+2130)*X^(P.e+5) := by
    let H := max L R
    have rangeEq : I.filter (fun n => ¬n≤R)=(Ioc H U).filter (fun n => n.Coprime N) := by
      ext n; simp only [I,H,mem_filter,mem_Ioc,max_lt_iff]; omega
    rw [rangeEq]
    by_cases hu : H<U
    · have up : 0<U := (Nat.zero_le H).trans_lt hu
      obtain ⟨c,g,cs,gs,id⟩ := vaughan_short_convolutions T
      have k1 := short N q H U T hn qN a ua c g cs gs x2 qlo (le_max_right L R) hu.le uX tcut th tp
      have k2 := tail X N q x2 qN qlo qhi H U T hu.le uX tcut a ua
      have bd : ‖weightedInverse N H U a vonMangoldt‖≤(C1+C2)*X^(P.e+5) := by
        rw [weighted_mangoldt_split N H U T a c g (tr.trans (le_max_right L R)) id]
        refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        exact (add_le_add k1 k2).trans_eq (by ring)
      have u2 : (U:ℝ)≤X^1065 := cap.trans (by rw [show X^1065=X*X^1064 by ring]; exact mul_le_mul_of_nonneg_right x2 (pow_nonneg xn 1064))
      have sqrtU : Real.sqrt U≤X^533 := by
        rw [Real.sqrt_le_iff]; exact ⟨pow_nonneg xn _,u2.trans ((mono (by decide : 1065≤1066)).trans_eq (by ring))⟩
      have lg : Real.log U≤1065*X := by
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
      have ext := (pp.trans cost).trans ((show 2*X^533*(1065*X)=2130*X^534 by ring).le.trans
        (mul_le_mul_of_nonneg_left (mono (by omega : 534≤P.e+5)) (by norm_num)))
      exact tri.trans ((add_le_add bd ext).trans_eq (by ring))
    · rw [Ioc_eq_empty_of_le (by omega : U≤H),filter_empty,sum_empty,norm_zero]; positivity
  have small := (ordinary_short_mass N L U R a).trans smallbd
  rw [primeEq,← I.sum_filter_add_sum_filter_not (fun n => n≤R) f]
  exact (norm_add_le _ _).trans ((add_le_add small big).trans_eq (by ring))

theorem critical_prime_inverse :
    ∃ C : ℝ, 0<C ∧ ∀ (N q L U : ℕ) [NeZero q], 0<N → q∣N → L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → (U:ℝ)≤2*X^1001 → ∀ a : ZMod q, IsUnit a →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹)‖ ≤ C*X^982 :=
  prime_inverse_at criticalScale 220 (by decide) (by decide) (by decide) (by decide)

#print axioms critical_prime_inverse

theorem long_prime_inverse :
    ∃ C : ℝ, 0<C ∧ ∀ (N q L U : ℕ) [NeZero q], 0<N → q∣N → L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → (U:ℝ)≤2*X^1064 → ∀ a : ZMod q, IsUnit a →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹)‖ ≤ C*X^995 :=
  prime_inverse_at longScale 234 (by decide) (by decide) (by decide) (by decide)

#print axioms long_prime_inverse

theorem inner_prime_inverse :
    ∃ C : ℝ, 0<C ∧ ∀ (N q L U : ℕ) [NeZero q], 0<N → q∣N → L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → (U:ℝ)≤2*X^1002 → ∀ a : ZMod q, IsUnit a →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹)‖ ≤ C*X^957 :=
  prime_inverse_at ⟨202,1002,952,by decide,by decide,by decide,by decide⟩ 202
    (by decide) (by decide) (by decide) (by decide)

#print axioms inner_prime_inverse

theorem middle_prime_inverse :
    ∃ C : ℝ, 0<C ∧ ∀ (N q L U : ℕ) [NeZero q], 0<N → q∣N → L≤U →
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → X^920≤q → (U:ℝ)≤2*X^1046 → ∀ a : ZMod q, IsUnit a →
    ‖∑ p ∈ (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime N),
      (Real.log p:ℂ)*ZMod.stdAddChar (a*(p:ZMod q)⁻¹)‖ ≤ C*X^983 :=
  prime_inverse_at ⟨229,1046,978,by decide,by decide,by decide,by decide⟩ 229
    (by decide) (by decide) (by decide) (by decide)

#print axioms middle_prime_inverse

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
