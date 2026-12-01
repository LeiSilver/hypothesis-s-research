module

public import SignedCofactor

/-! Vaughan’s identity on the surviving critical cofactor range. -/
public section
open Finset ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace HypothesisS

private noncomputable def smallPart (K : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤K then f n else 0, by simp⟩

private noncomputable def vaughanTail (U V : ℕ) : ArithmeticFunction ℝ :=
  (((μ : ArithmeticFunction ℝ)-smallPart U μ)*(ζ : ArithmeticFunction ℝ))*
    (vonMangoldt-smallPart V vonMangoldt)

private lemma cut_vaughan (U V : ℕ) :
    vonMangoldt = smallPart V vonMangoldt + smallPart U μ * ArithmeticFunction.log -
      (smallPart U μ * smallPart V vonMangoldt)*(ζ : ArithmeticFunction ℝ) + vaughanTail U V := by
  let M : ArithmeticFunction ℝ := μ
  let Z : ArithmeticFunction ℝ := ζ
  let a := smallPart U M
  let b := smallPart V vonMangoldt
  have m : M*Z=1 := coe_moebius_mul_coe_zeta
  have z : Z*vonMangoldt=ArithmeticFunction.log := zeta_mul_vonMangoldt
  change vonMangoldt=b+a*ArithmeticFunction.log-(a*b)*Z+((M-a)*Z)*(vonMangoldt-b)
  rw [← z,sub_mul,m]
  ring

private lemma tail_support (U n : ℕ) (small : n≤U) :
    ((((μ : ArithmeticFunction ℝ)-smallPart U μ)*(ζ : ArithmeticFunction ℝ)) n)=0 := by
  rw [coe_mul_zeta_apply]
  apply sum_eq_zero; intro d hd
  have le := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans small
  change (μ d:ℝ)-(if d≤U then (μ d:ℝ) else 0)=0
  simp [le]

private lemma mixed_short_coefficient (U V n : ℕ) :
    |(smallPart U μ * smallPart V vonMangoldt) n| ≤ Real.log n ∧
    (U*V<n → (smallPart U μ * smallPart V vonMangoldt) n=0) := by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun d k => smallPart U (μ : ArithmeticFunction ℝ) d*smallPart V vonMangoldt k)]
  have term (d k : ℕ) : |smallPart U (μ : ArithmeticFunction ℝ) d*smallPart V vonMangoldt k|≤vonMangoldt k := by
    change |(if d≤U then (μ d:ℝ) else 0)*(if k≤V then vonMangoldt k else 0)|≤_
    split_ifs <;> simp only [mul_zero,zero_mul,abs_zero,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    · simpa using mul_le_mul_of_nonneg_right (show |(μ d:ℝ)|≤1 by exact_mod_cast abs_moebius_le_one (n:=d)) (vonMangoldt_nonneg (n:=k))
    all_goals exact vonMangoldt_nonneg
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d _ => term d (n/d))).trans_eq ?_)
    rw [Nat.sum_div_divisors, vonMangoldt_sum]
  · intro big; apply sum_eq_zero; intro d hd
    have fac := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    by_cases sm : d≤U
    · have gt : V<n/d := by
        by_contra! le; exact big.not_ge (fac ▸ Nat.mul_le_mul sm le)
      change _*(if n/d≤V then _ else 0)=0
      rw [ite_eq_right gt.not_ge,mul_zero]
    · change (if d≤U then _ else 0)*_=0
      rw [ite_eq_right sm,zero_mul]


private lemma log_grid_difference {N : ℕ} (hn : 0<N) (a b c : ℕ)
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    |(∑ k ∈ (Ioc a b).filter (fun k : ℕ => (c:ZMod N)*k=u), Real.log k)-
      (∑ k ∈ (Ioc a b).filter (fun k : ℕ => (c:ZMod N)*k=v), Real.log k)| ≤ Real.log b := by
  classical
  let f (j : ℕ) := Real.log (j:ℝ)
  let delta (j : ℕ) := f (j+1)-f j
  have positive (j : ℕ) : 0≤delta j := by
    by_cases zero : j=0
    · simp [delta,f,zero]
    · exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero zero)
        (by exact_mod_cast Nat.le_succ j))
  have tel (k : ℕ) : (∑ j ∈ range k, delta j)=f k := by
    induction k with
    | zero => simp [f]
    | succ k ih => rw [sum_range_succ,ih]; dsimp [delta]; ring
  have levels (z : ZMod N) :
      (∑ k ∈ (Ioc a b).filter (fun k : ℕ => (c:ZMod N)*k=z), Real.log k) =
        ∑ j ∈ range b, (gridCount (max a j) b c z:ℝ)*delta j := by
    let S := (Ioc a b).filter (fun k : ℕ => (c:ZMod N)*k=z)
    calc
      _ = ∑ k ∈ S, ∑ j ∈ range b, if j<k then delta j else 0 := by
        apply sum_congr rfl; intro k hk; rw [← sum_filter]
        have kb := (mem_Ioc.mp (mem_filter.mp hk).1).2
        have eq : (range b).filter (fun j => j<k)=range k := by
          ext j; simp only [mem_filter,mem_range]; omega
        rw [eq,tel]
      _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro j _; rw [← sum_filter,sum_const,nsmul_eq_mul]
        have eq : S.filter (fun k => j<k)=(Ioc (max a j) b).filter (fun k : ℕ => (c:ZMod N)*k=z) := by
          ext k; simp only [S,mem_filter,mem_Ioc,max_lt_iff]; tauto
        rw [eq]; rfl
  rw [levels u,levels v,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq (tel b))
  intro j _; rw [← sub_mul,abs_mul,abs_of_nonneg (positive j)]
  simpa using mul_le_mul_of_nonneg_right (grid_count_difference hn (max a j) b c u v hu hv) (positive j)

private lemma convolution_class_rows {N : ℕ} (A B q K : ℕ) (u : ZMod N)
    (a b : ArithmeticFunction ℝ) (short : ∀ d, K<d → a d=0) :
    (∑ n ∈ classFactors A B q u, (a*b) n) = ∑ d ∈ Icc 1 K, a d*
      ∑ k ∈ (Ioc (A/q/d) (B/q/d)).filter (fun k : ℕ => ((q*d:ℕ):ZMod N)*k=u), b k := by
  classical
  have expand (n : ℕ) (hn : 0<n) :
      (a*b) n=∑ d ∈ Icc 1 K, if d∣n then a d*b (n/d) else 0 := by
    rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun d k => a d*b k),← sum_filter]
    symm; apply sum_subset
    · intro d hd; exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩
    · intro d hd out
      have dv := Nat.dvd_of_mem_divisors hd
      have pos := Nat.pos_of_dvd_of_pos dv hn
      have big : K<d := by by_contra! le; exact out (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,le⟩,dv⟩)
      rw [short d big,zero_mul]
  calc
    _ = ∑ n ∈ classFactors A B q u, ∑ d ∈ Icc 1 K, if d∣n then a d*b (n/d) else 0 :=
      sum_congr rfl (fun n hn => expand n ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1))
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro d hd; have dp := (mem_Icc.mp hd).1
      rw [← sum_filter,mul_sum]
      exact cofactor_divisor_row A B q d dp u (fun k => a d*b k)
/-- Both factors in the bilinear part exceed the common Vaughan cutoff.
The first coefficient sums Möbius over its divisors above the cutoff. -/
@[expose] noncomputable def bilinearMark (T n : ℕ) : ℝ :=
  ∑ a ∈ n.divisors.filter (fun a => T<a ∧ T<n/a),
    (∑ d ∈ a.divisors.filter (fun d => T<d), (μ d:ℝ)) * vonMangoldt (n/a)

private lemma bilinear_eq (T n : ℕ) : vaughanTail T T n=bilinearMark T n := by
  let M : ArithmeticFunction ℝ := μ
  let C := (M-smallPart T M)*(ζ : ArithmeticFunction ℝ)
  have coeff (a : ℕ) : C a=∑ d ∈ a.divisors.filter (fun d => T<d), (μ d:ℝ) := by
    dsimp only [C]; rw [coe_mul_zeta_apply,sum_filter]
    apply sum_congr rfl; intro d _
    change (μ d:ℝ)-(if d≤T then (μ d:ℝ) else 0)=_
    by_cases hd : T<d <;> simp [not_le.mpr,not_lt.mp, *]
  change (C*(vonMangoldt-smallPart T vonMangoldt)) n=_
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => C a*(vonMangoldt-smallPart T vonMangoldt) b)]
  dsimp only [bilinearMark]; rw [sum_filter]; apply sum_congr rfl; intro a _
  change C a*(vonMangoldt (n/a)-(if n/a≤T then vonMangoldt (n/a) else 0))=_
  by_cases ha : T<a
  · by_cases hb : T<n/a
    · simp [ha,hb,not_le.mpr hb,coeff]
    · simp [ha,hb,not_lt.mp hb]
  · have zero : C a=0 := tail_support T a (not_lt.mp ha)
    simp [ha,zero]

private def quotientGrid {N : ℕ} (A B q d : ℕ) (u : ZMod N) : Finset ℕ :=
  (Ioc (A/q/d) (B/q/d)).filter (fun k : ℕ => ((q*d:ℕ):ZMod N)*k=u)

private lemma typeI_bound {N : ℕ} (lo : ℕ → ℕ) (B K : ℕ) (Q : Finset ℕ)
    (u v : ZMod N) (a b : ArithmeticFunction ℝ) (short : ∀ d, K<d → a d=0) (C : ℝ)
    (row : ∀ q ∈ Q, ∀ d ∈ Icc 1 K, |a d| *
      |(∑ k ∈ quotientGrid (lo q) B q d u, b k)-(∑ k ∈ quotientGrid (lo q) B q d v, b k)|≤C) :
    |cofactorSliceSum lo B Q u ⇑(a*b)-cofactorSliceSum lo B Q v ⇑(a*b)|≤Q.card*K*C := by
  dsimp only [cofactorSliceSum]; simp_rw [convolution_class_rows _ _ _ K _ a b short]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Q, ∑ _d ∈ Icc 1 K,C := by
      apply sum_le_sum; intro q hq; rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_); intro d hd
      rw [← mul_sub,abs_mul]; exact row q hq d hd
    _ = _ := by simp [nsmul_eq_mul]; ring

private lemma two_typeI_errors {N : ℕ} (hn : 0<N) (lo : ℕ → ℕ) (B T Z : ℕ) (height : B≤Z)
    (tz : T*T≤Z) (hz : 1≤Z) (Q : Finset ℕ) (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    let a := smallPart T (μ : ArithmeticFunction ℝ)
    let b := smallPart T vonMangoldt
    |cofactorSliceSum lo B Q u ⇑(a*ArithmeticFunction.log)-cofactorSliceSum lo B Q v ⇑(a*ArithmeticFunction.log)|≤Q.card*T*Real.log Z ∧
    |cofactorSliceSum lo B Q u ⇑((a*b)*(ζ : ArithmeticFunction ℝ))-cofactorSliceSum lo B Q v ⇑((a*b)*(ζ : ArithmeticFunction ℝ))|
      ≤Q.card*(T*T:ℕ)*Real.log Z := by
  constructor
  · apply typeI_bound
    · intro d hd; simp [smallPart,not_le.mpr hd]
    · intro q _ d hd
      have small : |smallPart T (μ : ArithmeticFunction ℝ) d|≤1 := by
        change |if d≤T then (μ d:ℝ) else 0|≤1
        rw [ite_eq_left (mem_Icc.mp hd).2]; exact_mod_cast abs_moebius_le_one (n:=d)
      have logrow := log_grid_difference hn (lo q/q/d) (B/q/d) (q*d) u v hu hv
      have cap : Real.log (B/q/d : ℕ) ≤ Real.log Z := by
        by_cases zero : B/q/d=0
        · simpa [zero] using (Real.log_nonneg (show 1≤(Z:ℝ) by exact_mod_cast hz))
        · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero zero)
          exact_mod_cast ((Nat.div_le_self (B/q) d).trans (Nat.div_le_self B q)).trans height
      exact (mul_le_mul_of_nonneg_right small (abs_nonneg _)).trans (by
        rw [one_mul]; exact logrow.trans cap)
  · apply typeI_bound
    · intro d hd; exact (mixed_short_coefficient T T d).2 hd
    · intro q _ d hd
      have ones (z : ZMod N) : (∑ k ∈ quotientGrid (lo q) B q d z, (ζ : ArithmeticFunction ℝ) k)=
          (gridCount (lo q/q/d) (B/q/d) (q*d) z : ℝ) := by
        change _ = ((quotientGrid (lo q) B q d z).card:ℝ)
        have ct : (∑ _k ∈ quotientGrid (lo q) B q d z, (1:ℝ))=((quotientGrid (lo q) B q d z).card:ℝ) := by simp
        rw [← ct]; apply sum_congr rfl; intro k hk
        have nz := ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hk).1).1).ne'
        simp [natCoe_apply,zeta_apply_ne nz]
      rw [ones,ones]
      have coeff := (mixed_short_coefficient T T d).1
      have cap : Real.log d≤Real.log Z := Real.log_le_log
        (by exact_mod_cast (mem_Icc.mp hd).1) (by exact_mod_cast (mem_Icc.mp hd).2.trans tz)
      exact (mul_le_mul_of_nonneg_left (grid_count_difference hn _ _ _ u v hu hv) (abs_nonneg _)).trans
        (by rw [mul_one]; exact coeff.trans cap)

/-- The prime-mark error after imposing the physical lower cutoff on the marked factor. -/
@[expose] noncomputable def bilinearMarkError (T H n : ℕ) : ℝ :=
  if H<n then ordinaryMark n-bilinearMark T n else 0

private lemma above_cutoff {N : ℕ} (A B q H : ℕ) (qp : 0<q) (z : ZMod N) :
    (classFactors A B q z).filter (fun n => H<n)=classFactors (max A (H*q)) B q z := by
  ext n; simp only [classFactors,mem_filter,mem_Ioc]
  have eq : max A (H*q)/q = max (A/q) H := by
    rcases le_total A (H*q) with h|h
    · rw [max_eq_right h,Nat.mul_div_cancel _ qp,max_eq_right]
      simpa [Nat.mul_div_cancel _ qp] using Nat.div_le_div_right (c:=q) h
    · rw [max_eq_left h,max_eq_left ((Nat.le_div_iff_mul_le qp).mpr h)]
  rw [eq,max_lt_iff]; tauto

private lemma sharp_bilinear_error {N : ℕ} (hn : 0<N) (A B T H X Z : ℕ) (ht : T≤H)
    (hx : 1≤X) (hz : 1≤Z) (height : B≤Z) (tz : T*T≤Z)
    (Q : Finset ℕ) (qr : ∀ q ∈ Q, 0<q ∧ q<N ∧ B/q≤X) (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    |cofactorClassSum A B Q u (bilinearMarkError T H)-cofactorClassSum A B Q v (bilinearMarkError T H)| ≤
      2*Real.sqrt X*Real.log X + Q.card*T*Real.log Z + Q.card*(T*T:ℕ)*Real.log Z := by
  let lo (q : ℕ) := max A (H*q)
  let L := smallPart T (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log
  let C := (smallPart T (μ : ArithmeticFunction ℝ)*smallPart T vonMangoldt)*(ζ : ArithmeticFunction ℝ)
  let S (z : ZMod N) := cofactorSliceSum lo B Q z
  have split (z : ZMod N) : cofactorClassSum A B Q z (bilinearMarkError T H) =
      S z ordinaryMark-S z vonMangoldt+S z L-S z C := by
    dsimp only [cofactorClassSum,bilinearMarkError,S,cofactorSliceSum]
    rw [← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro q hq
    rw [← sum_filter,above_cutoff _ _ _ _ (qr q hq).1,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro n hn'
    have top := (mem_Ioc.mp (mem_filter.mp hn').1).1
    have bound : H≤lo q/q := (Nat.le_div_iff_mul_le (qr q hq).1).mpr (le_max_right _ _)
    have big := ht.trans_lt (bound.trans_lt top)
    have id := congrArg (fun f : ArithmeticFunction ℝ => f n) (cut_vaughan T T)
    change vonMangoldt n=(if n≤T then vonMangoldt n else 0)+L n-C n+vaughanTail T T n at id
    rw [ite_eq_right big.not_ge,zero_add,bilinear_eq] at id; linarith
  have pp (z : ZMod N) (unit : IsUnit z) : 0≤S z vonMangoldt-S z ordinaryMark ∧
      S z vonMangoldt-S z ordinaryMark≤2*Real.sqrt X*Real.log X :=
    cofactor_prime_power_loss hn lo B X hx Q (fun q hq => (qr q hq).2) z unit
  obtain ⟨l,c⟩ := two_typeI_errors hn lo B T Z height tz hz Q u v hu hv
  change |S u L-S v L|≤_ at l
  change |S u C-S v C|≤_ at c
  rw [abs_le] at l c ⊢
  rw [split,split]
  constructor <;> linarith only [(pp u hu).1,(pp u hu).2,(pp v hv).1,(pp v hv).2,l.1,l.2,c.1,c.2]


/-- Critical prefix comparison with both factors of the surviving mark above T.
The cutoff H on the original prime is kept in both sums. -/
theorem critical_vaughan_prefix (N R T H A B : ℕ) (hr : 1≤R) (rn : R≤N)
    (ht : 2≤T) (tn : T≤N) (cut : N*T^4≤H) (height : B≤4*N^2)
    (Q : Finset ℕ) (sector : Q⊆Ioc (R^2) (4*N^2/(H+1)))
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    |cofactorClassSum A B Q u (bilinearMarkError T H)-cofactorClassSum A B Q v (bilinearMarkError T H)| ≤
      (4*(N:ℝ)/R + 8*(N:ℝ)/(T:ℝ)^2)*Real.log (4*(N:ℝ)^2) := by
  let Z := 4*N^2
  let X := Z/R^2
  have hn : 0<N := hr.trans rn
  have hp : 0<H+1 := Nat.succ_pos H
  have tt : 4<T^4 := (show 4<2^4 by decide).trans_le (Nat.pow_le_pow_left ht 4)
  have t4 := Nat.le_self_pow (by decide : (4:ℕ)≠0) T
  have th : T≤H := t4.trans ((Nat.le_mul_of_pos_left _ hn).trans cut)
  have hz : 1≤Z := by dsimp [Z]; nlinarith
  have tz : T*T≤Z := by dsimp [Z]; nlinarith [Nat.mul_le_mul tn tn]
  have hx : 1≤X := (Nat.le_div_iff_mul_le (pow_pos hr 2)).mpr (by
    dsimp [Z]; simpa using (Nat.pow_le_pow_left rn 2).trans (by omega : N^2≤4*N^2))
  have count (a : ℕ) (le : a≤Z/(H+1)) : a*T^4≤4*N := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      a*T^4*N = a*(N*T^4) := by ring
      _ ≤ a*(H+1) := Nat.mul_le_mul_left _ (cut.trans (Nat.le_succ _))
      _ ≤ Z := (Nat.le_div_iff_mul_le hp).mp le
      _ = _ := by dsimp [Z]; ring
  have qr (q : ℕ) (hq : q∈Q) : 0<q ∧ q<N ∧ B/q≤X := by
    obtain ⟨lo,up⟩ := mem_Ioc.mp (sector hq)
    refine ⟨(Nat.zero_le _).trans_lt lo,?_,(Nat.div_le_div_right height).trans (Nat.div_le_div_left lo.le (pow_pos hr 2))⟩
    have bound := count q up
    by_contra! ge
    have := (Nat.mul_lt_mul_of_pos_left tt hn).trans_le (Nat.mul_le_mul_right (T^4) ge)
    nlinarith only [bound,this]
  have card : Q.card≤Z/(H+1) := (card_le_card sector).trans (by simp [Z])
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have rr : 0<(R:ℝ) := by exact_mod_cast hr
  have tr : 0<(T:ℝ) := by exact_mod_cast (by omega : 0<T)
  have root : Real.sqrt X≤2*(N:ℝ)/R := by
    apply (le_div_iff₀ rr).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have cap : (X:ℝ)*(R:ℝ)^2≤4*(N:ℝ)^2 := by exact_mod_cast Nat.div_mul_le_self Z (R^2)
    nlinarith only [cap]
  have coeff : (Q.card:ℝ)*(T:ℝ)^2≤4*(N:ℝ)/(T:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos tr)).mpr
    have bound : (Q.card:ℝ)*(T:ℝ)^4≤4*(N:ℝ) := by exact_mod_cast count Q.card card
    nlinarith only [bound]
  have small : (Q.card:ℝ)*T≤4*(N:ℝ)/(T:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_self_pow (by decide : (2:ℕ)≠0) T) (Nat.cast_nonneg Q.card)).trans coeff
  have logX : Real.log X≤Real.log Z := Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast Nat.div_le_self Z (R^2))
  have logZ := Real.log_nonneg (show 1≤(Z:ℝ) by exact_mod_cast hz)
  have raw := sharp_bilinear_error hn A B T H X Z th hx hz height tz Q qr u v hu hv
  refine raw.trans ?_
  calc
    _ ≤ 2*(2*(N:ℝ)/R)*Real.log Z + (4*(N:ℝ)/(T:ℝ)^2)*Real.log Z + (4*(N:ℝ)/(T:ℝ)^2)*Real.log Z := by
      refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_right small logZ)) ?_
      · exact mul_le_mul (mul_le_mul_of_nonneg_left root (by norm_num)) logX
          (Real.log_nonneg (by exact_mod_cast hx)) (by positivity)
      · apply mul_le_mul_of_nonneg_right _ logZ; push_cast; simpa [sq] using coeff
    _ = _ := by dsimp [Z]; push_cast; ring

#print axioms critical_vaughan_prefix

/-- The bilinear reduction in the first-derivative norm of the actual mixed packet. -/
theorem critical_vaughan_energy (N R T H : ℕ) (hr : 1≤R) (rn : R≤N) (ht : 2≤T) (tn : T≤N)
    (cut : N*T^4≤H) (W : ℝ) (low : (N:ℝ)^2≤2*W) (high : 2*W≤4*(N:ℝ)^2+1)
    (Q : Finset ℕ) (sector : Q⊆Ioc (R^2) (4*N^2/(H+1)))
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) (g h : ℝ → ℂ) (hh : MemLp h 2 volume)
    (primitive : ∀ a b, a≤b → g b-g a=∫ x in a..b,h x) (support : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖h x‖^2)≤1) :
    ‖testedCofactorSum (⌈2*W⌉₊-1) W Q u g (bilinearMarkError T H)-
      testedCofactorSum (⌈2*W⌉₊-1) W Q v g (bilinearMarkError T H)‖/N ≤
      (8/(R:ℝ)+16/(T:ℝ)^2)*Real.log (4*(N:ℝ)^2) := by
  have hn : 0<N := hr.trans rn
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have w1 : 1≤W := by nlinarith [show (2:ℝ)≤N by exact_mod_cast ht.trans tn]
  have posW : 0<2*W := by linarith
  have adj : ⌈2*W⌉₊-1+1=⌈2*W⌉₊ := by have := Nat.ceil_pos.mpr posW; omega
  have height : ⌈2*W⌉₊-1≤4*N^2 := by
    have z : ⌈2*W⌉₊≤4*N^2+1 := Nat.ceil_le.mpr (by push_cast; exact high)
    omega
  have logZ : 0≤Real.log (4*(N:ℝ)^2) := Real.log_nonneg (by exact_mod_cast (by nlinarith : 1≤4*N^2))
  have bound := cofactor_energy_of_prefix (⌈2*W⌉₊-1) W w1 (by
    rw [adj]; exact ⟨Nat.le_ceil _,by linarith [(Nat.ceil_lt_add_one posW.le).le]⟩) Q (fun q hq => (Nat.zero_le _).trans_lt (mem_Ioc.mp (sector hq)).1)
    u v (bilinearMarkError T H) ((4*N/R+8*N/(T:ℝ)^2)*Real.log (4*(N:ℝ)^2)) (by positivity) (by
      intro j hj
      exact critical_vaughan_prefix N R T H 0 j hr rn ht tn cut (hj.trans height) Q sector u v hu hv)
    g h hh primitive support unit
  apply (div_le_iff₀ nr).mpr
  exact bound.trans_eq (by ring)

#print axioms critical_vaughan_energy
set_option exponentiation.threshold 100000 in
/-- The actual roughness and prime thresholds of the critical mixed packet.
The comparison covers any set of surviving cofactors, including composite ones. -/
theorem critical_rough_vaughan_energy (N H : ℕ) (hn : 0<N) (W : ℝ)
    (low : (N:ℝ)^2≤2*W) (high : 2*W≤4*(N:ℝ)^2+1)
    (mark : ⌊(N:ℝ)^((1:ℝ)/100000)*Real.sqrt W⌋₊≤H)
    (Q : Finset ℕ) (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v)
    (g h : ℝ → ℂ) (hh : MemLp h 2 volume)
    (primitive : ∀ a b, a≤b → g b-g a=∫ x in a..b,h x) (support : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖h x‖^2)≤1) :
    let L := Nat.log 2 N
    let J := Nat.log 2 L+1
    let k := L/(3200000*J)
    let T := 2^(L/400000-1)
    64≤J → Q⊆Ioc (2^k) (4*N^2/(H+1)) →
      ‖testedCofactorSum (⌈2*W⌉₊-1) W Q u g (bilinearMarkError T H)-
        testedCofactorSum (⌈2*W⌉₊-1) W Q v g (bilinearMarkError T H)‖/N ≤ 96/(L:ℝ)^15 := by
  intro L J k T big sector
  let R := 2^(k/2)
  have lp : 0<L := by
    by_contra! e; have eq := Nat.eq_zero_of_le_zero e
    dsimp only [J] at big; simp [eq] at big
  have jp : 0<J := Nat.succ_pos _
  have grow (j : ℕ) (lower : 63≤j) : 102400000*(j+1)^2≤2^j := by
    induction j,lower using Nat.le_induction with
    | base => norm_num
    | succ j lower ih =>
      rw [pow_succ (2:ℕ) j]
      have jj : (j+1+1)^2≤2*(j+1)^2 := by nlinarith [Nat.mul_le_mul lower lower]
      nlinarith only [ih,jj]
  have budget : 32*J≤k := (Nat.le_div_iff_mul_le (by positivity)).mpr (calc
    (32*J)*(3200000*J) = 102400000*J^2 := by ring
    _ ≤ 2^(Nat.log 2 L) := grow _ (by dsimp [J] at big; omega)
    _ ≤ L := Nat.pow_log_le_self 2 lp.ne')
  have radius : R^2≤2^k := by
    dsimp [R]; rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
  have kcap : k≤L/400000 := Nat.div_le_div_left (by omega : 400000≤3200000*J) (by decide)
  have rt : R≤T := Nat.pow_le_pow_right (by decide) (by omega : k/2≤L/400000-1)
  have rt2 : 2≤R := (show 2^1≤2^(k/2) from Nat.pow_le_pow_right (by decide) (by omega))
  have tn : T≤N := (Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (Nat.div_le_self L 400000))).trans (Nat.pow_log_le_self 2 hn.ne')
  have cap : (2*T^4)^100000≤N := by
    have expCap : (1+4*(L/400000-1))*100000≤L := by omega
    calc
      _ = 2^((1+4*(L/400000-1))*100000) := by
        dsimp only [T]; rw [pow_mul,pow_add,Nat.mul_comm 4 (L/400000-1),pow_mul]; rfl
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) expCap
      _ ≤ _ := Nat.pow_log_le_self 2 hn.ne'
  have root : 2*(T:ℝ)^4 ≤ (N:ℝ)^((1:ℝ)/100000) := calc
    _ = ((2*(T:ℝ)^4)^100000)^((1:ℝ)/100000) := by
      rw [← Real.rpow_natCast (2*(T:ℝ)^4) 100000,← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast cap) (by norm_num)
  have wp : 0≤W := by nlinarith [sq_nonneg (N:ℝ)]
  have wroot : (N:ℝ)/2≤Real.sqrt W := (Real.le_sqrt (by positivity) wp).mpr (by nlinarith [sq_nonneg (N:ℝ)])
  have cut : N*T^4≤H := (Nat.le_floor (by
    push_cast; nlinarith only [mul_le_mul root wroot (by positivity) (by positivity)])).trans mark
  have qs : Q⊆Ioc (R^2) (4*N^2/(H+1)) := fun q hq =>
    mem_Ioc.mpr ⟨radius.trans_lt (mem_Ioc.mp (sector hq)).1,(mem_Ioc.mp (sector hq)).2⟩
  have raw := critical_vaughan_energy N R T H (by omega) (rt.trans tn) (rt2.trans rt) tn cut W low high Q qs
    u v hu hv g h hh primitive support unit
  have radius_large : L^16≤R := calc
    _ ≤ (2^J)^16 := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) L).le _
    _ ≤ R := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have tr : L^16≤T^2 := radius_large.trans (rt.trans (Nat.le_self_pow (by decide) T))
  have lr : 0<(L:ℝ) := by exact_mod_cast lp
  have largeL : 2≤L := by omega
  have logZ : Real.log (4*(N:ℝ)^2)≤4*L := by
    have ub : 4*N^2≤2^(2*L+4) := calc
      _ ≤ 4*(2^(L+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le _)
      _ = _ := by rw [← pow_mul,show 2*L+4=(L+1)*2+2 by omega,pow_add]; ring
    have lg := Real.log_le_log (by positivity : 0<4*(N:ℝ)^2) (show 4*(N:ℝ)^2≤(2:ℝ)^(2*L+4) by exact_mod_cast ub)
    rw [Real.log_pow] at lg
    have l2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact lg.trans ((mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (2*L+4))).trans (by rw [mul_one]; exact_mod_cast (by omega : 2*L+4≤4*L)))
  refine raw.trans ?_
  calc
    _ ≤ (8/(L:ℝ)^16+16/(L:ℝ)^16)*(4*L) := by
      refine mul_le_mul (add_le_add ?_ ?_) logZ (Real.log_nonneg (by exact_mod_cast (by nlinarith : 1≤4*N^2))) (by positivity)
      · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast radius_large)
      · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast tr)
    _ = _ := by field_simp; ring

#print axioms critical_rough_vaughan_energy
end HypothesisS
