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

/-- Log-weighted discrepancy on multiples of one divisor in a cofactor row. -/
theorem marked_divisor_log {N : ℕ} (hn : 0<N) (A B q d : ℕ) (dp : 0<d) (db : d≤B)
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    let row (z : ZMod N) := ∑ n ∈ (classFactors A B q z).filter (fun n => d∣n), Real.log n
    |row u-row v|≤2*Real.log B := by
  intro row
  let G (z : ZMod N) := quotientGrid A B q d z
  have eq (z : ZMod N) : row z=(gridCount (A/q/d) (B/q/d) (q*d) z:ℝ)*Real.log d+
      ∑ a ∈ G z,Real.log a := by
    have transform := cofactor_divisor_row A B q d dp z (fun a => Real.log (a*d:ℕ))
    have factors : row z=∑ a ∈ G z, Real.log (a*d:ℕ) := by
      dsimp only [G,quotientGrid]; rw [← transform]; apply sum_congr rfl; intro n hn
      rw [Nat.div_mul_cancel (mem_filter.mp hn).2]
    rw [factors]
    have split : (∑ a ∈ G z, Real.log (a*d:ℕ))=∑ a ∈ G z,(Real.log d+Real.log a) := by
      apply sum_congr rfl; intro a ha
      have ap := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp ha).1).1
      rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast ap.ne') (by exact_mod_cast dp.ne'),add_comm]
    rw [split,sum_add_distrib,sum_const,nsmul_eq_mul]; rfl
  have dlog := Real.log_nonneg (show 1≤(d:ℝ) by exact_mod_cast dp)
  have lb := Real.log_nonneg (show 1≤(B:ℝ) by exact_mod_cast dp.trans_le db)
  have lcap : Real.log (B/q/d:ℕ)≤Real.log B := by
    by_cases zero : B/q/d=0
    · simpa [zero] using lb
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero zero)
        (by exact_mod_cast (Nat.div_le_self (B/q) d).trans (Nat.div_le_self B q))
  rw [eq u,eq v,add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg dlog]
  have count := mul_le_mul_of_nonneg_right (grid_count_difference hn (A/q/d) (B/q/d) (q*d) u v hu hv) dlog
  have logs := (log_grid_difference hn (A/q/d) (B/q/d) (q*d) u v hu hv).trans lcap
  have dcap := Real.log_le_log (show 0<(d:ℝ) by exact_mod_cast dp) (show (d:ℝ)≤B by exact_mod_cast db)
  exact (add_le_add count logs).trans (by linarith)

#print axioms marked_divisor_log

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

private lemma zeta_grid {N : ℕ} (A B q d : ℕ) (z : ZMod N) : (∑ k ∈ quotientGrid A B q d z, (ζ : ArithmeticFunction ℝ) k)=
    (gridCount (A/q/d) (B/q/d) (q*d) z : ℝ) := by
  change _ = ((quotientGrid A B q d z).card:ℝ)
  have ct : (∑ _k ∈ quotientGrid A B q d z, (1:ℝ))=((quotientGrid A B q d z).card:ℝ) := by simp
  rw [← ct]; apply sum_congr rfl; intro k hk
  have nz := ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hk).1).1).ne'
  simp [natCoe_apply,zeta_apply_ne nz]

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
      rw [zeta_grid,zeta_grid]
      have coeff := (mixed_short_coefficient T T d).1
      have cap : Real.log d≤Real.log Z := Real.log_le_log
        (by exact_mod_cast (mem_Icc.mp hd).1) (by exact_mod_cast (mem_Icc.mp hd).2.trans tz)
      exact (mul_le_mul_of_nonneg_left (grid_count_difference hn _ _ _ u v hu hv) (abs_nonneg _)).trans
        (by rw [mul_one]; exact coeff.trans cap)

/-- The prime-mark error after imposing the physical lower cutoff on the marked factor. -/
@[expose] noncomputable def bilinearMarkError (T H n : ℕ) : ℝ :=
  if H<n then ordinaryMark n-bilinearMark T n else 0

theorem classFactors_above_cutoff {N : ℕ} (A B q H : ℕ) (qp : 0<q) (z : ZMod N) :
    (classFactors A B q z).filter (fun n => H<n)=classFactors (max A (H*q)) B q z := by
  ext n; simp only [classFactors,mem_filter,mem_Ioc]
  have eq : max A (H*q)/q = max (A/q) H := by
    rcases le_total A (H*q) with h|h
    · rw [max_eq_right h,Nat.mul_div_cancel _ qp,max_eq_right]
      simpa [Nat.mul_div_cancel _ qp] using Nat.div_le_div_right (c:=q) h
    · rw [max_eq_left h,max_eq_left ((Nat.le_div_iff_mul_le qp).mpr h)]
  rw [eq,max_lt_iff]; tauto

#print axioms classFactors_above_cutoff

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
    rw [← sum_filter,classFactors_above_cutoff _ _ _ _ (qr q hq).1,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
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
private lemma large_moebius_row (N A B c T : ℕ) (hn : 0<N) (tc : T*c≤A) (ht : 1≤T)
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    let α (a : ℕ) := ∑ d ∈ a.divisors.filter (fun d => T<d), (μ d:ℝ)
    |(∑ a ∈ classFactors A B c u, α a)-(∑ a ∈ classFactors A B c v, α a)|≤T := by
  intro α
  by_cases cz : c=0
  · simp [cz,classFactors]
  have cp := Nat.pos_of_ne_zero cz
  let M := smallPart T (μ : ArithmeticFunction ℝ)
  have opposite (a : ℕ) (ha : T<a) : α a = -(M*(ζ : ArithmeticFunction ℝ)) a := by
    have full := congrArg (fun f : ArithmeticFunction ℝ => f a) (coe_moebius_mul_coe_zeta (R:=ℝ))
    have ne : a≠1 := by omega
    change ((μ : ArithmeticFunction ℝ)*(ζ : ArithmeticFunction ℝ)) a=(1:ArithmeticFunction ℝ) a at full
    rw [coe_mul_zeta_apply,one_apply_ne ne] at full
    rw [coe_mul_zeta_apply]; dsimp only [α]
    have e : (∑ d ∈ a.divisors, M d) = ∑ d ∈ a.divisors.filter (fun d => ¬ T<d), (μ d:ℝ) := by
      rw [sum_filter]; apply sum_congr rfl; intro d _
      change (if d≤T then (μ d:ℝ) else 0)=_; simp [not_lt]
    rw [e]; have split := a.divisors.sum_filter_add_sum_filter_not (fun d => T<d) (fun d => (μ d:ℝ))
    change (∑ d ∈ a.divisors, (μ d:ℝ))=0 at full
    linarith
  have reindex (z : ZMod N) : (∑ a ∈ classFactors A B c z, α a)=
      -cofactorSliceSum (fun _ => A) B {c} z ⇑(M*(ζ : ArithmeticFunction ℝ)) := by
    dsimp only [cofactorSliceSum]; rw [sum_singleton,← sum_neg_distrib]; apply sum_congr rfl
    intro a ha; exact opposite a (((Nat.le_div_iff_mul_le cp).mpr tc).trans_lt (mem_Ioc.mp (mem_filter.mp ha).1).1)
  have bound := typeI_bound (fun _ => A) B T {c} u v M (ζ : ArithmeticFunction ℝ)
    (by intro d hd; simp [M,smallPart,not_le.mpr hd]) 1 (by
      intro q _ d hd
      rw [zeta_grid,zeta_grid]
      have mu : |M d|≤1 := by
        change |if d≤T then (μ d:ℝ) else 0|≤1
        rw [ite_eq_left (mem_Icc.mp hd).2]; exact_mod_cast abs_moebius_le_one (n:=d)
      simpa using mul_le_mul mu (grid_count_difference hn _ _ _ u v hu hv) (abs_nonneg _) zero_le_one)
  rw [reindex,reindex,neg_sub_neg,abs_sub_comm]; simpa using bound

@[expose] noncomputable def bandMark (T : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ b ∈ S, if b∣n ∧ T<n/b then
    (∑ d ∈ (n/b).divisors.filter (fun d => T<d), (μ d:ℝ))*vonMangoldt b else 0

private lemma band_rows (N A B T H q : ℕ) (qp : 0<q) (S : Finset ℕ) (sp : ∀ b ∈ S,0<b) (z : ZMod N) :
    let α (a : ℕ) := ∑ d ∈ a.divisors.filter (fun d => T<d), (μ d:ℝ)
    (∑ n ∈ classFactors A B q z, if H<n then bandMark T S n else 0)=
    ∑ b ∈ S, (∑ a ∈ classFactors (max (max A (H*q)) (T*(q*b))) B (q*b) z, α a)*vonMangoldt b := by
  intro α
  let E := max A (H*q)
  rw [← sum_filter,classFactors_above_cutoff _ _ _ _ qp]
  dsimp only [bandMark]; rw [sum_comm]; apply sum_congr rfl; intro b hb
  let w (a : ℕ) := if T<a then α a*vonMangoldt b else 0
  calc
    _ = ∑ n ∈ (classFactors E B q z).filter (fun n => b∣n), w (n/b) := by
      rw [sum_filter]; apply sum_congr rfl; intro n _
      by_cases dv : b∣n <;> simp [dv,w,α]
    _ = ∑ a ∈ classFactors E B (q*b) z,w a := by
      rw [cofactor_divisor_row E B q b (sp b hb) z w]; simp only [classFactors,Nat.div_div_eq_div_mul]
    _ = _ := by
      dsimp [w]; rw [← sum_filter,classFactors_above_cutoff _ _ _ _ (Nat.mul_pos qp (sp b hb)),sum_mul]

private lemma band_prefix {N : ℕ} (hn : 0<N) (B T H q : ℕ) (ht : 1≤T) (qp : 0<q)
    (S : Finset ℕ) (bs : ∀ b ∈ S,T<b) (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v) :
    let f (n : ℕ) := if H<n then bandMark T S n else 0
    |cofactorClassSum 0 B {q} u f-cofactorClassSum 0 B {q} v f|≤T*∑ b ∈ S,vonMangoldt b := by
  intro f
  have sp (b : ℕ) (hb : b∈S) := (Nat.zero_le _).trans_lt (bs b hb)
  dsimp only [cofactorClassSum,f]; rw [sum_singleton,sum_singleton,
    band_rows N 0 B T H q qp S sp u,band_rows N 0 B T H q qp S sp v,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans; apply sum_le_sum; intro b _
  rw [← sub_mul,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  apply mul_le_mul_of_nonneg_right _ vonMangoldt_nonneg
  exact large_moebius_row N _ B (q*b) T hn (le_max_right _ _) ht u v hu hv

private lemma product_band_mass (T K : ℕ) (Q : Finset ℕ) (qp : ∀ q ∈ Q,0<q) :
    (∑ q ∈ Q, ∑ b ∈ Ioc T (K/q), vonMangoldt b) ≤ ∑ t ∈ Icc 1 K, Real.log t := by
  classical
  let D := Icc 1 K
  let f (q t : ℕ) := if q∣t then vonMangoldt (t/q) else 0
  have row (q : ℕ) (hq : q∈Q) : (∑ b ∈ Ioc T (K/q), vonMangoldt b) ≤ ∑ t ∈ D, f q t := by
    let S := Ioc T (K/q)
    have sub : S.image (fun b => b*q) ⊆ D := by
      intro t ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
      exact mem_Icc.mpr ⟨Nat.mul_pos ((Nat.zero_le _).trans_lt (mem_Ioc.mp hb).1) (qp q hq),
        (Nat.le_div_iff_mul_le (qp q hq)).mp (mem_Ioc.mp hb).2⟩
    calc
      _ = ∑ t ∈ S.image (fun b => b*q), f q t := by
        rw [sum_image (fun b _ c _ e => Nat.eq_of_mul_eq_mul_right (qp q hq) e)]
        apply sum_congr rfl; intro b _; simp [f,Nat.mul_div_cancel _ (qp q hq)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intro t _ _; dsimp [f]; split_ifs <;> simp [vonMangoldt_nonneg])
  refine (sum_le_sum row).trans ?_
  rw [sum_comm]; apply sum_le_sum; intro t ht
  dsimp only [f]; rw [← sum_filter]
  calc
    _ ≤ ∑ q ∈ t.divisors, vonMangoldt (t/q) := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; exact vonMangoldt_nonneg)
      intro q hq; exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,Nat.ne_of_gt (mem_Icc.mp ht).1⟩
    _ = _ := by rw [Nat.sum_div_divisors,vonMangoldt_sum]

/-- Tested part of the physical bilinear mark with q*b ≤ K.  The divisor b
carries von Mangoldt and the complementary divisor carries the Möbius sum. -/
@[expose] noncomputable def testedProductBand {N : ℕ} (B T H K : ℕ) (W : ℝ)
    (Q : Finset ℕ) (z : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ q ∈ Q, testedCofactorSum B W {q} z g
    (fun n => if H<n then bandMark T (Ioc T (K/q)) n else 0)

/-- Signed energy of the hyperbolic band on any set of positive cofactors. -/
theorem product_band_energy {N : ℕ} (hn : 0<N) (B T H K : ℕ) (ht : 1≤T)
    (W : ℝ) (w1 : 1≤W) (edge : 2*W≤(B+1:ℕ) ∧ ((B+1:ℕ):ℝ)≤3*W)
    (Q : Finset ℕ) (qp : ∀ q ∈ Q,0<q) (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v)
    (g h : ℝ → ℂ) (hh : MemLp h 2 volume)
    (primitive : ∀ a b, a≤b → g b-g a=∫ x in a..b,h x) (support : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖h x‖^2)≤1) :
    ‖testedProductBand B T H K W Q u g-testedProductBand B T H K W Q v g‖ ≤
      2*T*(∑ t ∈ Icc 1 K, Real.log t) := by
  dsimp only [testedProductBand]; rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Q,(2*T)*(∑ b ∈ Ioc T (K/q),vonMangoldt b) := by
      apply sum_le_sum; intro q hq
      let S := Ioc T (K/q)
      let f (n : ℕ) := if H<n then bandMark T S n else 0
      have pos : ∀ j ∈ ({q}:Finset ℕ),0<j := by simpa using qp q hq
      have bounds (j : ℕ) (_ : j≤B) :
          |cofactorClassSum 0 j {q} u f-cofactorClassSum 0 j {q} v f|≤T*∑ b ∈ S,vonMangoldt b := by
        exact band_prefix hn j T H q ht (qp q hq) S (fun _ hb => (mem_Ioc.mp hb).1) u v hu hv
      have nonneg : 0≤(T:ℝ)*∑ b ∈ S,vonMangoldt b :=
        mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => vonMangoldt_nonneg))
      exact (cofactor_energy_of_prefix B W w1 edge {q} pos u v f _ nonneg bounds g h hh primitive support unit).trans_eq
        (mul_assoc _ _ _).symm
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (product_band_mass T K Q qp) (by positivity)

#print axioms product_band_energy


/-- The complementary bilinear mark written with its von Mangoldt divisor b. -/
@[expose] noncomputable def longProductMark (T K q n : ℕ) : ℝ :=
  ∑ b ∈ n.divisors.filter (fun b => T<b ∧ T<n/b ∧ K<q*b),
    (∑ d ∈ (n/b).divisors.filter (fun d => T<d), (μ d:ℝ))*vonMangoldt b

private lemma product_partition (T K q n : ℕ) (qp : 0<q) (np : 0<n) :
    bilinearMark T n = bandMark T (Ioc T (K/q)) n + longProductMark T K q n := by
  let F (a b : ℕ) := if T<a ∧ T<b then
    (∑ d ∈ a.divisors.filter (fun d => T<d), (μ d:ℝ))*vonMangoldt b else 0
  have exchange : bilinearMark T n=∑ b ∈ n.divisors,F (n/b) b := by
    rw [← Nat.sum_divisorsAntidiagonal' F,Nat.sum_divisorsAntidiagonal F]
    simp only [bilinearMark,sum_filter,F]
  have short : bandMark T (Ioc T (K/q)) n =
      ∑ b ∈ n.divisors.filter (fun b => q*b≤K),F (n/b) b := by
    dsimp only [bandMark]; rw [← sum_filter]
    let S := (Ioc T (K/q)).filter (fun b => b∣n ∧ T<n/b)
    have eq : S=((n.divisors.filter (fun b => q*b≤K)).filter (fun b => T<n/b ∧ T<b)) := by
      ext b; simp only [S,mem_filter,mem_Ioc,Nat.mem_divisors,
        Nat.le_div_iff_mul_le qp,Nat.mul_comm b q]; have := np.ne'; tauto
    change (∑ b ∈ S,_) = _
    rw [eq,sum_filter]
  rw [exchange,short,← n.divisors.sum_filter_add_sum_filter_not (fun b => q*b≤K) (fun b => F (n/b) b)]
  congr 1
  dsimp only [longProductMark]; rw [sum_filter,sum_filter]; apply sum_congr rfl; intro b _
  dsimp only [F]; split_ifs <;> first | rfl | omega

/-- The signed replacement error, keeping only pairs with q*b > K. -/
@[expose] noncomputable def testedLongProductError {N : ℕ} (B T H K : ℕ) (W : ℝ)
    (Q : Finset ℕ) (z : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ q ∈ Q, testedCofactorSum B W {q} z g
    (fun n => if H<n then ordinaryMark n-longProductMark T K q n else 0)

private lemma tested_partition {N : ℕ} (B T H K : ℕ) (W : ℝ) (Q : Finset ℕ)
    (qp : ∀ q ∈ Q,0<q) (z : ZMod N) (g : ℝ → ℂ) :
    testedLongProductError B T H K W Q z g =
      testedCofactorSum B W Q z g (bilinearMarkError T H)+testedProductBand B T H K W Q z g := by
  simp only [testedLongProductError,testedProductBand,testedCofactorSum,sum_singleton,← sum_add_distrib]
  apply sum_congr rfl; intro q hq
  apply sum_congr rfl; intro n hn
  rw [← mul_add,← Complex.ofReal_add]
  congr 2
  have np := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
  by_cases cut : H<n
  · simp only [bilinearMarkError,cut,ite_true,product_partition T K q n (qp q hq) np]; ring
  · simp [bilinearMarkError,cut]

/-- For the physical cutoffs in the critical packet the short product band
costs at most four more inverse fifteenth powers of the dyadic logarithm. -/
theorem critical_long_product_energy (N H : ℕ) (hn : 0<N) (W : ℝ)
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
    let K := N/(T*L^16)
    let B := ⌈2*W⌉₊-1
    64≤J → Q⊆Ioc (2^k) (4*N^2/(H+1)) →
      ‖testedLongProductError B T H K W Q u g-testedLongProductError B T H K W Q v g‖/N ≤
        100/(L:ℝ)^15 := by
  intro L J k T K B big sector
  have lp : 0<L := by
    by_contra! e; have eq := Nat.eq_zero_of_le_zero e
    dsimp only [J] at big; simp [eq] at big
  have n2 : 2≤N := by
    have e : 2≤2^L := (show 2^1≤2^L from Nat.pow_le_pow_right (by decide) lp)
    exact e.trans (Nat.pow_log_le_self 2 hn.ne')
  have w1 : 1≤W := by nlinarith [show (2:ℝ)≤N by exact_mod_cast n2]
  have wp : 0<2*W := by linarith
  have edge : 2*W≤(B+1:ℕ) ∧ ((B+1:ℕ):ℝ)≤3*W := by
    have adj : B+1=⌈2*W⌉₊ := by dsimp only [B]; have := Nat.ceil_pos.mpr wp; omega
    rw [adj]; exact ⟨Nat.le_ceil _,by linarith [(Nat.ceil_lt_add_one wp.le).le]⟩
  have qp (q : ℕ) (hq : q∈Q) := (Nat.zero_le _).trans_lt (mem_Ioc.mp (sector hq)).1
  have ht : 1≤T := Nat.two_pow_pos _
  have band := product_band_energy hn B T H K ht W w1 edge Q qp u v hu hv g h hh primitive support unit
  have old := critical_rough_vaughan_energy N H hn W low high mark Q u v hu hv g h hh primitive support unit big sector
  have kn : K≤N := Nat.div_le_self _ _
  have logN : Real.log (N:ℝ)≤2*L := by
    have bound := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    have lg := Real.log_le_log (show 0<(N:ℝ) by exact_mod_cast hn)
      (show (N:ℝ)≤(2:ℝ)^(L+1) by exact_mod_cast bound.le)
    rw [Real.log_pow] at lg
    have l2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    push_cast at lg
    nlinarith [mul_nonneg (show 0≤(L:ℝ) by positivity) (show 0≤1-Real.log 2 by linarith),
      (show 1≤(L:ℝ) by exact_mod_cast lp)]
  have mass : (∑ t ∈ Icc 1 K,Real.log t)≤K*(2*L:ℝ) := calc
    _ ≤ ∑ _t ∈ Icc 1 K, (2*L:ℝ) := sum_le_sum (fun t ht' =>
      (Real.log_le_log (by exact_mod_cast (mem_Icc.mp ht').1 : 0<(t:ℝ))
        (by exact_mod_cast (mem_Icc.mp ht').2.trans kn : (t:ℝ)≤N)).trans logN)
    _ = _ := by simp [nsmul_eq_mul]
  have cap : (K:ℝ)*(T*L^16)≤N := by exact_mod_cast Nat.div_mul_le_self N (T*L^16)
  have lr : 0<(L:ℝ) := by exact_mod_cast lp
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have cost : ‖testedProductBand B T H K W Q u g-testedProductBand B T H K W Q v g‖/N≤4/(L:ℝ)^15 := by
    apply (div_le_div_iff₀ nr (pow_pos lr _)).mpr
    calc
      _ ≤ ((2*T)*(K*(2*L:ℝ)))*(L:ℝ)^15 := mul_le_mul_of_nonneg_right
        (band.trans (mul_le_mul_of_nonneg_left mass (by positivity))) (by positivity)
      _ = 4*((K:ℝ)*(T*L^16)) := by ring
      _ ≤ _ := by linarith only [cap]
  rw [tested_partition B T H K W Q qp u g,tested_partition B T H K W Q qp v g,
    add_sub_add_comm]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) nr.le).trans ?_
  rw [add_div]
  exact (add_le_add old cost).trans_eq (by ring)

#print axioms critical_long_product_energy

/-- Vaughan's two short convolution coefficients, with their support and size. -/
theorem vaughan_short_convolutions (T : ℕ) :
    ∃ c g : ArithmeticFunction ℝ, (∀ d, |c d|≤1 ∧ (T<d → c d=0)) ∧
      (∀ d, |g d|≤Real.log d ∧ (T*T<d → g d=0)) ∧
      ∀ n, T<n → vonMangoldt n=(c*ArithmeticFunction.log) n-(g*(ζ : ArithmeticFunction ℝ)) n+bilinearMark T n := by
  let c := smallPart T (μ : ArithmeticFunction ℝ)
  let g := c*smallPart T vonMangoldt
  refine ⟨c,g,?_,mixed_short_coefficient T T,?_⟩
  · intro d; change |if d≤T then (μ d:ℝ) else 0|≤1 ∧ _
    by_cases le : d≤T
    · rw [ite_eq_left le]; exact ⟨by exact_mod_cast abs_moebius_le_one (n:=d),fun h => (h.not_ge le).elim⟩
    · refine ⟨by simp [le],fun _ => ?_⟩
      change (if d≤T then (μ d:ℝ) else 0)=0; rw [ite_eq_right le]
  · intro n hn
    have id := congrArg (fun f : ArithmeticFunction ℝ => f n) (cut_vaughan T T)
    change vonMangoldt n=(if n≤T then vonMangoldt n else 0)+(c*ArithmeticFunction.log) n-
      (g*(ζ : ArithmeticFunction ℝ)) n+vaughanTail T T n at id
    simpa only [ite_eq_right hn.not_ge,zero_add,bilinear_eq] using id

#print axioms vaughan_short_convolutions

private lemma sum_norm_of_subsets (S : Finset ℕ) (f : ℕ → ℂ) (C : ℝ)
    (bound : ∀ A ⊆ S, ‖∑ i ∈ A, f i‖ ≤ C) : (∑ i ∈ S, ‖f i‖) ≤ 4*C := by
  classical
  have parts (x : ℕ → ℝ) (proj : ∀ A ⊆ S, |∑ i ∈ A, x i| ≤ C) :
      (∑ i ∈ S, |x i|) ≤ 2*C := by
    let P := S.filter (fun i => 0≤x i)
    let M := S.filter (fun i => ¬0≤x i)
    have hp := (abs_le.mp (proj P (filter_subset ..))).2
    have hm := (abs_le.mp (proj M (filter_subset ..))).1
    have sp : (∑ i ∈ P, |x i|) = ∑ i ∈ P, x i := sum_congr rfl (fun i hi => abs_of_nonneg (mem_filter.mp hi).2)
    have sm : (∑ i ∈ M, |x i|) = -(∑ i ∈ M, x i) := by
      rw [←sum_neg_distrib]; exact sum_congr rfl (fun i hi => abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2))
    have split : (∑ i ∈ P, |x i|)+(∑ i ∈ M, |x i|)=∑ i ∈ S, |x i| := sum_filter_add_sum_filter_not ..
    linarith only [hp,hm,sp,sm,split]
  calc
    _ ≤ ∑ i ∈ S, (|(f i).re|+|(f i).im|) := sum_le_sum (fun i _ => Complex.norm_le_abs_re_add_abs_im _)
    _ ≤ _ := by
      rw [sum_add_distrib]
      have re := parts (fun i => (f i).re) (fun A ha => by rw [←Complex.re_sum]; exact (Complex.abs_re_le_norm _).trans (bound A ha))
      have im := parts (fun i => (f i).im) (fun A ha => by rw [←Complex.im_sum]; exact (Complex.abs_im_le_norm _).trans (bound A ha))
      linarith

/-- Total variation across cofactor rows for one common energy test. The
proper-power loss is counted once per subset of cofactors, even when the
rows will be multiplied by different signed or complex coefficients. -/
theorem long_product_row_variation {N : ℕ} (hn : 0<N) (B U H K P : ℕ)
    (hU : 1≤U) (uH : U≤H) (uB : U*U≤B) (p1 : 1≤P) (pB : P≤B) (kB : K≤B)
    (W : ℝ) (w1 : 1≤W) (edge : 2*W≤(B+1:ℕ) ∧ ((B+1:ℕ):ℝ)≤3*W)
    (S : Finset ℕ) (qs : ∀ q∈S, 0<q ∧ q<N ∧ B/q≤P)
    (u v : ZMod N) (hu : IsUnit u) (hv : IsUnit v)
    (g h : ℝ → ℂ) (hh : MemLp h 2 volume)
    (prim : ∀ a b, a≤b → g b-g a=∫ x in a..b,h x) (supp : ∀ x, 2≤x → g x=0)
    (unit : (∫ x, ‖h x‖^2)≤1) :
    (∑ q∈S, ‖testedLongProductError B U H K W {q} u g -
      testedLongProductError B U H K W {q} v g‖) ≤
      8*(2*Real.sqrt P + S.card*(U:ℝ) + S.card*(U:ℝ)^2 + U*(K:ℝ))*Real.log B := by
  let E := (2*Real.sqrt P + S.card*(U:ℝ) + S.card*(U:ℝ)^2)*Real.log B
  have logB := Real.log_natCast_nonneg B
  have e0 : 0≤E := by dsimp [E]; positivity
  have bandMass : (∑ t∈Icc 1 K, Real.log t)≤K*Real.log B := calc
    _ ≤ ∑ _t∈Icc 1 K, Real.log B := sum_le_sum (fun t ht => Real.log_le_log
      (by exact_mod_cast (mem_Icc.mp ht).1) (by exact_mod_cast (mem_Icc.mp ht).2.trans kB))
    _ = _ := by simp [nsmul_eq_mul]
  let f q := testedLongProductError B U H K W {q} u g - testedLongProductError B U H K W {q} v g
  have row (A : Finset ℕ) (sub : A⊆S) : ‖∑ q∈A, f q‖≤2*E+2*U*(K:ℝ)*Real.log B := by
    have pos q (hq : q∈A) := (qs q (sub hq)).1
    have pre (j : ℕ) (jb : j≤B) :
        |cofactorClassSum 0 j A u (bilinearMarkError U H) - cofactorClassSum 0 j A v (bilinearMarkError U H)|≤E := by
      have raw := sharp_bilinear_error hn 0 j U H P B uH p1 (p1.trans pB) jb uB A
        (fun q hq => ⟨pos q hq,(qs q (sub hq)).2.1,(Nat.div_le_div_right jb).trans (qs q (sub hq)).2.2⟩) u v hu hv
      have logP := Real.log_le_log (by exact_mod_cast p1 : 0<(P:ℝ)) (by exact_mod_cast pB : (P:ℝ)≤B)
      have card : (A.card:ℝ)≤S.card := by exact_mod_cast card_le_card sub
      apply raw.trans
      dsimp only [E]; push_cast
      simp only [add_mul,sq]
      gcongr
    have e := cofactor_energy_of_prefix B W w1 edge A pos u v _ E e0 pre g h hh prim supp unit
    have b := product_band_energy hn B U H K hU W w1 edge A pos u v hu hv g h hh prim supp unit
    have eq : (∑ q∈A, f q) = testedLongProductError B U H K W A u g - testedLongProductError B U H K W A v g := by
      simp [f,testedLongProductError,sum_sub_distrib]
    rw [eq,tested_partition B U H K W A pos u g,tested_partition B U H K W A pos v g,add_sub_add_comm]
    exact (norm_add_le ..).trans (add_le_add e (b.trans ((mul_le_mul_of_nonneg_left bandMass (by positivity : 0≤2*(U:ℝ))).trans_eq (by ring))))
  exact (sum_norm_of_subsets S f _ row).trans_eq (by dsimp [E]; ring)

#print axioms long_product_row_variation

end HypothesisS
