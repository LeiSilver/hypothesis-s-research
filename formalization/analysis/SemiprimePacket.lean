module

public import CutSieve
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! A quadratic upper-bound sieve for the prime mark, summed over cofactor bands. -/
public section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace HypothesisS

/-- Complete an affine divisibility row by periods of its divisor. -/
private lemma affine_divisor_row_error (J a N d : ℕ) (hd : 0<d) (hc : N.Coprime d) :
    |(((range J).filter (fun j => d∣a+j*N)).card:ℝ) - (J:ℝ)/d| ≤ 1 := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let v : ZMod d := -(a:ZMod d)*(N:ZMod d)⁻¹
  have index (j : ℕ) : d∣a+j*N ↔ j ≡ v.val [MOD d] := by
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    push_cast
    have inv := ZMod.coe_mul_inv_eq_one N hc
    constructor
    · intro eq
      have e : (j:ZMod d)*N = -a := by linear_combination eq
      calc
        (j:ZMod d) = j*((N:ZMod d)*(N:ZMod d)⁻¹) := by rw [inv,mul_one]
        _ = v := by rw [← mul_assoc,e]
    · intro eq
      rw [eq]; dsimp [v]; rw [mul_right_comm,mul_assoc,inv,mul_one]; simp
  simp_rw [index]
  rw [← Nat.count_eq_card_filter_range,Nat.count_modEq_card J hd]
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have rle : (J:ℝ) - (d:ℝ) < ((J/d:ℕ):ℝ)*d := by
    have h := (Nat.lt_mul_div_succ J hd)
    have hr : (J:ℝ)<(d:ℝ)*(((J/d:ℕ):ℝ)+1) := by exact_mod_cast h
    linarith
  have low : ((J/d:ℕ):ℝ)≤(J:ℝ)/d := (le_div_iff₀ dp).mpr (by exact_mod_cast Nat.div_mul_le_self J d)
  have high : (J:ℝ)/d≤((J/d:ℕ):ℝ)+1 :=
    (div_le_iff₀ dp).mpr (by linarith)
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private lemma upper_moebius_sum (d l : ℕ) (hd : 0<d) :
    (∑ h ∈ d.divisors, if l∣h then (μ (d/h):ℝ) else 0) = if l=d then 1 else 0 := by
  by_cases ld : l∣d
  · have lp := Nat.pos_of_dvd_of_pos ld hd
    have swap := Nat.sum_div_divisors d (fun t => if l∣t then (μ (d/t):ℝ) else 0)
    have eq : (∑ h ∈ d.divisors, if l∣h then (μ (d/h):ℝ) else 0) =
        ∑ t ∈ d.divisors, if t∣d/l then (μ t:ℝ) else 0 := by
      rw [← swap]
      apply sum_congr rfl; intro h hh
      have dv := Nat.dvd_of_mem_divisors hh
      rw [Nat.div_div_self dv hd.ne']
      simp only [Nat.dvd_div_iff_mul_dvd dv,Nat.dvd_div_iff_mul_dvd ld,Nat.mul_comm l h]
    rw [eq,← sum_filter,Nat.divisors_filter_dvd_of_dvd hd.ne' (Nat.div_dvd_of_dvd ld)]
    have H := congrArg (fun f : ArithmeticFunction ℤ => f (d/l)) ArithmeticFunction.coe_zeta_mul_moebius
    simp only [coe_zeta_mul_apply,one_apply] at H
    have iff1 : d/l=1 ↔ l=d := by
      constructor
      · intro e; have := Nat.div_mul_cancel ld; rwa [e,one_mul] at this
      · rintro rfl; exact Nat.div_self hd
    simp only [iff1] at H
    split_ifs at H ⊢ <;> exact_mod_cast H
  · have ne : l≠d := fun h => ld (h ▸ dvd_rfl)
    rw [ite_eq_right ne]
    exact sum_eq_zero (fun h hh => ite_eq_right (fun dv => ld (dv.trans (Nat.dvd_of_mem_divisors hh))))

private lemma gcd_quadratic_form (R : ℕ) (H : Finset ℕ) (bound : ∀ u ∈ H, 0<u ∧ u≤R) (v : ℕ → ℝ) :
    (∑ u ∈ H, ∑ t ∈ H, v u*v t*Nat.gcd u t) =
      ∑ l ∈ Icc 1 R, (l.totient:ℝ)*(∑ u ∈ H, if l∣u then v u else 0)^2 := by
  classical
  have factors (u t : ℕ) (hu : u∈H) (ht : t∈H) :
      (Nat.gcd u t:ℝ) = ∑ l ∈ Icc 1 R, if l∣u ∧ l∣t then (l.totient:ℝ) else 0 := by
    have gp := Nat.gcd_pos_of_pos_left t (bound u hu).1
    rw [← sum_filter]
    have eq : (Icc 1 R).filter (fun l => l∣u ∧ l∣t)=(u.gcd t).divisors := by
      ext l
      rw [mem_filter,Nat.mem_divisors,← Nat.dvd_gcd_iff, and_iff_left gp.ne']
      exact ⟨And.right,fun dv => ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv gp,
        (Nat.le_of_dvd (bound u hu).1 (dv.trans (Nat.gcd_dvd_left _ _))).trans (bound u hu).2⟩,dv⟩⟩
    rw [eq]; exact_mod_cast (Nat.sum_totient _).symm
  calc
    _ = ∑ u ∈ H, ∑ t ∈ H, ∑ l ∈ Icc 1 R, (l.totient:ℝ)*(if l∣u then v u else 0)*(if l∣t then v t else 0) := by
      apply sum_congr rfl; intro u hu; apply sum_congr rfl; intro t ht
      rw [factors u t hu ht,mul_sum]; apply sum_congr rfl; intro l _
      by_cases a : l∣u <;> by_cases b : l∣t <;> simp [a,b]
      ring
    _ = _ := by
      simp_rw [sum_comm (t:=Icc 1 R)]
      apply sum_congr rfl; intro l _
      simp_rw [← mul_sum]; rw [← sum_mul,← mul_sum,sq]; ring

private lemma affine_quadratic_sieve (J a N R : ℕ) (H : Finset ℕ)
    (bound : ∀ t ∈ H, 0<t ∧ t≤R ∧ N.Coprime t) (v : ℕ → ℝ) :
    (∑ j ∈ range J, (∑ t ∈ H, if t∣a+j*N then (t:ℝ)*v t else 0)^2) ≤
      J*(∑ l ∈ Icc 1 R, (l.totient:ℝ)*(∑ t ∈ H, if l∣t then v t else 0)^2) +
        (∑ t ∈ H, |(t:ℝ)*v t|)^2 := by
  classical
  let n (j : ℕ) := a+j*N
  let F (t j : ℕ) : ℝ := if t∣n j then (t:ℝ)*v t else 0
  let b (t : ℕ) := (t:ℝ)*v t
  have pair (u : ℕ) (hu : u∈H) (t : ℕ) (ht : t∈H) :
      (∑ j ∈ range J, F u j*F t j) ≤ J*(v u*v t*Nat.gcd u t) + |b u| * |b t| := by
    let d := u.lcm t
    have dp : 0<d := Nat.lcm_pos (bound u hu).1 (bound t ht).1
    have cop : N.Coprime d := ((bound u hu).2.2.mul_right (bound t ht).2.2).of_dvd_right (Nat.lcm_dvd_mul _ _)
    let K := ((range J).filter (fun j => d∣n j)).card
    have dev : |(K:ℝ)-(J:ℝ)/d|≤1 := affine_divisor_row_error J a N d dp cop
    have reg : (∑ j ∈ range J, F u j*F t j) = (b u*b t)*(K:ℝ) := by
      dsimp only [K]; rw [← nsmul_eq_mul',← sum_const,sum_filter]
      apply sum_congr rfl; intro j _
      dsimp only [d,F,b]; simp only [Nat.lcm_dvd_iff]
      by_cases x : u∣n j <;> by_cases y : t∣n j <;> simp [x,y]
    have dens : (b u*b t)*((J:ℝ)/d)=J*(v u*v t*Nat.gcd u t) := by
      have eq : (u.gcd t:ℝ)*(d:ℝ)=(u:ℝ)*t := by exact_mod_cast Nat.gcd_mul_lcm u t
      dsimp only [b]; field_simp [show (d:ℝ)≠0 by exact_mod_cast dp.ne']; linear_combination -(v u*v t*J)*eq
    have err := mul_le_mul_of_nonneg_left dev (abs_nonneg (b u*b t))
    rw [← abs_mul, mul_one, abs_mul (b u) (b t)] at err
    rw [reg,← dens]; linarith [le_abs_self ((b u*b t)*((K:ℝ)-(J:ℝ)/d)),
      sub_eq_add_neg ((b u*b t)*(K:ℝ)) ((b u*b t)*((J:ℝ)/d)),mul_sub (b u*b t) (K:ℝ) ((J:ℝ)/d)]
  change (∑ j ∈ range J, (∑ t ∈ H, F t j)^2) ≤ _
  calc
    _ = ∑ u ∈ H, ∑ t ∈ H, ∑ j ∈ range J, F u j*F t j := by
      simp_rw [sq,sum_mul,mul_sum]
      rw [sum_comm]; apply sum_congr rfl; intro u _; rw [sum_comm]
    _ ≤ ∑ u ∈ H, ∑ t ∈ H, (J*(v u*v t*Nat.gcd u t)+|b u| * |b t|) := sum_le_sum fun u hu => sum_le_sum (pair u hu)
    _ = _ := by
      simp_rw [sum_add_distrib,← mul_sum]; rw [← sum_mul]
      rw [gcd_quadratic_form R H (fun t ht => ⟨(bound t ht).1,(bound t ht).2.1⟩) v,sq]

private def sieveIndices (R N : ℕ) := (Icc 1 R).filter (fun h => N.Coprime h)

private noncomputable def sieveInverse (S : Finset ℕ) (t : ℕ) : ℝ :=
  ∑ d ∈ S, if t∣d then (μ d:ℝ)*(μ (d/t):ℝ)/d else 0

private lemma upper_sieve_inverse (R N : ℕ) (S : Finset ℕ)
    (sub : S⊆sieveIndices R N) (l : ℕ) :
    (∑ t ∈ sieveIndices R N, if l∣t then sieveInverse S t else 0) =
      if l∈S then (μ l:ℝ)/l else 0 := by
  classical
  let H := sieveIndices R N
  have member (d : ℕ) (hd : d∈S) := mem_filter.mp (sub hd)
  have included (d : ℕ) (hd : d∈S) : d.divisors ⊆ H := by
    intro t ht
    have dv := Nat.dvd_of_mem_divisors ht
    have bounds := mem_Icc.mp (member d hd).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv bounds.1,(Nat.le_of_dvd bounds.1 dv).trans bounds.2⟩,(member d hd).2.of_dvd_right dv⟩
  calc
    _ = ∑ d ∈ S, ∑ t ∈ H, if t∣d then ((μ d:ℝ)/d)*(if l∣t then (μ (d/t):ℝ) else 0) else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro t _
      by_cases lt : l∣t
      · simp only [lt,ite_true,sieveInverse]
        apply sum_congr rfl; intro d _; by_cases td : t∣d <;> simp [td]
        ring
      · simp [lt]
    _ = ∑ d ∈ S, ((μ d:ℝ)/d)*(if l=d then 1 else 0) := by
      apply sum_congr rfl; intro d hd
      have pos := (mem_Icc.mp (member d hd).1).1
      have divs : H.filter (fun t => t∣d)=d.divisors := by
        ext t; rw [mem_filter,Nat.mem_divisors,and_iff_left (by omega : d≠0)]
        exact ⟨And.right,fun h => ⟨included d hd (Nat.mem_divisors.mpr ⟨h,by omega⟩),h⟩⟩
      rw [← sum_filter,divs,← mul_sum,upper_moebius_sum d l pos]
    _ = _ := by simp [mul_ite]

private lemma inverse_coeff_bound (R N : ℕ) (S : Finset ℕ) (sub : S⊆sieveIndices R N) (t : ℕ) :
    |(t:ℝ)*sieveInverse S t|≤S.card := by
  unfold sieveInverse; rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ S, (1:ℝ) := by
      apply sum_le_sum; intro d hd
      by_cases dv : t∣d
      · have pos := (mem_Icc.mp (mem_filter.mp (sub hd)).1).1
        have dp : (0:ℝ)<d := by exact_mod_cast pos
        have mt : |(μ d:ℝ)|≤1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
        have mh : |(μ (d/t):ℝ)|≤1 := by exact_mod_cast (abs_moebius_le_one (n:=d/t))
        rw [ite_eq_left dv,abs_mul,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos dp]
        rw [← mul_div_assoc]; apply (div_le_one dp).mpr
        calc
          _ ≤ (t:ℝ)*(1*1) := by gcongr
          _ ≤ _ := by simpa using (show (t:ℝ)≤d by exact_mod_cast Nat.le_of_dvd pos dv)
      · simp [dv]
    _ = _ := by simp

private lemma inverse_one (S : Finset ℕ) (sf : ∀ d ∈ S, Squarefree d) :
    sieveInverse S 1 = ∑ d ∈ S, 1/(d:ℝ) := by
  unfold sieveInverse; apply sum_congr rfl; intro d hd
  simp only [one_dvd,ite_true,Nat.div_one]
  rw [← sq,show (μ d:ℝ)^2=1 by exact_mod_cast moebius_sq_eq_one_of_squarefree (sf d hd)]

/-- Upper bound for primes on one affine progression in terms of a finite
sum of reciprocal squarefree moduli. -/
private lemma progression_prime_sieve (J a N R : ℕ) (hR : 0<R)
    (S : Finset ℕ) (sub : S⊆sieveIndices R N) (sf : ∀ d ∈ S, Squarefree d) :
    let G := ∑ d ∈ S, 1/(d:ℝ)
    (((range J).filter (fun j => (a+j*N).Prime ∧ R<a+j*N)).card:ℝ)*G^2 ≤
      J*G+(R:ℝ)^4 := by
  classical
  intro G
  let H := sieveIndices R N
  let P := (range J).filter (fun j => (a+j*N).Prime ∧ R<a+j*N)
  let v := sieveInverse S
  let pol (j : ℕ) := ∑ t ∈ H, if t∣a+j*N then (t:ℝ)*v t else 0
  have bound (t : ℕ) (ht : t∈H) : 0<t ∧ t≤R ∧ N.Coprime t := by
    obtain ⟨bd,cp⟩ := mem_filter.mp ht
    exact ⟨(mem_Icc.mp bd).1,(mem_Icc.mp bd).2,cp⟩
  have one : 1∈H := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hR⟩,Nat.coprime_one_right _⟩
  have eval (j : ℕ) (hj : j∈P) : pol j=G := by
    obtain ⟨prime,large⟩ := (mem_filter.mp hj).2
    dsimp only [pol]; rw [sum_eq_single 1]
    · simpa [G,v] using inverse_one S sf
    · intro t ht ne
      exact ite_eq_right (fun dv => ne ((Nat.dvd_prime prime).mp dv |>.resolve_right (by have := (bound t ht).2.1; omega)))
    · exact fun h => (h one).elim
  have Hcard : H.card≤R := by
    have c := card_le_card (filter_subset (s:=Icc 1 R) (fun t => N.Coprime t))
    simpa [H,sieveIndices] using c
  have Scard := (card_le_card sub).trans Hcard
  have err : (∑ t ∈ H, |(t:ℝ)*v t|)≤(R:ℝ)^2 := calc
    _ ≤ ∑ _t ∈ H, (S.card:ℝ) := sum_le_sum fun t _ => inverse_coeff_bound R N S sub t
    _ = (H.card:ℝ)*S.card := by simp
    _ ≤ (R:ℝ)*R := by exact_mod_cast Nat.mul_le_mul Hcard Scard
    _ = _ := by ring
  have diag : (∑ l ∈ Icc 1 R, (l.totient:ℝ)*(∑ t ∈ H, if l∣t then v t else 0)^2) ≤ G := by
    simp_rw [show ∀ l, (∑ t ∈ H, if l∣t then v t else 0) = if l∈S then (μ l:ℝ)/l else 0 from upper_sieve_inverse R N S sub]
    change _ ≤ ∑ l ∈ S, 1/(l:ℝ)
    have sI : S⊆Icc 1 R := sub.trans (filter_subset _ _)
    rw [← sum_filter_of_ne (s:=Icc 1 R) (p:=fun l => l∈S)]
    · rw [filter_mem_eq_inter,inter_eq_right.mpr sI]
      apply sum_le_sum; intro l hl
      have lp : 0<(l:ℝ) := by exact_mod_cast (mem_Icc.mp (sI hl)).1
      rw [ite_eq_left hl,div_pow,show (μ l:ℝ)^2=1 by exact_mod_cast moebius_sq_eq_one_of_squarefree (sf l hl)]
      calc
        _ ≤ (l:ℝ)*(1/l^2) := by gcongr; exact_mod_cast l.totient_le
        _ = _ := by field_simp
    · intro l _ h; by_contra no; exact h (by simp [no])
  calc
    _ = ∑ j ∈ P, (pol j)^2 := by
      rw [← nsmul_eq_mul,← sum_const]; exact sum_congr rfl fun j hj => by rw [eval j hj]
    _ ≤ ∑ j ∈ range J, (pol j)^2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := (affine_quadratic_sieve J a N R H bound v).trans (add_le_add
      (mul_le_mul_of_nonneg_left diag (by positivity))
      ((pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) err 2).trans_eq (by ring)))


private noncomputable def reciprocalMass (E : Finset ℕ) : ℝ := ∑ n ∈ E, 1/(n:ℝ)
private def cleanIndices (R : ℕ) (F : Finset ℕ) :=
  (Icc 1 R).filter (fun n => ∀ p ∈ F, ¬p∣n)

private lemma multiples_mass (E : Finset ℕ) (d : ℕ) (hd : 0<d)
    (closed : ∀ n ∈ E, d∣n → n/d∈E) :
    reciprocalMass (E.filter (d∣·)) ≤ reciprocalMass E / d := by
  classical
  let M := E.filter (d∣·)
  have de (n : ℕ) (hn : n∈M) := Nat.div_mul_cancel (mem_filter.mp hn).2
  have sub : M.image (·/d) ⊆ E := by
    intro t ht; obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    exact closed n (mem_filter.mp hn).1 (mem_filter.mp hn).2
  calc
    _ = reciprocalMass (M.image (·/d)) / d := by
      unfold reciprocalMass
      rw [sum_image (by intro n hn m hm eq; simpa only [de n hn,de m hm] using congrArg (·*d) eq)]
      rw [sum_div]; apply sum_congr rfl; intro n hn
      rw [div_div,← Nat.cast_mul,de n hn]
    _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) (by positivity)

private lemma clean_closed (R d : ℕ) (F : Finset ℕ) (n : ℕ) (hn : n∈cleanIndices R F) (dv : d∣n) :
    n/d∈cleanIndices R F := by
  obtain ⟨hi,no⟩ := mem_filter.mp hn
  obtain ⟨np,nr⟩ := mem_Icc.mp hi
  have small : n/d∣n := Nat.div_dvd_of_dvd dv
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos small np,(Nat.div_le_self _ _).trans nr⟩,
    fun p hp pd => no p hp (pd.trans small)⟩

private lemma clean_mass_lower (R : ℕ) (F : Finset ℕ) (pr : ∀ p ∈ F, p.Prime) :
    (∏ p ∈ F, (1-(p:ℝ)⁻¹))*reciprocalMass (Icc 1 R) ≤ reciprocalMass (cleanIndices R F) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [cleanIndices]
  | @insert p F np ih =>
    have prime := pr p (mem_insert_self _ _)
    let E := cleanIndices R F
    have split : cleanIndices R (insert p F)=E.filter (fun n => ¬p∣n) := by
      ext n; simp only [E,cleanIndices,mem_filter,forall_mem_insert]; tauto
    have sum := E.sum_filter_add_sum_filter_not (fun n => p∣n) (fun n : ℕ => 1/(n:ℝ))
    change reciprocalMass (E.filter (p∣·)) + reciprocalMass (E.filter (fun n => ¬p∣n))=reciprocalMass E at sum
    have cost := multiples_mass E p prime.pos (clean_closed R p F)
    have pos : (1:ℝ)≤p := by exact_mod_cast prime.pos
    have nonneg : 0≤1-(p:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ pos)
    rw [prod_insert np,split,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (fun q h => pr q (mem_insert_of_mem h))) nonneg).trans ?_
    rw [div_eq_mul_inv] at cost; linarith [mul_comm (reciprocalMass E) (p:ℝ)⁻¹]

private lemma squarefree_mass_lower (R N : ℕ) (hN : 0<N) (hr : 2≤R) :
    let S := ((Icc 1 R).filter (fun n => N.Coprime n)).filter Squarefree
    (N.totient:ℝ)/(4*N)*Real.log ((R:ℝ)+1) ≤ reciprocalMass S := by
  classical
  let E := (Icc 1 R).filter (fun n => N.Coprime n)
  have eq : E=cleanIndices R N.primeFactors := by
    ext n
    simp only [E,cleanIndices,mem_filter]
    apply and_congr_right; intro _
    constructor
    · intro cop p hp dv
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp,dv⟩ cop
    · intro h; by_contra nc
      obtain ⟨p,pr,dv,dp⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
      exact h p (Nat.mem_primeFactors.mpr ⟨pr,dv,hN.ne'⟩) dp
  have tot : (N.totient:ℝ)=(N:ℝ)*∏ p ∈ N.primeFactors, (1-(p:ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] using congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors N)
  have den : (N.totient:ℝ)/N=∏ p ∈ N.primeFactors, (1-(p:ℝ)⁻¹) := by
    rw [tot,mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne')]
  have harm : Real.log ((R:ℝ)+1)≤reciprocalMass (Icc 1 R) := by
    have H := log_add_one_le_harmonic R
    simpa only [Nat.cast_add,Nat.cast_one,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,
      Rat.cast_natCast,reciprocalMass,one_div] using H
  have baseline : (N.totient:ℝ)/N*Real.log ((R:ℝ)+1)≤reciprocalMass E := by
    refine (mul_le_mul_of_nonneg_left harm (by positivity)).trans ?_
    rw [den,eq]; exact clean_mass_lower R _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have tail2 : (∑ q ∈ Icc 2 R, 1/(q:ℝ)^2)≤3/4 := by
    rw [Icc_eq_cons_Ioc hr,sum_cons]
    have tail := sum_Ioc_inv_sq_le_sub (α:=ℝ) (by decide : (2:ℕ)≠0) hr
    simp only [one_div,Nat.cast_ofNat] at *
    linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) R)]
  let bad := E.filter (fun n => ¬Squarefree n)
  have cover (n : ℕ) (hn : n∈bad) : 1/(n:ℝ) ≤ ∑ q ∈ Icc 2 R, if q*q∣n then 1/(n:ℝ) else 0 := by
    have ns := (mem_filter.mp hn).2
    rw [Nat.squarefree_iff_prime_squarefree] at ns; push Not at ns
    obtain ⟨q,prime,dv⟩ := ns
    have i := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
    have qr : q≤R := (Nat.le_of_dvd i.1 ((dvd_mul_right _ _).trans dv)).trans i.2
    exact (show 1/(n:ℝ)=(if q*q∣n then 1/(n:ℝ) else 0) by simp [dv]).trans_le
      (single_le_sum (f:=fun a : ℕ => if a*a∣n then 1/(n:ℝ) else 0) (fun a _ => by positivity) (mem_Icc.mpr ⟨prime.two_le,qr⟩))
  have bound : reciprocalMass bad≤(3/4)*reciprocalMass E := by
    refine (sum_le_sum cover).trans ?_
    rw [sum_comm]
    calc
      _ ≤ ∑ q ∈ Icc 2 R, 1/(q:ℝ)^2*reciprocalMass E := by
        apply sum_le_sum; intro q hq
        rw [← sum_filter]
        have sub : bad.filter (q*q∣·) ⊆ E.filter (q*q∣·) := filter_subset_filter _ (filter_subset _ _)
        have ht := multiples_mass E (q*q) (Nat.mul_pos (by have := (mem_Icc.mp hq).1; omega) (by have := (mem_Icc.mp hq).1; omega))
          (by rw [eq]; exact clean_closed R _ _)
        refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans (ht.trans_eq ?_)
        push_cast; ring
      _ = _ := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right tail2 (sum_nonneg fun _ _ => by positivity)
  have parts := E.sum_filter_add_sum_filter_not Squarefree (fun n : ℕ => 1/(n:ℝ))
  change reciprocalMass (E.filter Squarefree)+reciprocalMass bad=reciprocalMass E at parts
  change _≤reciprocalMass (E.filter Squarefree)
  rw [show (N.totient:ℝ)/(4*N)*Real.log ((R:ℝ)+1)=((N.totient:ℝ)/N*Real.log ((R:ℝ)+1))/4 by ring]
  linarith

/-- A finite upper-bound sieve for primes in an affine progression of length J. -/
theorem prime_count_on_grid (J a N R : ℕ) (hn : 0<N) (hr : 2≤R) (long : R^4≤J) :
    (N.totient:ℝ)*Real.log ((R:ℝ)+1)*(((range J).filter (fun j => (a+j*N).Prime ∧ R<a+j*N)).card:ℝ)
      ≤ 8*N*J := by
  classical
  let S := (sieveIndices R N).filter Squarefree
  let G := reciprocalMass S
  let C := (((range J).filter (fun j => (a+j*N).Prime ∧ R<a+j*N)).card:ℝ)
  have h1 : 1∈S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,Nat.coprime_one_right _⟩,squarefree_one⟩
  have G1 : 1≤G := calc
    (1:ℝ) = 1/(1:ℕ) := by norm_num
    _ ≤ _ := single_le_sum (f:=fun t : ℕ => 1/(t:ℝ)) (fun _ _ => by positivity) h1
  have density := squarefree_mass_lower R N hn hr
  change (N.totient:ℝ)/(4*N)*Real.log ((R:ℝ)+1)≤G at density
  have times : (N.totient:ℝ)*Real.log ((R:ℝ)+1)≤4*N*G := by
    have den : 0<(4:ℝ)*N := by positivity
    rw [div_mul_eq_mul_div,div_le_iff₀ den] at density
    linarith
  have raw := progression_prime_sieve J a N R (by omega) S (filter_subset _ _) (fun d hd => (mem_filter.mp hd).2)
  change C*G^2≤J*G+(R:ℝ)^4 at raw
  have tail : (R:ℝ)^4≤J*G :=
    (show (R:ℝ)^4≤J by exact_mod_cast long).trans (le_mul_of_one_le_right (by positivity) G1)
  have limited : C*G≤2*J := by
    apply le_of_mul_le_mul_right (a:=G) _ (by linarith)
    nlinarith only [raw,tail]
  calc
    _ ≤ (4*N*G)*C := mul_le_mul_of_nonneg_right times (by dsimp [C]; positivity)
    _ = (4*N)*(C*G) := by ring
    _ ≤ (4*N)*(2*J) := by gcongr
    _ = _ := by ring

#print axioms prime_count_on_grid

lemma cofactor_prime_count (B N R q : ℕ) (hn : 0<N) (hr : 2≤R) (hq : 0<q)
    (u : ZMod N) (hu : IsUnit u) (E : Finset ℕ) (p : ℕ → ℕ)
    (samples : ∀ m ∈ E, m≤B ∧ (m:ZMod N)=u ∧ q*p m=m ∧ (p m).Prime ∧ R<p m ∧ N*R^4≤p m) :
    (N.totient:ℝ)*Real.log ((R:ℝ)+1)*E.card ≤ 16*(B:ℝ)/q := by
  classical
  let _ : NeZero N := ⟨hn.ne'⟩
  by_cases empty : E=∅
  · simp [empty]; positivity
  obtain ⟨m,hm⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨mb,mu,fac,_,_,ge⟩ := samples m hm
  have qc := ((ZMod.isUnit_iff_coprime m N).mp (mu ▸ hu)).of_dvd_left (show q∣m from ⟨p m,fac.symm⟩)
  let b := (u*(q:ZMod N)⁻¹).val
  let J := B/(q*N)+1
  have room : R^4*(q*N)≤B := by
    calc
      _ = q*(N*R^4) := by ring
      _ ≤ q*p m := Nat.mul_le_mul_left q ge
      _ ≤ B := fac.le.trans mb
  have qp : 0<q*N := Nat.mul_pos hq hn
  have long : R^4≤B/(q*N) := (Nat.le_div_iff_mul_le qp).mpr room
  have idx (m : ℕ) (hm : m∈E) : p m=b+(p m/N)*N := by
    obtain ⟨_,uu,pm,_,_,_⟩ := samples m hm
    have val : (p m:ZMod N)=u*(q:ZMod N)⁻¹ := by
      have prod : (p m:ZMod N)*q=u := by rw [mul_comm,← Nat.cast_mul,pm,uu]
      rw [← prod,mul_assoc,ZMod.coe_mul_inv_eq_one _ qc,mul_one]
    have rem := congrArg ZMod.val val
    simp only [ZMod.val_natCast] at rem
    change p m%N=b at rem
    rw [← rem,Nat.mul_comm (p m/N) N,Nat.mod_add_div]
  let P := (range J).filter (fun j => (b+j*N).Prime ∧ R<b+j*N)
  have ct : E.card≤P.card := card_le_card_of_injOn (s:=E) (t:=P) (fun m => p m/N) (by
    intro m hm
    obtain ⟨cap,_,eq,prime,large,_⟩ := samples m hm
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),by simpa only [← idx m hm] using And.intro prime large⟩
    apply (Nat.le_div_iff_mul_le qp).mpr
    calc
      _ = q*((p m/N)*N) := by ring
      _ ≤ q*p m := Nat.mul_le_mul_left q (Nat.div_mul_le_self _ _)
      _ ≤ B := eq.le.trans cap) (by
    intro x hx y hy eq
    have peq : p x=p y := (idx x hx).trans ((congrArg (fun j => b+j*N) eq).trans (idx y hy).symm)
    exact (samples x hx).2.2.1.symm.trans ((congrArg (q*·) peq).trans (samples y hy).2.2.1))
  have len : J*(q*N)≤2*B := by
    dsimp only [J]; rw [Nat.add_mul,one_mul]
    have dim : q*N≤B := (Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0<R) 4)).trans room
    have := Nat.div_mul_le_self B (q*N); omega
  have ctr : (E.card:ℝ)≤P.card := by exact_mod_cast ct
  have lenr : (J:ℝ)*(q*N)≤2*B := by exact_mod_cast len
  have primebound := prime_count_on_grid J b N R hn hr (long.trans (Nat.le_succ _))
  calc
    _ ≤ (N.totient:ℝ)*Real.log ((R:ℝ)+1)*P.card := mul_le_mul_of_nonneg_left ctr (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) R])))
    _ ≤ 8*N*J := primebound
    _ ≤ _ := by apply (le_div_iff₀ (by exact_mod_cast hq : 0<(q:ℝ))).mpr; linarith

#print axioms cofactor_prime_count

/-- Absolute mass of large-prime records in one unit class with any prescribed set of cofactors. -/
theorem critical_prime_cofactor_mass (B N R : ℕ) (hn : 0<N) (hb : 1<B) (hr : 2≤R) (height : B≤4*N^2)
    (u : ZMod N) (hu : IsUnit u) (A E : Finset ℕ) (p q : ℕ → ℕ) (w : ℕ → ℂ)
    (samples : ∀ m ∈ E, m≤B ∧ (m:ZMod N)=u ∧ 0<q m ∧ q m∈A ∧ q m*p m=m ∧
      (p m).Prime ∧ N*R^4≤p m ∧ ‖w m‖≤Real.log B) :
    (N.totient:ℝ)/N*(∑ m ∈ E, ‖w m‖)/Real.sqrt B ≤
      32*(Real.log B/Real.log ((R:ℝ)+1))*(∑ d ∈ A, 1/(d:ℝ)) := by
  classical
  have np : 0<(N:ℝ) := by exact_mod_cast hn
  have bp : 0<(B:ℝ) := by exact_mod_cast (by omega : 0<B)
  have rb := Real.sqrt_pos.mpr bp
  have lg : 0<Real.log ((R:ℝ)+1) := Real.log_pos (by linarith [show (2:ℝ)≤R by exact_mod_cast hr])
  have lb : 0≤Real.log B := Real.log_nonneg (by exact_mod_cast hb.le)
  have qt (d : ℕ) (_hd : d∈A) : (N.totient:ℝ)*Real.log ((R:ℝ)+1)*(E.filter (fun m => q m=d)).card≤16*(B:ℝ)/d := by
    by_cases hd : 0<d
    · apply cofactor_prime_count B N R d hn hr hd u hu _ p
      intro m h
      obtain ⟨em,eq⟩ := mem_filter.mp h
      obtain ⟨cap,unit,_,_,fac,prime,size,_⟩ := samples m em
      have r4 : R<R^4 := by simpa using Nat.pow_lt_pow_right (by omega : 1<R) (by decide : 1<4)
      exact ⟨cap,unit,eq ▸ fac,prime,r4.trans_le ((Nat.le_mul_of_pos_left _ hn).trans size),size⟩
    · have empty : E.filter (fun m => q m=d)=∅ := filter_eq_empty_iff.mpr (fun m hm eq => hd (eq ▸ (samples m hm).2.2.1))
      simp [empty]; positivity
  have count := sum_le_sum qt
  have card : (∑ d ∈ A, (E.filter (fun m => q m=d)).card)=E.card :=
    card_eq_sum_card_fiberwise (fun m hm => (samples m hm).2.2.2.1) |>.symm
  rw [← mul_sum,← Nat.cast_sum,card] at count
  have combine : (∑ d ∈ A, 16*(B:ℝ)/d)=(16*B)*(∑ d ∈ A,1/(d:ℝ)) := by rw [mul_sum]; apply sum_congr rfl; intro d _; ring
  rw [combine] at count
  have sw : (∑ m ∈ E, ‖w m‖)≤(E.card:ℝ)*Real.log B :=
    (sum_le_sum fun m hm => by
      obtain ⟨_,_,_,_,_,_,_,weight⟩ := samples m hm
      exact weight).trans_eq (by simp)
  have xy : Real.sqrt B≤2*N := Real.sqrt_le_iff.mpr ⟨by positivity,by
    have hi : (B:ℝ)≤4*(N:ℝ)^2 := by exact_mod_cast height
    linarith⟩
  let M := ∑ d ∈ A, 1/(d:ℝ)
  have mp : 0≤M := sum_nonneg fun _ _ => by positivity
  have area : (B:ℝ) ≤ (2*N)*Real.sqrt B := by
    simpa only [← sq,Real.sq_sqrt bp.le] using mul_le_mul_of_nonneg_right xy rb.le
  have main : (N.totient:ℝ)*Real.log ((R:ℝ)+1)*(∑ m ∈ E, ‖w m‖)≤16*B*M*Real.log B := calc
    _ ≤ (N.totient:ℝ)*Real.log ((R:ℝ)+1)*((E.card:ℝ)*Real.log B) := by gcongr
    _ = ((N.totient:ℝ)*Real.log ((R:ℝ)+1)*E.card)*Real.log B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right count lb
  change _≤32*(Real.log B/Real.log ((R:ℝ)+1))*M
  field_simp [np.ne',rb.ne',lg.ne']
  calc
    _ = (N.totient:ℝ)*Real.log ((R:ℝ)+1)*(∑ m ∈ E, ‖w m‖) := by ring
    _ ≤ 16*B*M*Real.log B := main
    _ ≤ 16*((2*N)*Real.sqrt B)*M*Real.log B := by gcongr
    _ = _ := by ring

#print axioms critical_prime_cofactor_mass

private lemma critical_semiprime_band (B N s : ℕ) (hn : 0<N) (hb : 1<B) (height : B≤4*N^2)
    (hs : 0<s) (gap : s+10≤Nat.log 2 N) (u : ZMod N) (hu : IsUnit u)
    (E : Finset ℕ) (p q : ℕ → ℕ) (w : ℕ → ℂ)
    (samples : ∀ m ∈ E, m≤B ∧ N^2≤2*m ∧ (m:ZMod N)=u ∧ (q m).Prime ∧
      2^s<q m ∧ q m≤2^(s+1) ∧ q m*p m=m ∧ (p m).Prime ∧ ‖w m‖≤Real.log B) :
    (N.totient:ℝ)/N*(∑ m ∈ E, ‖w m‖)/Real.sqrt B ≤
      3072*(1/(s:ℝ)+1/((Nat.log 2 N:ℝ)-s)) := by
  classical
  let L := Nat.log 2 N
  let g := L-s
  let t := (g-2)/4
  let R := 2^t
  change s+10≤L at gap
  have tp : 0<t := by dsimp [t,g]; omega
  have rp : 2≤R := by simpa using Nat.pow_le_pow_right (n:=2) (by decide) tp
  have expLo : 4*t+s+2≤L := by dsimp [t,g]; omega
  have tcap : g≤8*t := by dsimp [t,g]; omega
  have room (m : ℕ) (hm : m∈E) : N*R^4≤p m := by
    obtain ⟨_,lo,_,_,_,hi,fac,_,_⟩ := samples m hm
    have divroom : R^4*2^(s+2)≤N := calc
      _ = 2^(4*t+s+2) := by dsimp only [R]; rw [← pow_mul,← pow_add]; congr 1; omega
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) expLo
      _ ≤ N := Nat.pow_log_le_self _ hn.ne'
    have small : 2*q m≤2^(s+2) := by simpa [pow_succ (2:ℕ) (s+1),Nat.mul_comm 2] using Nat.mul_le_mul_left 2 hi
    have top : (N*R^4)*2^(s+2)≤p m*2^(s+2) := calc
      _ = N*(R^4*2^(s+2)) := by ring
      _ ≤ N*N := Nat.mul_le_mul_left _ divroom
      _ = N^2 := by ring
      _ ≤ 2*m := lo
      _ = p m*(2*q m) := (congrArg (fun n : ℕ => 2*n) fac.symm).trans (by ring)
      _ ≤ _ := Nat.mul_le_mul_left _ small
    exact Nat.le_of_mul_le_mul_right top (by positivity)
  let A := E.image q
  have hmass := critical_prime_cofactor_mass B N R hn hb rp height u hu A E p q w (by
    intro m hm; obtain ⟨mb,_,unit,prime,_,_,fac,mark,weight⟩ := samples m hm
    exact ⟨mb,unit,prime.pos,mem_image_of_mem q hm,fac,mark,room m hm,weight⟩)
  have primecost := reciprocal_dyadic_block A s hs (by
    intro d hd; obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨_,_,_,prime,lo,hi,_,_,_⟩ := samples m hm
    exact ⟨prime,lo,hi⟩)
  have mass : (∑ d ∈ A,1/(d:ℝ))≤4/(s:ℝ) := by
    have prod : 2*(∑ d ∈ A,1/(d:ℝ))=∑ d ∈ A,2/(d:ℝ) := by
      rw [mul_sum]; apply sum_congr rfl; intro d _; ring
    rw [← prod,div_eq_mul_inv] at primecost; rw [div_eq_mul_inv]; linarith
  have nbd : N≤2^(L+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
  have cap : B≤2^(3*L) := height.trans (calc
    4*N^2 ≤ 4*(2^(L+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nbd _)
    _ = 2^(2*L+4) := by rw [← pow_mul,show 2*L+4=(L+1)*2+2 by omega,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega))
  have biglog := Real.log_le_log (show 0<(B:ℝ) by exact_mod_cast (by omega : 0<B)) (show (B:ℝ)≤(2:ℝ)^(3*L) by exact_mod_cast cap)
  rw [Real.log_pow] at biglog; push_cast at biglog
  have lg : (t:ℝ)*Real.log 2≤Real.log ((R:ℝ)+1) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    dsimp only [R]; push_cast; linarith
  have gp : 0<(g:ℝ) := by exact_mod_cast (show 0<g by dsimp [g]; omega)
  have lp : 0<Real.log ((R:ℝ)+1) := Real.log_pos (by linarith [show (2:ℝ)≤R by exact_mod_cast rp])
  have ratio : Real.log B/Real.log ((R:ℝ)+1)≤24*(L:ℝ)/g := by
    apply (div_le_div_iff₀ lp gp).mpr
    have tc : (g:ℝ)≤8*t := by exact_mod_cast tcap
    calc
      _ ≤ (3*(L:ℝ)*Real.log 2)*(8*t) := mul_le_mul biglog tc gp.le (by positivity)
      _ = (24*(L:ℝ))*((t:ℝ)*Real.log 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lg (by positivity)
  refine hmass.trans ?_
  calc
    _ ≤ 32*(24*(L:ℝ)/g)*(4/(s:ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_left ratio (by norm_num)) mass
      (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by
      have sp : 0<(s:ℝ) := by exact_mod_cast hs
      have eq : (g:ℝ) = (L:ℝ)-s := Nat.cast_sub (by omega)
      change _=3072*(1/(s:ℝ)+1/((L:ℝ)-s))
      rw [← eq]; field_simp; linarith

/-- Uniform two-ended bound in the exponent of the prime cofactor. -/
theorem critical_semiprime_band_union (B N : ℕ) (hn : 0<N) (hb : 1<B) (height : B≤4*N^2)
    (u : ZMod N) (hu : IsUnit u) (T E : Finset ℕ)
    (indices : ∀ s ∈ T, 0<s ∧ s+10≤Nat.log 2 N) (p q : ℕ → ℕ) (w : ℕ → ℂ)
    (samples : ∀ m ∈ E, m≤B ∧ N^2≤2*m ∧ (m:ZMod N)=u ∧ (q m).Prime ∧
      (∃ s ∈ T, 2^s<q m ∧ q m≤2^(s+1)) ∧ q m*p m=m ∧ (p m).Prime ∧ ‖w m‖≤Real.log B) :
    (N.totient:ℝ)/N*(∑ m ∈ E, ‖w m‖)/Real.sqrt B ≤
      3072*∑ s ∈ T, (1/(s:ℝ)+1/((Nat.log 2 N:ℝ)-s)) := by
  classical
  let E' (s : ℕ) := E.filter (fun m => 2^s<q m ∧ q m≤2^(s+1))
  let c := (N.totient:ℝ)/N/Real.sqrt B
  have pos : 0≤c := by dsimp [c]; positivity
  have count (m : ℕ) (hm : m∈E) : ‖w m‖≤∑ s ∈ T, if m∈E' s then ‖w m‖ else 0 := by
    obtain ⟨s,hs,lo,hi⟩ := (samples m hm).2.2.2.2.1
    have mem : m∈E' s := mem_filter.mpr ⟨hm,lo,hi⟩
    exact (ite_eq_left (t:=‖w m‖) (e:=0) mem).symm.le.trans
      (single_le_sum (f:=fun t => if m∈E' t then ‖w m‖ else 0) (fun _ _ => by positivity) hs)
  have total : (∑ m ∈ E, ‖w m‖)≤∑ s ∈ T, ∑ m ∈ E' s, ‖w m‖ := by
    refine (sum_le_sum count).trans_eq ?_
    rw [sum_comm]; apply sum_congr rfl; intro s _
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
  calc
    _ = c*(∑ m ∈ E, ‖w m‖) := by dsimp [c]; ring
    _ ≤ c*(∑ s ∈ T, ∑ m ∈ E' s, ‖w m‖) := mul_le_mul_of_nonneg_left total pos
    _ ≤ _ := by
      rw [mul_sum,mul_sum]; apply sum_le_sum; intro s hs
      have bnd := critical_semiprime_band B N s hn hb height (indices s hs).1 (indices s hs).2 u hu (E' s) p q w (by
        intro m hm; obtain ⟨em,lo,hi⟩ := mem_filter.mp hm
        obtain ⟨mb,low,unit,prime,_,fac,mark,weight⟩ := samples m em
        exact ⟨mb,low,unit,prime,lo,hi,fac,mark,weight⟩)
      exact (show c*(∑ m ∈ E' s, ‖w m‖)=(N.totient:ℝ)/N*(∑ m ∈ E' s, ‖w m‖)/Real.sqrt B by dsimp [c]; ring).le.trans bnd

#print axioms critical_semiprime_band_union
end HypothesisS
