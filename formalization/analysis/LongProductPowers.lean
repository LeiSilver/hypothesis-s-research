module
public import CriticalLongProduct
public import Mathlib.Analysis.PSeries

/-! Large prime powers dividing a physical product of the untwisted packet. -/
public section
open Finset Filter MeasureTheory ArithmeticFunction
open scoped Classical
namespace HypothesisS

@[expose] def largePrimePowerDivisor (R : ℝ) (m : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 2≤k ∧ R<(p:ℝ)^k ∧ p^k∣m

private lemma reciprocal_power {p k : ℕ} {r : ℝ} (pp : 0<p) (k2 : 2≤k)
    (rp : 0<r) (big : r^118<(p:ℝ)^k) :
    1/((p:ℝ)^k) ≤ (1/(p:ℝ)^((60:ℝ)/59))/r^58 := by
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have p1 : 1≤(p:ℝ) := by exact_mod_cast pp
  have a := Real.rpow_le_rpow (pow_nonneg rp.le 118) big.le (by norm_num : 0≤(29:ℝ)/59)
  rw [←Real.rpow_natCast r 118,←Real.rpow_mul rp.le] at a
  norm_num at a
  have b := Real.rpow_le_rpow (sq_nonneg (p:ℝ)) (pow_le_pow_right₀ p1 k2) (by norm_num : 0≤(30:ℝ)/59)
  rw [←Real.rpow_natCast (p:ℝ) 2,←Real.rpow_mul pr.le] at b
  norm_num at b
  have bound : r^58*(p:ℝ)^((60:ℝ)/59)≤(p:ℝ)^k := calc
    _ ≤ ((p:ℝ)^k)^((29:ℝ)/59)*((p:ℝ)^k)^((30:ℝ)/59) := mul_le_mul a b (Real.rpow_nonneg pr.le _) (by positivity)
    _ = _ := by rw [←Real.rpow_add (pow_pos pr _)]; norm_num
  rw [div_div, mul_comm ((p:ℝ)^((60:ℝ)/59))]
  exact one_div_le_one_div_of_le (by positivity) bound

/-- Number of products in one unit class having any prime-power divisor above
the cutoff, with exponent at least two. A product is counted once. -/
theorem critical_large_power_products :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    2≤X → 2≤r → X^1999≤W → W≤X^2001 →
    ∀ (z : ZMod N), IsUnit z → ∀ E : Finset ℕ,
    (∀ m∈E, 0<m ∧ m≤⌊2*W⌋₊ ∧ (m:ZMod N)=z ∧ largePrimePowerDivisor (r^118) m) →
    (E.card:ℝ)/Real.sqrt W≤C/r^7 := by
  classical
  let f (p : ℕ) := 1/(p:ℝ)^((60:ℝ)/59)
  let A := ∑' p, f p
  have sumf : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have f0 p : 0≤f p := by dsimp [f]; positivity
  have a0 : 0≤A := tsum_nonneg f0
  refine ⟨800800*A+20000000,by positivity,?_⟩
  intro N inst W X r x2 r2 wl wh z hz E data
  let B := ⌊2*W⌋₊
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have rp : 0<r := by linarith
  have r1 : 1≤r := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have nn : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have rx : r^100=X := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
  have wp := (pow_pos xp _).trans_le wl
  have sp := Real.sqrt_pos.mpr wp
  have bw : (B:ℝ)≤2*W := Nat.floor_le (by positivity)
  have bp : 1≤B := Nat.le_floor (by push_cast; linarith only [one_le_pow₀ x1 (n:=1999),wl])
  have blog : Real.log B≤200200*r := by
    have bc : (B:ℝ)≤X^2002 := bw.trans ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring))
    have l := Real.log_le_log (by exact_mod_cast bp : 0<(B:ℝ)) bc
    rw [Real.log_pow] at l; push_cast at l
    have h := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/100)
    change Real.log X≤r/(1/100) at h; linarith
  have hfloor : ∀ m∈E, ∃ a : ℕ × ℕ, a.1.Prime ∧ 2≤a.2 ∧ r^118<(a.1:ℝ)^a.2 ∧ a.1^a.2∣m := by
    intro m hm; obtain ⟨p,k,pr,k2,hi,dv⟩ := (data m hm).2.2.2
    exact ⟨(p,k),pr,k2,hi,dv⟩
  let code m := if h : m∈E then (hfloor m h).choose else (0,0)
  have dec m (hm : m∈E) : (code m).1.Prime ∧ 2≤(code m).2 ∧ r^118<((code m).1:ℝ)^(code m).2 ∧ (code m).1^(code m).2∣m := by
    simpa only [code,dite_eq_left hm] using (hfloor m hm).choose_spec
  let S := E.image code
  let D (a : ℕ × ℕ) := a.1^a.2
  let V a := E.filter (fun m => code m=a)
  have has (a) (ha : a∈S) : ∃ m∈E, code m=a := mem_image.mp ha
  let m₀ a := if h : a∈S then (has a h).choose else 0
  have sample a (ha : a∈S) : m₀ a∈E ∧ code (m₀ a)=a := by
    simpa only [m₀,dite_eq_left ha] using (has a ha).choose_spec
  have prop a (ha : a∈S) : a.1.Prime ∧ 2≤a.2 ∧ r^118<(a.1:ℝ)^a.2 ∧ D a∣m₀ a := by
    have d := dec _ (sample a ha).1
    rwa [(sample a ha).2] at d
  have pos a (ha : a∈S) : 0<D a := pow_pos (prop a ha).1.pos _
  have powB a (ha : a∈S) : D a≤B := (Nat.le_of_dvd (data _ (sample a ha).1).1 (prop a ha).2.2.2).trans (data _ (sample a ha).1).2.1
  -- The endpoint of each progression costs only one representative power.
  have first := critical_proper_power_tail W z hz S (fun a => m₀ a/D a) (fun _ => 1) x2 wl wh (by
    intro a ha
    obtain ⟨pr,k2,_,dvd⟩ := prop a ha
    obtain ⟨mp,mb,modEq,_⟩ := data _ (sample a ha).1
    have eq := Nat.mul_div_cancel' dvd
    refine ⟨pr,k2,Nat.div_pos (Nat.le_of_dvd mp dvd) (pos a ha),?_,?_,by simp⟩
    · have e : (a.1:ℝ)^a.2*(m₀ a/D a:ℕ)=(m₀ a:ℝ) := by exact_mod_cast eq
      rw [e]; exact (by exact_mod_cast mb : (m₀ a:ℝ)≤B).trans bw
    · simpa only [D,Nat.cast_mul,Nat.cast_pow] using (congrArg (fun m : ℕ => (m:ZMod N)) eq).trans modEq)
  have log2 : (1:ℝ)/2≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at h; linarith
  have mass : (S.card:ℝ)*(1/2:ℝ)≤∑ a∈S, ‖(Real.log a.1:ℂ)*(1:ℂ)‖ := calc
    _ = ∑ _a∈S,(1/2:ℝ) := by simp [nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun a ha => by
      simp only [mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact log2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (prop a ha).1.two_le)))
  have endpt : (S.card:ℝ)≤20000000/r^7*Real.sqrt W := by
    have large : r^7≤X^107 := (pow_le_pow_right₀ r1 (by decide : 7≤100)).trans (rx.le.trans (le_self_pow₀ x1 (by decide)))
    have e := ((div_le_iff₀ sp).mp first).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤10000000) (pow_pos rp 7) large) sp.le)
    calc
      _ = 2*((S.card:ℝ)*(1/2:ℝ)) := by ring
      _ ≤ 2*(10000000/r^7*Real.sqrt W) := mul_le_mul_of_nonneg_left (mass.trans e) (by norm_num)
      _ = _ := by ring
  -- Sum the inverse powers over prime bases, with the exponent bounded by log B.
  let H := ⌊400400*r⌋₊
  have rect : S⊆(Icc 1 B) ×ˢ (Icc 1 H) := by
    intro a ha; obtain ⟨pr,k2,_,_⟩ := prop a ha
    have pb := (Nat.le_self_pow (by omega : a.2≠0) a.1).trans (powB a ha)
    have l := Real.log_le_log (pow_pos (by exact_mod_cast pr.pos : 0<(a.1:ℝ)) _) (by exact_mod_cast powB a ha : (a.1:ℝ)^a.2≤B)
    rw [Real.log_pow] at l
    have lo := log2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast pr.two_le : (2:ℝ)≤a.1))
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨pr.pos,pb⟩,mem_Icc.mpr ⟨by omega,Nat.le_floor (by nlinarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg a.2),l,blog])⟩⟩
  have sumrec : (∑ a∈S,1/(D a:ℝ)) ≤ (400400*r)*A/r^58 := calc
    _ ≤ ∑ a∈S,f a.1/r^58 := sum_le_sum (fun a ha => by
      simpa only [D,Nat.cast_pow,f] using reciprocal_power (prop a ha).1.pos (prop a ha).2.1 rp (prop a ha).2.2.1)
    _ ≤ ∑ a∈(Icc 1 B) ×ˢ (Icc 1 H), f a.1/r^58 := sum_le_sum_of_subset_of_nonneg rect (fun a _ _ => div_nonneg (f0 _) (pow_nonneg rp.le _))
    _ = (H:ℝ)*(∑ p∈Icc 1 B,f p)/r^58 := by
      rw [←sum_div,sum_product]; simp [nsmul_eq_mul,←mul_sum]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg rp.le _)
      exact mul_le_mul (Nat.floor_le (by positivity)) (sumf.sum_le_tsum _ (fun p _ => f0 p)) (sum_nonneg (fun p _ => f0 p)) (by positivity)
  have rows (a) (ha : a∈S) : ((V a).card:ℝ)≤(B:ℝ)/N*(1/(D a:ℝ))+1 := by
    have d := prop a ha
    have mc := (ZMod.isUnit_iff_coprime (m₀ a) N).mp ((data _ (sample a ha).1).2.2.1 ▸ hz)
    have c := divisor_row_card B N (D a) (Nat.pos_of_ne_zero (NeZero.ne N)) (pos a ha) (mc.of_dvd_left d.2.2.2) z (V a) (by
      intro m hm; obtain ⟨he,e⟩ := mem_filter.mp hm
      exact ⟨(data m he).2.1,(data m he).2.2.1,by simpa only [←e,D] using (dec m he).2.2.2⟩)
    convert c using 1; ring
  have total : (E.card:ℝ)≤(B:ℝ)/N*((400400*r)*A/r^58)+(S.card:ℝ) := calc
    _ = ∑ a∈S,((V a).card:ℝ) := by exact_mod_cast (card_eq_sum_card_image (s:=E) (f:=code))
    _ ≤ ∑ a∈S,((B:ℝ)/N*(1/(D a:ℝ))+1) := sum_le_sum rows
    _ ≤ _ := by rw [sum_add_distrib,←mul_sum]; simp only [sum_const,nsmul_eq_mul,mul_one]; gcongr
  have root : Real.sqrt W≤N*r^50 := (Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [mul_pow,←pow_mul,show 50*2=100 by decide,rx,←nn,←pow_mul]; exact wh.trans_eq (by ring)⟩)
  have coeff : (B:ℝ)/N≤2*Real.sqrt W*r^50 := (div_le_iff₀ np).mpr (by
    nlinarith only [bw,Real.sq_sqrt wp.le,mul_le_mul_of_nonneg_left root sp.le])
  apply (div_le_iff₀ sp).mpr
  exact total.trans ((add_le_add (mul_le_mul_of_nonneg_right coeff (by positivity)) endpt).trans_eq (by field_simp; ring))

#print axioms critical_large_power_products

/-- On the screened physical support, a nonzero von Mangoldt factor is a
prime exceeding r^118, appearing to the first power in the whole product. -/
theorem long_product_prime_factor {N : ℕ} [NeZero N] (W : ℝ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    2≤X → X^1999≤W → W≤X^2001 →
    ∀ t v b : ℕ, 0<t → t≤⌊2*W⌋₊/(Q+1) → ⌊Real.sqrt W/r^32⌋₊<t*b →
    vonMangoldt b≠0 → ¬largePrimePowerDivisor (r^118) (t*v*b) →
      r^118<(b:ℝ) ∧ b.Prime ∧ b.Coprime (t*v) := by
  intro X r Q x2 wl wh t v b tp limit cut nz good
  have xp : 0<X := by linarith
  have wp := (pow_pos xp _).trans_le wl
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have rx : r^100=X := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
  have tr : 0<(t:ℝ) := by exact_mod_cast tp
  have cap : (t:ℝ)*((Q:ℝ)+1)≤⌊2*W⌋₊ := by exact_mod_cast (Nat.le_div_iff_mul_le (Nat.succ_pos Q)).mp limit
  have small : (t:ℝ)*X^1002≤W := by
    have q := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (2*X^1002)).le tr.le
    change t*(2*X^1002)≤t*((Q:ℝ)+1) at q
    linarith only [q,cap,Nat.floor_le (by positivity : 0≤2*W)]
  have sw : Real.sqrt W*r^150≤X^1002 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt wp.le,←pow_mul,show 150*2=100*3 by decide,pow_mul,rx,←pow_mul]
    exact (mul_le_mul_of_nonneg_right wh (pow_nonneg xp.le 3)).trans_eq (by ring)
  have lim : (t:ℝ)*r^150≤Real.sqrt W := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr wp)
    calc
      _ = (t:ℝ)*(Real.sqrt W*r^150) := by ring
      _ ≤ W := (mul_le_mul_of_nonneg_left sw tr.le).trans small
      _ = _ := by rw [←sq,Real.sq_sqrt wp.le]
  have hi : Real.sqrt W<(t:ℝ)*b*r^32 := (div_lt_iff₀ (pow_pos rp _)).mp (by exact_mod_cast Nat.lt_of_floor_lt cut)
  have lower : r^118<(b:ℝ) := by
    apply lt_of_mul_lt_mul_right (a:=r^32) _ (pow_nonneg rp.le _)
    apply lt_of_mul_lt_mul_left (a:=(t:ℝ)) _ tr.le
    calc
      _ = (t:ℝ)*r^150 := by ring
      _ < _ := (lim.trans_lt hi).trans_eq (by ring)
  obtain ⟨p,k,pr,kp,rep⟩ := (isPrimePow_nat_iff b).mp (not_not.mp (vonMangoldt_eq_zero_iff.not.mp nz))
  have prime : b.Prime := by
    by_contra np
    have k2 : 2≤k := by
      by_contra! h; have one : k=1 := by omega
      exact np (rep ▸ (by simpa only [one,pow_one] using pr : (p^k).Prime))
    exact good ⟨p,k,pr,k2,by simpa only [←Nat.cast_pow,rep] using lower,rep ▸ dvd_mul_left b (t*v)⟩
  refine ⟨lower,prime,prime.coprime_iff_not_dvd.mpr ?_⟩
  intro dvd
  have le : (b:ℝ)≤(b:ℝ)^2 := le_self_pow₀ (by exact_mod_cast prime.pos) (by decide)
  exact good ⟨b,2,prime,by decide,lower.trans_le le,by simpa [sq] using Nat.mul_dvd_mul_right dvd b⟩

#print axioms long_product_prime_factor

private lemma product_weight_envelope :
    ∃ L : ℝ, 0<L ∧ ∀ N : ℕ, 0<N → ∀ m : ℕ, 0<m → m≤N^3 →
      (m.divisors.card:ℝ)^4 ≤ L*((N:ℝ)^((1:ℝ)/1000))^((1:ℝ)/100) := by
  obtain ⟨C,env⟩ := divisor_power_envelope 1200000
  refine ⟨(C:ℝ)+1,by positivity,?_⟩
  intro N hn m mp mb
  let r := ((N:ℝ)^((1:ℝ)/1000))^((1:ℝ)/100)
  have np : 0<(N:ℝ) := by exact_mod_cast hn
  have scale : r^300000=(N:ℝ)^3 := by
    dsimp only [r]; rw [←Real.rpow_mul_natCast (by positivity),←Real.rpow_mul np.le]; norm_num
  have c1 : 1≤(C:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) C]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 300000≠0)).mp
  change ((m.divisors.card:ℝ)^4)^300000 ≤ (((C:ℝ)+1)*r)^300000
  rw [←pow_mul,mul_pow,scale]
  have cap : m.divisors.card^1200000 ≤ C*N^3 := (env m mp).trans (Nat.mul_le_mul_left _ mb)
  exact (by exact_mod_cast cap : (m.divisors.card:ℝ)^1200000≤C*(N:ℝ)^3).trans
    (mul_le_mul_of_nonneg_right ((by linarith : (C:ℝ)≤C+1).trans (le_self_pow₀ c1 (by decide))) (by positivity))

private lemma long_mark_weight {m n : ℕ} (mp : 0<m) (dvd : n∣m) {B : ℕ} (mb : m≤B) (U K t : ℕ) :
    |longProductMark U K t n| ≤ (m.divisors.card:ℝ)^2*Real.log B := by
  let D := (m.divisors.card:ℝ)
  have dc (a : ℕ) (dv : a∣m) : (a.divisors.card:ℝ)≤D := by dsimp only [D]; exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd mp.ne' dv)
  let S := n.divisors.filter (fun b => U<b ∧ U<n/b ∧ K<t*b)
  have np := Nat.pos_of_dvd_of_pos dvd mp
  have bp := mp.trans_le mb
  have term b (hb : b∈S) :
      |(∑ d∈(n/b).divisors.filter (fun d => U<d), (ArithmeticFunction.moebius d:ℝ))*vonMangoldt b|≤D*Real.log B := by
    have bv := Nat.dvd_of_mem_divisors (mem_filter.mp hb).1
    have av := (Nat.div_dvd_of_dvd bv).trans dvd
    have size : |∑ d∈(n/b).divisors.filter (fun d => U<d), (ArithmeticFunction.moebius d:ℝ)|≤D := calc
      _ ≤ ∑ d∈(n/b).divisors.filter (fun d => U<d), |(ArithmeticFunction.moebius d:ℝ)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _d∈(n/b).divisors.filter (fun d => U<d),(1:ℝ) := sum_le_sum (fun d _ => by exact_mod_cast abs_moebius_le_one (n:=d))
      _ ≤ D := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact (by exact_mod_cast card_le_card (filter_subset ..) : (((n/b).divisors.filter (fun d => U<d)).card:ℝ)≤(n/b).divisors.card).trans (dc _ av)
    rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]; apply mul_le_mul size _ vonMangoldt_nonneg (Nat.cast_nonneg _)
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos bv np) (by exact_mod_cast (Nat.le_of_dvd mp (bv.trans dvd)).trans mb))
  calc
    _ ≤ ∑ b∈S, |(∑ d∈(n/b).divisors.filter (fun d => U<d), (ArithmeticFunction.moebius d:ℝ))*vonMangoldt b| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _b∈S, D*Real.log B := sum_le_sum term
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]; rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_right ((by exact_mod_cast card_le_card (filter_subset ..) : (S.card:ℝ)≤n.divisors.card).trans (dc n dvd)) (by dsimp [D]; positivity)

private noncomputable def longClass {N : ℕ} (Q T U K : ℕ) (W : ℝ) (S : Finset ℕ)
    (z : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ t∈S, ∑ n∈classFactors 0 ⌊2*W⌋₊ t z,
    (cofactorMu T t * g ((t:ℝ)*n/W)) * ((if Q<n then longProductMark U K t n else 0 : ℝ):ℂ)

private lemma long_class_expansion {N : ℕ} (Q Z T U K : ℕ) (W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (a : ℕ → ℕ) (g : ℝ → ℂ) :
    longProductPacket Q Z T U K W I c u v a g =
    ∑ n∈I,c n*(longClass Q T U K W (longProductCofactors N Q Z T (a n) W) (u n) g -
      longClass Q T U K W (longProductCofactors N Q Z T (a n) W) (v n) g) := by
  simp only [longProductPacket,longClass,testedCofactorSum,sum_singleton,mul_sub,sum_sub_distrib,mul_sum,mul_assoc]

private noncomputable def samples {N : ℕ} (B : ℕ) (z : ZMod N) (P : ℕ → Prop) : Finset ℕ := by
  classical exact ((Icc 1 B).filter (fun m : ℕ => (m:ZMod N)=z)).filter P

private lemma class_change {N : ℕ} (Q T U K : ℕ) (W : ℝ) (S : Finset ℕ)
    (pos : ∀ t∈S,0<t) (z : ZMod N) (g h : ℝ → ℂ) (P : ℕ → Prop) (M : ℝ)
    (env : ∀ m : ℕ, 0<m → m≤⌊2*W⌋₊ → (m.divisors.card:ℝ)^4≤M)
    (sample : ∀ m : ℕ, 0<m → m≤⌊2*W⌋₊ → ‖g ((m:ℝ)/W)-h ((m:ℝ)/W)‖ ≤ (if P m then 2 else 0)) :
    ‖longClass Q T U K W S z g-longClass Q T U K W S z h‖ ≤
      ((samples ⌊2*W⌋₊ z P).card:ℝ)*(2*M*Real.log ⌊2*W⌋₊) := by
  classical
  let B := ⌊2*W⌋₊
  let H := (Icc 1 B).filter (fun m : ℕ => (m:ZMod N)=z)
  let R (m : ℕ) (_ : ℕ) := if P m then 2*(m.divisors.card:ℝ)^3*Real.log B else 0
  have nn m t : 0≤R m t := by dsimp [R]; split_ifs <;> positivity
  have cost := cofactor_product_majorant B B le_rfl S pos z R nn
  let w t n : ℂ := ((if Q<n then longProductMark U K t n else 0 : ℝ):ℂ)
  have row t (ht : t∈S) (n) (hn : n∈classFactors 0 B t z) :
      ‖cofactorMu T t * g ((t:ℝ)*n/W)*w t n-cofactorMu T t * h ((t:ℝ)*n/W)*w t n‖ ≤ R (t*n) t := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    have np : 0<n := (Nat.zero_le _).trans_lt lo
    have tp := pos t ht
    have mp := Nat.mul_pos tp np
    have mb : t*n≤B := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le tp).mp hi
    have mu := (cofactor_mu_divisors T tp).trans
      (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd mp.ne' (dvd_mul_right t n)) : (t.divisors.card:ℝ)≤(t*n).divisors.card)
    have weight : ‖w t n‖≤((t*n).divisors.card:ℝ)^2*Real.log B := by
      dsimp only [w]; rw [Complex.norm_real,Real.norm_eq_abs]; split_ifs
      · exact long_mark_weight mp (dvd_mul_left n t) mb U K t
      · rw [abs_zero]; positivity
    rw [←sub_mul,←mul_sub,norm_mul,norm_mul,←Nat.cast_mul]
    have diff := sample (t*n) mp mb
    by_cases yes : P (t*n)
    · rw [ite_eq_left yes] at diff
      exact (mul_le_mul (mul_le_mul mu diff (norm_nonneg _) (Nat.cast_nonneg _)) weight (norm_nonneg _) (by positivity)).trans_eq (by dsimp [R]; rw [ite_eq_left yes]; ring)
    · rw [ite_eq_right yes] at diff
      rw [le_antisymm diff (norm_nonneg _)]; simp [R,yes]
  have bound : ‖longClass Q T U K W S z g-longClass Q T U K W S z h‖≤∑ m∈H,∑ q∈m.divisors,R m q := by
    simp only [longClass,←sum_sub_distrib]
    exact (norm_sum_le ..).trans ((sum_le_sum (fun t ht => (norm_sum_le ..).trans (sum_le_sum (row t ht)))).trans cost)
  apply bound.trans
  calc
    _ ≤ ∑ m∈H, if P m then 2*M*Real.log B else 0 := by
      apply sum_le_sum; intro m hm
      by_cases yes : P m
      · simp only [R,yes,ite_true,sum_const,nsmul_eq_mul]
        have e := env m (mem_Icc.mp (mem_filter.mp hm).1).1 (mem_Icc.mp (mem_filter.mp hm).1).2
        calc
          _ = 2*(m.divisors.card:ℝ)^4*Real.log B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num)) (Real.log_natCast_nonneg _)
      · simp [R,yes]
    _ = _ := by rw [←sum_filter]; simp only [sum_const,nsmul_eq_mul]; rfl

private lemma packet_change {N : ℕ} (Q Z T U K : ℕ) (W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (u v : ℕ → ZMod N) (a : ℕ → ℕ) (g h : ℝ → ℂ)
    (P : ℕ → Prop) (M V : ℝ) (mp : 0≤M)
    (env : ∀ m : ℕ, 0<m → m≤⌊2*W⌋₊ → (m.divisors.card:ℝ)^4≤M)
    (counts : ∀ n∈I, ((samples ⌊2*W⌋₊ (u n) P).card:ℝ)≤V ∧ ((samples ⌊2*W⌋₊ (v n) P).card:ℝ)≤V)
    (sample : ∀ m : ℕ, 0<m → m≤⌊2*W⌋₊ → ‖g ((m:ℝ)/W)-h ((m:ℝ)/W)‖ ≤ (if P m then 2 else 0)) :
    ‖longProductPacket Q Z T U K W I c u v a g-longProductPacket Q Z T U K W I c u v a h‖ ≤
      (∑ n∈I,‖c n‖)*(4*V*M*Real.log ⌊2*W⌋₊) := by
  let S n := longProductCofactors N Q Z T (a n) W
  let C n (z : ZMod N) := longClass Q T U K W (S n) z
  let L := 2*M*Real.log ⌊2*W⌋₊
  have lp : 0≤L := by dsimp [L]; positivity
  have bound (n : ℕ) (z : ZMod N) (cnt : ((samples ⌊2*W⌋₊ z P).card:ℝ)≤V) :
      ‖C n z g-C n z h‖≤V*L :=
    (class_change Q T U K W (S n) (fun _ ht => (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp ht).1).1)
      z g h P M env sample).trans (mul_le_mul_of_nonneg_right cnt lp)
  rw [long_class_expansion,long_class_expansion,←sum_sub_distrib,sum_mul]
  apply (norm_sum_le ..).trans; apply sum_le_sum; intro n hn
  rw [←mul_sub,sub_sub_sub_comm,norm_mul]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le ..).trans ((add_le_add (bound n _ (counts n hn).1) (bound n _ (counts n hn).2)).trans_eq (by dsimp [L]; ring))

/-- Evaluate the original test only on products with no large proper prime power.
The masked function itself need not be an energy test. -/
@[expose] noncomputable def powerScreen (R W : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  if largePrimePowerDivisor R ⌊x*W⌋₊ then 0 else g x

private lemma screen_distance :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    2≤X → 2≤r → X^1999≤W → W≤X^2001 →
    ∀ (Q Z T U K : ℕ) (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (a : ℕ → ℕ),
    (∑ n∈I, ‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n)) →
    let F := longProductPacket Q Z T U K W I c u v a
    |sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=‖F g‖/Real.sqrt W} -
      sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=‖F (powerScreen (r^118) W g)‖/Real.sqrt W}| ≤ C/r^4 := by
  obtain ⟨A,ap,count⟩ := critical_large_power_products
  obtain ⟨L,lp,env⟩ := product_weight_envelope
  refine ⟨800800*A*L,by positivity,?_⟩
  intro N inst W X r x2 r2 wl wh Q Z T U K I c u v a coeff units F
  let B := ⌊2*W⌋₊
  let P := largePrimePowerDivisor (r^118)
  have xp : 0<X := by linarith
  have rp : 0<r := by linarith
  have wp := (pow_pos xp _).trans_le wl
  have sp := Real.sqrt_pos.mpr wp
  have cap := critical_product_cap wp wh x2
  have mass m (mp : 0<m) (mb : m≤B) := env N (Nat.pos_of_ne_zero (NeZero.ne N)) m mp (mb.trans cap)
  have logB : Real.log B≤200200*r := by
    have bc : (B:ℝ)≤X^2002 := (Nat.floor_le (by positivity : 0≤2*W)).trans
      ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring))
    have bp : 1≤B := Nat.le_floor (by push_cast; linarith only [one_le_pow₀ (by linarith : 1≤X) (n:=1999),wl])
    have l := Real.log_le_log (by exact_mod_cast bp : 0<(B:ℝ)) bc
    rw [Real.log_pow] at l; push_cast at l
    have h := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/100)
    change Real.log X≤r/(1/100) at h; linarith
  have hits (z : ZMod N) (hz : IsUnit z) : ((samples B (N:=N) z P).card:ℝ) ≤ A/r^7*Real.sqrt W := by
    apply (div_le_iff₀ sp).mp
    apply count N W x2 r2 wl wh z hz
    intro m hm
    obtain ⟨hm,bad⟩ := mem_filter.mp hm
    obtain ⟨ha,e⟩ := mem_filter.mp hm
    exact ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2,e,bad⟩
  have size g (test : packetEnergyTest g) (m : ℕ) : ‖g ((m:ℝ)/W)‖≤2 := by
    obtain ⟨h,hh,prim,_,supp,unit⟩ := test
    exact energy_test_bound g h hh prim supp unit _ (by positivity)
  apply test_sup_distance (fun g => ‖F g‖/Real.sqrt W)
    (fun g => ‖F (powerScreen (r^118) W g)‖/Real.sqrt W)
    (M:=(∑ n∈I, ‖c n‖)*(4*(B:ℝ)*(L*r)*Real.log B)/Real.sqrt W)
  · intro g test
    have sample (m : ℕ) (_ : 0<m) (_ : m≤B) :
        ‖g ((m:ℝ)/W)-powerScreen (r^118) W g ((m:ℝ)/W)‖ ≤ (if P m then 2 else 0) := by
      rw [powerScreen,div_mul_cancel₀ _ wp.ne',Nat.floor_natCast]
      by_cases bad : P m
      · rw [ite_eq_left bad,ite_eq_left bad,sub_zero]; exact size g test m
      · rw [ite_eq_right bad,ite_eq_right bad,sub_self,norm_zero]
    have e := packet_change Q Z T U K W I c u v a g (powerScreen (r^118) W g) P
      (L*r) (A/r^7*Real.sqrt W) (by positivity) mass
      (fun n hn => ⟨hits _ (units n hn).1,hits _ (units n hn).2⟩) sample
    rw [←sub_div,abs_div,abs_of_pos sp]
    apply (div_le_iff₀ sp).mpr
    refine ((abs_norm_sub_norm_le ..).trans e).trans ?_
    calc
      _ ≤ r*(4*(A/r^7*Real.sqrt W)*(L*r)*(200200*r)) := by
        have := Real.log_natCast_nonneg B
        gcongr
      _ = _ := by field_simp; norm_num
  · intro g test
    have all (z : ZMod N) (D : ℕ → Prop) : ((samples B z D).card:ℝ)≤B := by
      have sub : samples B z D ⊆ Icc 1 B := by
        intro m hm
        exact (mem_filter.mp (mem_filter.mp hm).1).1
      exact_mod_cast (card_le_card sub :
        (samples B z D).card≤(Icc 1 B).card).trans (by simp)
    have e := packet_change Q Z T U K W I c u v a g 0 (fun _ => True) (L*r) B
      (by positivity) mass (fun n _ => ⟨all _ _,all _ _⟩) (fun m _ _ => by simpa using size g test m)
    have zero : F 0=0 := by simp [F,longProductPacket,testedCofactorSum]
    apply div_le_div_of_nonneg_right _ sp.le
    change ‖F g-F 0‖≤_ at e
    rwa [zero,sub_zero] at e

/-- Across all critical heights the original norms can be computed up to
a power saving using only products free of large proper prime powers. -/
theorem mixed_power_screen_norm :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ)
      (u v : ℕ → ℕ → ZMod N) (a : ℕ → ℕ → ℕ),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤r ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n) ∧ (a j n).Prime ∧ a j n≤Y) →
    let G j := longProductPacket Q Z (heightCofactorCutoff N (W j)) ⌊r^8⌋₊
      ⌊Real.sqrt (W j)/r^32⌋₊ (W j) (I j) (c j) (u j) (v j) (a j)
    (∑ j∈J,|signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=‖G j (powerScreen (r^118) (W j) g)‖/Real.sqrt (W j)}|)≤C/r^3 := by
  obtain ⟨A,ap,old⟩ := mixed_long_product_norm
  obtain ⟨L,lp,changeNorm⟩ := screen_distance
  refine ⟨A+1000001*L,by positivity,?_⟩
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have xt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp nt
  have rt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/100)).comp xt
  filter_upwards [old,critical_window_sizes,rt.eventually_ge_atTop 2] with N compare sizes r2
  intro inst X r Q Z Y W even J D I c u v a data items G
  obtain ⟨x2,yc,count⟩ := @sizes inst
  change (Y:ℝ)≤r at yc
  change 2≤r at r2
  have r1 : 1≤r := by linarith
  have rp : 0<r := by linarith
  have heights := count J (fun j hj => (data j hj).2.1)
  change (J.card:ℝ)≤1000001*r at heights
  let F j := signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j)
  let H j := sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=‖G j g‖/Real.sqrt (W j)}
  let R j := sSup {y : ℝ | ∃ g, packetEnergyTest g ∧
      y=‖G j (powerScreen (r^118) (W j) g)‖/Real.sqrt (W j)}
  have first : (∑ j∈J,|F j-H j|)≤A/r^12 := @compare inst even J D I c u v a data items
  calc
    _ ≤ ∑ j∈J,(|F j-H j|+L/r^4) := by
      apply sum_le_sum; intro j hj
      obtain ⟨wl,wh,_,_,sub⟩ := data j hj
      have len := card_le_card sub
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at len
      have coeff : (∑ n∈I j, ‖c j n‖)≤r := calc
        _ ≤ ∑ _n∈I j,(1:ℝ) := sum_le_sum (fun n hn => (items j hj n hn).1)
        _ = ((I j).card:ℝ) := by simp
        _ ≤ (Y:ℝ) := by exact_mod_cast len
        _ ≤ r := yc
      apply (abs_sub_le (F j) (H j) (R j)).trans
      exact add_le_add le_rfl (changeNorm N (W j) x2 r2 wl wh Q Z _ _ _ (I j) (c j)
        (u j) (v j) (a j) coeff (fun n hn => ⟨(items j hj n hn).2.1,(items j hj n hn).2.2.1⟩))
    _ ≤ A/r^3 + (1000001*r)*(L/r^4) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (first.trans (div_le_div_of_nonneg_left ap.le (pow_pos rp _)
        (pow_le_pow_right₀ r1 (by decide)))) (mul_le_mul_of_nonneg_right heights (by positivity))
    _ = _ := by field_simp

#print axioms mixed_power_screen_norm

end HypothesisS
