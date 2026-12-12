module

public import PrimeProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Fourth-moment completion of the short inverse rows used in Theorem 12.50. -/
public section
open Finset Complex AddChar
open scoped ComplexConjugate

namespace HypothesisS
variable {q : ℕ} [NeZero q]

private abbrev Triple (q : ℕ) := ZMod q × ZMod q × ZMod q
private abbrev Quad (q : ℕ) := ((ZMod q)ˣ × (ZMod q)ˣ) × ((ZMod q)ˣ × (ZMod q)ˣ)

private def multiples (q d : ℕ) [NeZero q] :=
  (univ : Finset (ZMod q)).filter (fun x => d∣x.val)

private lemma multiple_count (d : ℕ) (hd : d∣q) : (multiples q d).card≤q/d := by
  have qp : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have dp := Nat.pos_of_dvd_of_pos hd qp
  have inj := card_le_card_of_injOn (t:=range (q/d)) (s:=multiples q d) (fun x => x.val/d) (by
    intro x hx; apply mem_range.mpr
    exact (Nat.lt_div_iff_mul_lt_of_dvd dp.ne' hd).mpr (by
      rw [Nat.div_mul_cancel (mem_filter.mp hx).2]; exact x.val_lt)) (by
    intro x hx y hy eq
    apply ZMod.val_injective q
    change x.val/d=y.val/d at eq
    have same := congrArg (fun n : ℕ => n*d) eq
    simpa only [Nat.div_mul_cancel (mem_filter.mp hx).2, Nat.div_mul_cancel (mem_filter.mp hy).2] using same)
  simpa using inj

private def zeroTriples (q : ℕ) [NeZero q] :=
  (univ : Finset (Triple q)).filter (fun z => z.1*(z.2.1*z.2.2)=0)

private lemma triple_count (q : ℕ) [NeZero q] : (zeroTriples q).card ≤ q.divisors.card^2*q^2 := by
  classical
  have qp : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  let box (d e : ℕ) := multiples q d ×ˢ (multiples q e ×ˢ multiples q (q/d/e))
  have cover : zeroTriples q ⊆ q.divisors.biUnion (fun d => (q/d).divisors.biUnion (box d)) := by
    intro z hz
    have dz : q∣z.1.val*(z.2.1.val*z.2.2.val) := (ZMod.natCast_eq_zero_iff _ _).mp (by
      push_cast; simpa only [ZMod.natCast_zmod_val] using (mem_filter.mp hz).2)
    obtain ⟨d,l,ds,dl,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dz
    obtain ⟨e,f,de,df,fac⟩ := exists_dvd_and_dvd_of_dvd_mul dl
    have dp : 0<d := by by_contra! h; simp [show d=0 by omega] at eq; omega
    have lp : 0<l := by by_contra! h; simp [show l=0 by omega] at eq; omega
    have ep : 0<e := by by_contra! h; simp [show e=0 by omega] at fac; omega
    have qd : q/d=l := by rw [eq,Nat.mul_div_cancel_left _ dp]
    have leq : l/e=f := by rw [fac,Nat.mul_div_cancel_left _ ep]
    apply mem_biUnion.mpr
    refine ⟨d,Nat.mem_divisors.mpr ⟨⟨l,eq⟩,qp.ne'⟩,mem_biUnion.mpr ⟨e,?_,?_⟩⟩
    · rw [qd]; exact Nat.mem_divisors.mpr ⟨⟨f,fac⟩,lp.ne'⟩
    · simp only [box,multiples,qd,leq,mem_product,mem_filter,mem_univ,true_and]; exact ⟨ds,de,df⟩
  have per (d : ℕ) (hd : d∈q.divisors) (e : ℕ) (he : e∈(q/d).divisors) : (box d e).card≤q^2 := by
    have dv := Nat.dvd_of_mem_divisors hd
    have ev := Nat.dvd_of_mem_divisors he
    have el := Nat.div_dvd_of_dvd dv
    let f := q/d/e
    have fe : f*e=q/d := Nat.div_mul_cancel ev
    have fd : (f*e)*d=q := by rw [fe,Nat.div_mul_cancel dv]
    have fp : 0<f := by
      by_contra! h
      rw [show f=0 from Nat.eq_zero_of_le_zero h,zero_mul,zero_mul] at fd
      omega
    have eqe : q/e=f*d := Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos (ev.trans el) qp) (by nlinarith only [fd])
    have eqf : q/f=e*d := Nat.div_eq_of_eq_mul_left fp (by nlinarith only [fd])
    have fv : f∣q := ⟨e*d,by nlinarith only [fd]⟩
    dsimp only [box]; rw [card_product,card_product]
    refine (Nat.mul_le_mul (multiple_count _ dv) (Nat.mul_le_mul (multiple_count _ (ev.trans el)) (multiple_count _ fv))).trans ?_
    change q/d*(q/e*(q/f))≤q^2
    rw [eqe,eqf,← fe]; nlinarith only [congrArg (fun n : ℕ => n^2) fd]
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ d ∈ q.divisors, ∑ _e ∈ (q/d).divisors, q^2 := by
      apply sum_le_sum; intro d hd; exact card_biUnion_le.trans (sum_le_sum (per d hd))
    _ ≤ ∑ _d ∈ q.divisors, q.divisors.card*q^2 := by
      apply sum_le_sum; intro d hd; simp only [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (Nat.divisors_subset_of_dvd qp.ne' (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))))
    _ = _ := by simp [sq, Nat.mul_assoc]

private def collisions (q : ℕ) [NeZero q] := (univ : Finset (Quad q)).filter (fun z =>
  (z.1.1:ZMod q)+z.1.2=(z.2.1:ZMod q)+z.2.2 ∧
  (↑(z.1.1⁻¹):ZMod q)+↑(z.1.2⁻¹)=(↑(z.2.1⁻¹):ZMod q)+↑(z.2.2⁻¹))

private def coords (z : Quad q) : Triple q :=
  ((z.1.1:ZMod q)+z.1.2, (z.1.1:ZMod q)-z.2.1, (z.1.1:ZMod q)-z.2.2)

private lemma coords_zero (z : Quad q) (hz : z∈collisions q) : coords z∈zeroTriples q := by
  obtain ⟨hs,hi⟩ := (mem_filter.mp hz).2
  let x : ZMod q := z.1.1
  let y : ZMod q := z.1.2
  let u : ZMod q := z.2.1
  let v : ZMod q := z.2.2
  have mulinv (k : (ZMod q)ˣ) : (k:ZMod q)*↑k⁻¹=1 := k.val_inv
  have product : (x+y)*(u*v)=(u+v)*(x*y) := by
    simp only [ZMod.inv_coe_unit] at hi
    dsimp only [x,y,u,v]
    linear_combination (norm := ring) (↑z.1.1*↑z.1.2*↑z.2.1*↑z.2.2)*hi
      - (↑z.1.2*↑z.2.1*↑z.2.2)*mulinv z.1.1 - (↑z.1.1*↑z.2.1*↑z.2.2)*mulinv z.1.2
      + (↑z.1.1*↑z.1.2*↑z.2.2)*mulinv z.2.1 + (↑z.1.1*↑z.1.2*↑z.2.1)*mulinv z.2.2
  change x+y=u+v at hs
  apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
  change (x+y)*((x-u)*(x-v))=0
  linear_combination product + (x^2)*hs

private lemma collision_count (q : ℕ) [NeZero q] :
    (collisions q).card≤2*(q.divisors.card^2*q^2) := by
  classical
  let tag (z : Quad q) := 2*(z.1.1:ZMod q).val/q
  have double (z : Quad q) (hz : z∈collisions q) :
      2*(z.1.1:ZMod q)=(coords z).1+(coords z).2.1+(coords z).2.2 := by
    dsimp only [coords]; linear_combination -(mem_filter.mp hz).2.1
  have inj := card_le_card_of_injOn (s:=collisions q) (t:=range 2 ×ˢ zeroTriples q)
    (fun z => (tag z,coords z)) (by
      intro z hz; refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne q))).mpr ?_),coords_zero z hz⟩
      have h := (z.1.1:ZMod q).val_lt; omega) (by
      intro z hz t ht eq
      have same := congrArg Prod.snd eq
      have tags := congrArg Prod.fst eq
      change coords z=coords t at same
      change 2*(z.1.1:ZMod q).val/q=2*(t.1.1:ZMod q).val/q at tags
      have twice : 2*(z.1.1:ZMod q)=2*(t.1.1:ZMod q) := by rw [double z hz,double t ht,same]
      have residues : (2*(z.1.1:ZMod q).val)%q=(2*(t.1.1:ZMod q).val)%q :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; simpa only [ZMod.natCast_zmod_val] using twice)
      have hzt := (Nat.mod_add_div (2*(z.1.1:ZMod q).val) q)
      rw [residues,tags,Nat.mod_add_div] at hzt
      have xx : (z.1.1:ZMod q)=(t.1.1:ZMod q) := ZMod.val_injective q (by omega)
      obtain ⟨s,d,e⟩ := Prod.ext_iff.mp same |>.imp_right Prod.ext_iff.mp
      dsimp only [coords] at s d e
      exact Prod.ext (Prod.ext (Units.ext xx) (Units.ext (by linear_combination s-xx)))
        (Prod.ext (Units.ext (by linear_combination xx-d)) (Units.ext (by linear_combination xx-e))))
  rw [card_product,card_range] at inj
  exact inj.trans (Nat.mul_le_mul_left _ (triple_count q))

@[expose] noncomputable def inversePhase (a b : ZMod q) (x : (ZMod q)ˣ) : ℂ :=
  ZMod.stdAddChar (a*(x:ZMod q)+b*(↑(x⁻¹):ZMod q))

/-- Complete Kloosterman sum with the standard additive character modulo q. -/
@[expose] noncomputable def completeInverseSum (a b : ZMod q) : ℂ := ∑ x : (ZMod q)ˣ, inversePhase a b x

private lemma orthogonal (r : ZMod q) :
    ∑ j : ZMod q, ZMod.stdAddChar (r*j) = if r=0 then (q:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

private def gap (z : Quad q) := (z.1.1:ZMod q)+z.1.2-((z.2.1:ZMod q)+z.2.2)
private def invGap (z : Quad q) := (↑(z.1.1⁻¹):ZMod q)+↑(z.1.2⁻¹)-((↑(z.2.1⁻¹):ZMod q)+↑(z.2.2⁻¹))

private lemma expand_fourth (a b : ZMod q) :
    ((‖completeInverseSum a b‖^4:ℝ):ℂ)=
      ∑ z : Quad q, ZMod.stdAddChar (gap z*a)*ZMod.stdAddChar (invGap z*b) := by
  have conjChar (x : ZMod q) : conj (ZMod.stdAddChar x)=ZMod.stdAddChar (-x) := by
    rw [map_neg_eq_inv,ZMod.stdAddChar_apply,← Circle.coe_inv,Circle.coe_inv_eq_conj]
  have h (x y u v : (ZMod q)ˣ) :
      inversePhase a b x*inversePhase a b y*conj (inversePhase a b u)*conj (inversePhase a b v) =
        ZMod.stdAddChar (gap ((x,y),(u,v))*a)*ZMod.stdAddChar (invGap ((x,y),(u,v))*b) := by
    dsimp only [inversePhase,gap,invGap]; simp only [conjChar,← map_add_eq_mul]; congr 1; ring
  let K := completeInverseSum a b
  have norm4 : ((‖K‖^4:ℝ):ℂ)=conj K*conj K*K*K := by
    rw [show ‖K‖^4=(‖K‖^2)^2 by ring,Complex.ofReal_pow,Complex.ofReal_pow,← Complex.mul_conj']; ring
  rw [norm4]
  simp only [Fintype.sum_prod_type,K,completeInverseSum,map_sum,sum_mul,mul_sum]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  rw [← h x y u v]; ring

private lemma all_fourth (q : ℕ) [NeZero q] :
    (∑ a : ZMod q, ∑ b : ZMod q, ‖completeInverseSum a b‖^4)=(q:ℝ)^2*(collisions q).card := by
  classical
  have total : ((∑ a : ZMod q, ∑ b : ZMod q, ‖completeInverseSum a b‖^4 : ℝ):ℂ)=
      (q:ℂ)^2*(collisions q).card := by
    push_cast only [Complex.ofReal_sum]
    simp_rw [expand_fourth]
    rw [show (∑ a : ZMod q, ∑ b : ZMod q, ∑ z : Quad q,
      ZMod.stdAddChar (gap z*a)*ZMod.stdAddChar (invGap z*b)) =
      ∑ z : Quad q, (∑ a : ZMod q, ZMod.stdAddChar (gap z*a))*
        (∑ b : ZMod q, ZMod.stdAddChar (invGap z*b)) by
        simp_rw [sum_comm (s:=(univ : Finset (ZMod q))) (t:=(univ : Finset (Quad q)))]
        simp only [sum_mul,mul_sum]; apply sum_congr rfl; intro z _; rw [sum_comm]]
    simp_rw [orthogonal]
    have each (z : Quad q) : (if gap z=0 then (q:ℂ) else 0)*(if invGap z=0 then (q:ℂ) else 0)=
        if z∈collisions q then (q:ℂ)^2 else 0 := by
      simp only [collisions,mem_filter,mem_univ,true_and,gap,invGap,sub_eq_zero]
      split_ifs <;> simp_all [sq]
    simp_rw [each]; rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  exact_mod_cast total

private lemma scale_inverse_sum (a b : ZMod q) (t : (ZMod q)ˣ) :
    completeInverseSum (a*(t:ZMod q)) (b*(↑(t⁻¹):ZMod q))=completeInverseSum a b := by
  classical
  have row (x : (ZMod q)ˣ) : inversePhase (a*(t:ZMod q)) (b*(↑(t⁻¹):ZMod q)) x=inversePhase a b (t*x) := by
    dsimp only [inversePhase]; simp only [Units.val_mul,mul_inv_rev]; congr 1; ring
  simp only [completeInverseSum,row]
  exact Equiv.sum_comp (Equiv.mulLeft t) (inversePhase a b)

/-- Elementary fourth-moment bound for any positive modulus and a unit coefficient. -/
theorem complete_inverse_fourth (a b : ZMod q) (ha : IsUnit a) :
    (q.totient:ℝ)*‖completeInverseSum a b‖^4≤2*(q:ℝ)^4*(q.divisors.card:ℝ)^2 := by
  classical
  obtain ⟨A,rfl⟩ := ha
  let f (t : (ZMod q)ˣ) : ZMod q × ZMod q := ((A:ZMod q)*t,b*↑(t⁻¹))
  let F (p : ZMod q × ZMod q) := ‖completeInverseSum p.1 p.2‖^4
  have orbit := sum_le_sum_of_injOn (s:=(univ : Finset (ZMod q)ˣ)) (t:=(univ : Finset (ZMod q × ZMod q))) (g:=F)
    (f:=fun _ => ‖completeInverseSum (A:ZMod q) b‖^4) f (by
      intro t _ v _ eq; apply Units.ext; exact A.isUnit.mul_right_inj.mp (congrArg Prod.fst eq))
    (subset_univ _) (fun t _ => by dsimp only [F,f]; rw [scale_inverse_sum])
    (fun _ _ _ => by dsimp only [F]; positivity)
  simp only [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,Fintype.sum_prod_type,F] at orbit
  rw [all_fourth] at orbit
  refine orbit.trans ?_
  have c : ((collisions q).card:ℝ) ≤ 2*((q.divisors.card:ℝ)^2*(q:ℝ)^2) := by exact_mod_cast collision_count q
  nlinarith only [mul_le_mul_of_nonneg_left c (sq_nonneg (q:ℝ))]

#print axioms complete_inverse_fourth

private lemma point_bound (a b : ZMod q) (ha : IsUnit a) :
    ‖completeInverseSum a b‖^4≤2*(q:ℝ)^3*(q.divisors.card:ℝ)^3 := by
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have ph := Nat.totient_pos.mpr qp
  have card : q≤q.divisors.card*q.totient := calc
    _ = ∑ d ∈ q.divisors,d.totient := (Nat.sum_totient _).symm
    _ ≤ ∑ _d ∈ q.divisors,q.totient := sum_le_sum (fun d hd => Nat.le_of_dvd ph (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = _ := by simp
  have ratio : (q:ℝ)≤q.divisors.card*(q.totient:ℝ) := by exact_mod_cast card
  apply le_of_mul_le_mul_left (a:=(q.totient:ℝ)) _ (by exact_mod_cast ph)
  refine (complete_inverse_fourth a b ha).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right ratio (show 0≤2*(q:ℝ)^3*(q.divisors.card:ℝ)^2 by positivity)]

private noncomputable def intervalMode (T : ℕ) (h : ZMod q) : ℂ :=
  ∑ j ∈ range T, (ZMod.stdAddChar h)^j

private lemma char_norm (h : ZMod q) : ‖ZMod.stdAddChar h‖=1 := Circle.norm_coe _

private lemma small_mode (T : ℕ) (h : ZMod q) (hp : 0<h.val) (small : 2*h.val≤q) :
    ‖intervalMode T h‖≤(q:ℝ)/(2*h.val) := by
  let t : ℝ := Real.pi*h.val/q
  have qr : 0<(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have pr : 0<(h.val:ℝ) := by exact_mod_cast hp
  have tr : 0≤t := by dsimp only [t]; positivity
  have top : t≤Real.pi/2 := by
    apply (div_le_iff₀ qr).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show 2*(h.val:ℝ)≤q by exact_mod_cast small) Real.pi_pos.le]
  have lower : 4*(h.val:ℝ)/q≤‖ZMod.stdAddChar h-1‖ := by
    have eq : ZMod.stdAddChar h=Complex.exp (I*(↑(2*t):ℂ)) := by
      have hc : (((h.val:ℕ):ℤ):ZMod q)=h := by simp
      rw [← hc,ZMod.stdAddChar_coe]; dsimp only [t]; push_cast; ring_nf
    rw [eq,Complex.norm_exp_I_mul_ofReal_sub_one]; rw [show 2*t/2=t by ring]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi tr (by linarith)))]
    have bd := Real.mul_le_sin tr top
    dsimp only [t] at bd
    have simpterm : 2/Real.pi*(Real.pi*h.val/q)=2*h.val/q := by field_simp
    rw [simpterm] at bd; change 2*h.val/q≤Real.sin t at bd
    calc
      (4:ℝ)*h.val/q = 2*((2:ℝ)*h.val/q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bd (by norm_num)
  have prod : ‖intervalMode T h‖*‖ZMod.stdAddChar h-1‖≤2 := calc
    _ = ‖(ZMod.stdAddChar h)^T-1‖ := by rw [← norm_mul]; congr 1; exact geom_sum_mul _ _
    _ ≤ ‖(ZMod.stdAddChar h)^T‖+‖(1:ℂ)‖ := norm_sub_le _ _
    _ = _ := by norm_num [norm_pow]
  have scaled := (mul_le_mul_of_nonneg_left lower (norm_nonneg (intervalMode T h))).trans prod
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_div_assoc] at lower
  have e : ‖intervalMode T h‖*(4*h.val/q)*q≤2*q := by
    exact mul_le_mul_of_nonneg_right scaled qr.le
  field_simp at e
  linarith

private lemma mode_sum (T : ZMod q → ℕ) :
    (∑ h : ZMod q, ‖intervalMode (T h) h‖)≤T 0+(q:ℝ)*(1+Real.log q) := by
  classical
  let H := (univ : Finset (ZMod q)).erase 0
  let A := H.filter (fun h => 2*h.val≤q)
  let B := H.filter (fun h => ¬2*h.val≤q)
  have half (T : ZMod q → ℕ) : (∑ h ∈ A, ‖intervalMode (T h) h‖)≤(q:ℝ)/2*(1+Real.log q) := by
    have total := sum_le_sum_of_injOn (s:=A) (t:=Icc 1 q) (f:=fun h => ‖intervalMode (T h) h‖)
      (g:=fun n : ℕ => (q:ℝ)/2*(n:ℝ)⁻¹) ZMod.val (ZMod.val_injective q).injOn (by
        intro n hn; obtain ⟨h,hh,rfl⟩ := mem_image.mp hn
        have ne := (mem_erase.mp (mem_filter.mp hh).1).1
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun eq => ne (by simpa only [← ZMod.val_eq_zero] using eq)),h.val_lt.le⟩) (by
        intro h hh; obtain ⟨mem,cap⟩ := mem_filter.mp hh
        have hp : 0<h.val := Nat.pos_of_ne_zero (fun eq => (mem_erase.mp mem).1 ((ZMod.val_eq_zero h).mp eq))
        exact (small_mode (T h) h hp cap).trans_eq (by ring)) (fun _ _ _ => by positivity)
    rw [← mul_sum] at total
    have harm := harmonic_le_one_add_log q
    rw [harmonic_eq_sum_Icc] at harm
    push_cast at harm
    exact total.trans (mul_le_mul_of_nonneg_left harm (by positivity))
  have refl (n : ℕ) (h : ZMod q) : ‖intervalMode n (-h)‖=‖intervalMode n h‖ := by
    have eq : ZMod.stdAddChar (-h)=conj (ZMod.stdAddChar h) := by
      rw [map_neg_eq_inv,ZMod.stdAddChar_apply, ← Circle.coe_inv,Circle.coe_inv_eq_conj]
    simp only [intervalMode,eq,← map_pow,← map_sum,Complex.norm_conj]
  have back : (∑ h ∈ B, ‖intervalMode (T h) h‖)≤∑ h ∈ A, ‖intervalMode (T (-h)) h‖ :=
    sum_le_sum_of_injOn (fun h : ZMod q => -h) neg_injective.injOn (by
      intro n hn; obtain ⟨h,hh,rfl⟩ := mem_image.mp hn
      obtain ⟨hin,cap⟩ := mem_filter.mp hh
      have nz := (mem_erase.mp hin).1
      have : NeZero h := ⟨nz⟩
      apply mem_filter.mpr; refine ⟨mem_erase.mpr ⟨neg_ne_zero.mpr nz,mem_univ _⟩,?_⟩
      rw [ZMod.val_neg_of_ne_zero]; have := h.val_lt; omega)
      (fun h _ => by simpa only [neg_neg] using (refl (T h) h).symm.le) (fun _ _ _ => norm_nonneg _)
  have split := H.sum_filter_add_sum_filter_not (fun h => 2*h.val≤q) (fun h => ‖intervalMode (T h) h‖)
  have all := sum_erase_add (univ : Finset (ZMod q)) (fun h => ‖intervalMode (T h) h‖) (mem_univ (0:ZMod q))
  have zero : ‖intervalMode (T 0) (0:ZMod q)‖=(T 0:ℝ) := by simp [intervalMode]
  change (∑ h ∈ A, _) + (∑ h ∈ B, _) = ∑ h ∈ H, _ at split
  change (∑ h ∈ H, _)+_= _ at all
  rw [zero] at all
  linarith only [split,all,half T,half (fun h => T (-h)),back]


/-- A common summable majorant for the Fourier coefficients of every initial
interval of residues, with the unnormalised Fourier inversion formula. -/
theorem residue_prefix_modes :
    ∃ (w : ZMod q → ℝ) (c : ℕ → ZMod q → ℂ), (∀ h,0<w h) ∧
      (∑ h : ZMod q,w h)≤(q:ℝ)*(3+Real.log q) ∧
      (∀ n, n≤q → ∀ h, ‖c n h‖≤w h) ∧
      ∀ n, n≤q → ∀ x : ZMod q, (∑ h : ZMod q, c n h*ZMod.stdAddChar (-x*h)) =
        if x.val<n then (q:ℂ) else 0 := by
  classical
  have best (h : ZMod q) := exists_max_image (range (q+1)) (fun n => ‖intervalMode n h‖)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  choose top memb large using best
  refine ⟨fun h => 1+‖intervalMode (top h) h‖,intervalMode,fun _ => by positivity,?_,?_,?_⟩
  · rw [sum_add_distrib]; simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    have val : (top 0:ℝ)≤q := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp (memb 0))
    linarith only [mode_sum top,val]
  · intro n hn h
    linarith only [large h n (mem_range.mpr (Nat.lt_succ_of_le hn))]
  · intro n hn x
    have term (j : ℕ) (h : ZMod q) :
        (ZMod.stdAddChar h)^j*ZMod.stdAddChar (-x*h)=ZMod.stdAddChar (((j:ZMod q)-x)*h) := by
      have ch := map_nsmul_eq_pow (ZMod.stdAddChar (N:=q)) j h
      simp only [nsmul_eq_mul] at ch
      rw [← ch,← map_add_eq_mul]; congr 1; ring
    simp only [intervalMode,sum_mul,term]; rw [sum_comm]; simp_rw [orthogonal]
    have eq (j : ℕ) (hj : j ∈ range n) : (j:ZMod q)-x=0 ↔ j=x.val := by
      rw [sub_eq_zero]; constructor
      · intro h; have v := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hn)] at v
      · rintro rfl; simp
    by_cases inside : x.val<n
    · rw [ite_eq_left inside,sum_eq_single x.val]
      · simp
      · intro j hj ne; exact ite_eq_right (fun h => ne ((eq j hj).mp h))
      · exact fun h => (h (mem_range.mpr inside)).elim
    · rw [ite_eq_right inside]; apply sum_eq_zero; intro j hj; apply ite_eq_right
      intro e; exact inside ((eq j hj).mp e ▸ mem_range.mp hj)

#print axioms residue_prefix_modes

/-- Sharp interval of modular inverses starting at the residue o. -/
@[expose] noncomputable def intervalInverseSum (a o : ZMod q) (T : ℕ) : ℂ :=
  ∑ j ∈ range T, if IsUnit (o+(j:ZMod q)) then ZMod.stdAddChar (a*(o+(j:ZMod q))⁻¹) else 0

private lemma recover (a t : ZMod q) :
    (∑ x : (ZMod q)ˣ, if (↑(x⁻¹):ZMod q)=t then ZMod.stdAddChar (a*(x:ZMod q)) else 0) =
      if IsUnit t then ZMod.stdAddChar (a*t⁻¹) else 0 := by
  classical
  by_cases unit : IsUnit t
  · obtain ⟨y,rfl⟩ := unit
    rw [ite_eq_left y.isUnit,sum_eq_single y⁻¹]
    · simp [ZMod.inv_coe_unit]
    · intro z _ ne; apply ite_eq_right; intro eq; exact ne (inv_eq_iff_eq_inv.mp (Units.ext eq))
    · simp
  · rw [ite_eq_right unit]
    apply sum_eq_zero; intro x _; apply ite_eq_right; intro eq; exact unit (eq ▸ (x⁻¹).isUnit)

private lemma complete_interval (a o : ZMod q) (T : ℕ) :
    (q:ℂ)*intervalInverseSum a o T = ∑ h : ZMod q, intervalMode T h*
      ZMod.stdAddChar (h*o)*completeInverseSum a (-h) := by
  classical
  have charpow (h : ZMod q) (j : ℕ) : (ZMod.stdAddChar h)^j=ZMod.stdAddChar ((j:ZMod q)*h) := by
    simpa only [nsmul_eq_mul] using (map_nsmul_eq_pow (ZMod.stdAddChar) j h).symm
  have term (h : ZMod q) (j : ℕ) (x : (ZMod q)ˣ) :
      (ZMod.stdAddChar h)^j*ZMod.stdAddChar (h*o)*inversePhase a (-h) x =
        ZMod.stdAddChar (a*(x:ZMod q))*ZMod.stdAddChar ((o+(j:ZMod q)-(↑(x⁻¹):ZMod q))*h) := by
    rw [charpow]; dsimp only [inversePhase]; simp only [← map_add_eq_mul]; congr 1; ring
  have swap (h : ZMod q) : intervalMode T h*ZMod.stdAddChar (h*o)*completeInverseSum a (-h)=
      ∑ j ∈ range T, ∑ x : (ZMod q)ˣ,
        ZMod.stdAddChar (a*(x:ZMod q))*ZMod.stdAddChar ((o+(j:ZMod q)-(↑(x⁻¹):ZMod q))*h) := by
    dsimp only [intervalMode,completeInverseSum]
    simp only [sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro x _; exact term h j x
  simp_rw [swap]; rw [sum_comm]
  dsimp only [intervalInverseSum]; rw [mul_sum]
  apply sum_congr rfl; intro j _
  rw [sum_comm]; simp_rw [← mul_sum,orthogonal]
  rw [← recover,mul_sum]
  apply sum_congr rfl; intro x _
  by_cases same : (↑(x⁻¹):ZMod q)=o+(j:ZMod q)
  · simp [same,mul_comm]
  · have ne : o+(j:ZMod q)-(↑(x⁻¹):ZMod q)≠0 := sub_ne_zero.mpr (Ne.symm same)
    simp [same,ne]

/-- Interval completion, uniform in the initial residue, including repeated periods. -/
theorem interval_inverse_fourth (a o : ZMod q) (ha : IsUnit a) (T : ℕ) :
    ((q:ℝ)*‖intervalInverseSum a o T‖)^4 ≤
      2*(q:ℝ)^3*(q.divisors.card:ℝ)^3*((T:ℝ)+q*(1+Real.log q))^4 := by
  classical
  obtain ⟨k,_,largest⟩ := exists_max_image (univ : Finset (ZMod q)) (fun h => ‖completeInverseSum a (-h)‖) univ_nonempty
  have bd : (q:ℝ)*‖intervalInverseSum a o T‖≤((T:ℝ)+q*(1+Real.log q))*‖completeInverseSum a (-k)‖ := calc
    _ = ‖(q:ℂ)*intervalInverseSum a o T‖ := by rw [norm_mul,Complex.norm_natCast]
    _ ≤ ∑ h : ZMod q, ‖intervalMode T h*ZMod.stdAddChar (h*o)*completeInverseSum a (-h)‖ := by
      rw [complete_interval]; exact norm_sum_le _ _
    _ ≤ ∑ h : ZMod q, ‖intervalMode T h‖*‖completeInverseSum a (-k)‖ := by
      apply sum_le_sum; intro h hh
      rw [norm_mul,norm_mul,char_norm,mul_one]; exact mul_le_mul_of_nonneg_left (largest h hh) (norm_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (mode_sum (fun _ => T)) (norm_nonneg _)
  have powBd := pow_le_pow_left₀ (by positivity) bd 4
  nth_rw 2 [mul_pow] at powBd
  calc
    _ ≤ _ := powBd
    _ ≤ ((T:ℝ)+q*(1+Real.log q))^4*(2*(q:ℝ)^3*(q.divisors.card:ℝ)^3) :=
      mul_le_mul_of_nonneg_left (point_bound a (-k) ha) (Even.pow_nonneg (by decide : Even 4) _)
    _ = _ := by ring

#print axioms interval_inverse_fourth

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private noncomputable def amplitude (q : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (2*(q:ℝ)^3*(q.divisors.card:ℝ)^3))

private lemma amplitude_pow (q : ℕ) : (amplitude q)^4=2*(q:ℝ)^3*(q.divisors.card:ℝ)^3 := by
  rw [amplitude,show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

private lemma raw_interval (a o : ZMod q) (ha : IsUnit a) (T : ℕ) :
    (q:ℝ)*‖intervalInverseSum a o T‖≤amplitude q*((T:ℝ)+q*(1+Real.log q)) := by
  have qr : (1:ℝ)≤q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have lg := Real.log_nonneg qr
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  change ((q:ℝ)*‖intervalInverseSum a o T‖)^4 ≤ (amplitude q*((T:ℝ)+q*(1+Real.log q)))^4
  nth_rw 2 [mul_pow]; rw [amplitude_pow]
  exact interval_inverse_fourth a o ha T

@[expose] noncomputable def inverseSample (a : ZMod q) (n : ℕ) : ℂ :=
  if IsUnit (n:ZMod q) then ZMod.stdAddChar (a*(n:ZMod q)⁻¹) else 0

/-- The coprimality screen can be imposed at the original modulus F, even
when the additive character has a smaller conductor. -/
@[expose] noncomputable def screenedInverseSum (F A B : ℕ) (a : ZMod q) : ℂ :=
  ∑ n ∈ (Ioc A B).filter (fun n => n.Coprime F), inverseSample a n

private lemma inverse_interval (A B : ℕ) (a : ZMod q) :
    (∑ n ∈ Ioc A B, inverseSample a n)=intervalInverseSum a ((A+1:ℕ):ZMod q) (B-A) := by
  rw [← Ico_succ_succ_eq_Ioc, sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one,Nat.add_sub_add_right,intervalInverseSum,inverseSample,Nat.cast_add,Nat.cast_one]

lemma coprime_sum (F n : ℕ) (fp : 0<F) :
    (∑ d ∈ F.divisors.filter (fun d => d∣n), (μ d:ℤ))=if n.Coprime F then 1 else 0 := by
  have gp := Nat.gcd_pos_of_pos_right n fp
  have eq : F.divisors.filter (fun d => d∣n)=(n.gcd F).divisors := by
    ext d; simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]; have := fp.ne'; have := gp.ne'; tauto
  rw [eq]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (n.gcd F)) coe_zeta_mul_moebius
  simpa only [coe_zeta_mul_apply,ArithmeticFunction.one_apply,Nat.Coprime] using h

#print axioms coprime_sum

private lemma divisor_interval (A B d : ℕ) (dp : 0<d) (a : ZMod q) :
    (∑ n ∈ (Ioc A B).filter (fun n => d∣n),inverseSample a n) =
      ∑ k ∈ Ioc (A/d) (B/d), inverseSample a (d*k) := by
  apply sum_bij' (fun n _ => n/d) (fun k _ => d*k)
  · intro n hn; obtain ⟨hi,dv⟩ := mem_filter.mp hn
    apply mem_Ioc.mpr
    exact ⟨(Nat.div_lt_iff_lt_mul dp).mpr (by rw [Nat.div_mul_cancel dv]; exact (mem_Ioc.mp hi).1),
      Nat.div_le_div_right (mem_Ioc.mp hi).2⟩
  · intro k hk
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_right _ _⟩
    · simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul dp).mp (mem_Ioc.mp hk).1
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le dp).mp (mem_Ioc.mp hk).2
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro k _; exact Nat.mul_div_cancel_left _ dp
  · intro n hn; rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

private lemma screened_bound (F A B : ℕ) (fp : 0<F) (a : ZMod q) (ha : IsUnit a) :
    (q:ℝ)*‖screenedInverseSum F A B a‖≤
      F.divisors.card*(amplitude q*((B:ℝ)+q*(1+Real.log q))) := by
  classical
  have lg := Real.log_nonneg (show (1:ℝ)≤q by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
  have amp : 0≤amplitude q := Real.sqrt_nonneg _
  let S (d : ℕ) := ∑ n ∈ (Ioc A B).filter (fun n => d∣n), inverseSample a n
  have iden : screenedInverseSum F A B a = ∑ d ∈ F.divisors,(μ d:ℂ)*S d := by
    dsimp only [S,screenedInverseSum]
    simp only [sum_filter,mul_sum]; conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro n _
    have expand : (∑ d ∈ F.divisors, (μ d:ℂ)*(if d∣n then inverseSample a n else 0))=
        (∑ d ∈ F.divisors.filter (fun d => d∣n),(μ d:ℂ))*inverseSample a n := by
      rw [sum_mul,sum_filter]; apply sum_congr rfl; intro d _; split_ifs <;> simp
    rw [expand,← Int.cast_sum,coprime_sum F n fp]; split_ifs <;> simp
  have each (d : ℕ) (hd : d∈F.divisors) :
      (q:ℝ)*(‖(μ d:ℂ)‖*‖S d‖)≤amplitude q*((B:ℝ)+q*(1+Real.log q)) := by
    have dp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) fp
    have mu : ‖(μ d:ℂ)‖≤1 := by
      rw [Complex.norm_intCast]; exact_mod_cast (abs_moebius_le_one (n:=d))
    have first : ‖(μ d:ℂ)‖*‖S d‖≤‖S d‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right mu (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left first (Nat.cast_nonneg _)).trans ?_
    dsimp only [S]; rw [divisor_interval A B d dp a]
    by_cases hdu : IsUnit (d:ZMod q)
    · obtain ⟨D,hD⟩ := hdu
      let c := a*(↑(D⁻¹):ZMod q)
      have cu : IsUnit c := ha.mul (D⁻¹).isUnit
      have row (k : ℕ) : inverseSample a (d*k)=inverseSample c k := by
        dsimp only [inverseSample,c]; rw [Nat.cast_mul,← hD]
        by_cases ku : IsUnit (k:ZMod q)
        · obtain ⟨K,hK⟩ := ku
          rw [← hK,← Units.val_mul,ite_eq_left (D*K).isUnit,ite_eq_left K.isUnit,
            ZMod.inv_coe_unit,ZMod.inv_coe_unit,mul_inv_rev,Units.val_mul]; congr 1; ring
        · rw [ite_eq_right ku,ite_eq_right (fun h => ku (isUnit_of_mul_isUnit_right h))]
      simp_rw [row]; rw [inverse_interval]
      refine (raw_interval c _ cu _).trans (mul_le_mul_of_nonneg_left ?_ amp)
      exact add_le_add_left (by exact_mod_cast (Nat.sub_le _ _).trans (Nat.div_le_self B d)) _
    · have zero (k : ℕ) : inverseSample a (d*k)=0 := by
        simp only [inverseSample,Nat.cast_mul,ite_eq_right (fun h => hdu (isUnit_of_mul_isUnit_left h))]
      simp only [zero,sum_const_zero,norm_zero,mul_zero]; positivity
  have tri := mul_le_mul_of_nonneg_left (norm_sum_le F.divisors (fun d => (μ d:ℂ)*S d)) (Nat.cast_nonneg (α:=ℝ) q)
  rw [iden]
  simp only [norm_mul,mul_sum] at tri
  exact tri.trans (by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum each)

/-- Absolute Type I row sum with separate clipped intervals and unit inverse
numerators. No factorization hypothesis on either modulus is needed. -/
theorem screened_type_one_bound (F B : ℕ) (fp : 0<F) (D : Finset ℕ) (lo hi : ℕ → ℕ)
    (c : ℕ → ZMod q) (unit : ∀ d ∈ D,IsUnit (c d)) (cap : ∀ d ∈ D,hi d≤B) :
    ((q:ℝ)*∑ d ∈ D, ‖screenedInverseSum F (lo d) (hi d) (c d)‖)^4 ≤
      2*(q:ℝ)^3*(q.divisors.card:ℝ)^3*
        ((D.card:ℝ)*F.divisors.card*((B:ℝ)+q*(1+Real.log q)))^4 := by
  have amp : 0≤amplitude q := Real.sqrt_nonneg _
  have each (d : ℕ) (hd : d∈D) :
      (q:ℝ)*‖screenedInverseSum F (lo d) (hi d) (c d)‖≤F.divisors.card*(amplitude q*((B:ℝ)+q*(1+Real.log q))) :=
    (screened_bound F _ _ fp _ (unit d hd)).trans (by gcongr; exact_mod_cast cap d hd)
  have bd := sum_le_sum each
  rw [← mul_sum,sum_const,nsmul_eq_mul] at bd
  have res := pow_le_pow_left₀ (by positivity) bd 4
  refine res.trans_eq ?_
  rw [show (D.card:ℝ)*(F.divisors.card*(amplitude q*(B+q*(1+Real.log q))))=
    amplitude q*(D.card*F.divisors.card*(B+q*(1+Real.log q))) by ring,mul_pow,amplitude_pow]

#print axioms screened_type_one_bound

/-- Completion with a budget for the sum of the individual upper endpoints. -/
theorem length_type_one (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (N q : ℕ) [NeZero q], 0<N → q≤N →
    ∀ (D : Finset ℕ) (lo hi : ℕ → ℕ) (c : ℕ → ZMod q),
    (∀ d ∈ D, IsUnit (c d)) →
    let X := (N:ℝ)^((1:ℝ)/1000)
    (D.card:ℝ)≤X^m → (∑ d ∈ D,(hi d:ℝ))≤3*q*X^m →
    (∑ d ∈ D, ‖screenedInverseSum N (lo d) (hi d) (c d)‖)≤C*X^(m+753) := by
  obtain ⟨A,divisors⟩ := divisor_power_envelope 1000
  let K : ℝ := (A:ℝ)+1
  have kp : 1≤K := by dsimp [K]; linarith [Nat.cast_nonneg (α:=ℝ) A]
  have k0 : 0≤K := by linarith
  refine ⟨2008*K^2,by positivity,?_⟩
  intro N q inst hn qn D lo hi c unit X card total
  have np : (1:ℝ)≤N := by exact_mod_cast hn
  have xp : 1≤X := Real.one_le_rpow np (by norm_num)
  have xn : 0≤X := by linarith
  have qpos : 0<(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have exactN : X^1000=(N:ℝ) := by
    dsimp only [X]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have div (n : ℕ) (pos : 0<n) (le : n≤N) : (n.divisors.card:ℝ)≤K*X := by
    apply le_of_pow_le_pow_left₀ (n:=1000) (by decide) (mul_nonneg k0 xn)
    rw [mul_pow,exactN]
    have v := (divisors n pos).trans (Nat.mul_le_mul_left _ le)
    have ak : (A:ℝ)≤K^1000 := (show (A:ℝ)≤K by dsimp [K]; linarith).trans (le_self_pow₀ kp (by decide))
    exact (show (n.divisors.card:ℝ)^1000≤(A:ℝ)*N by exact_mod_cast v).trans (mul_le_mul_of_nonneg_right ak (Nat.cast_nonneg _))
  have qr : (q:ℝ)≤X^1000 := by rw [exactN]; exact_mod_cast qn
  have lg : Real.log q≤1000*X := by
    have t := Real.log_le_log qpos qr
    rw [Real.log_pow] at t; push_cast at t
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0<X)]
  have dt := div q (Nat.pos_of_ne_zero (NeZero.ne q)) qn
  have dn := div N hn le_rfl
  have lg0 := Real.log_natCast_nonneg q
  have amp : 0≤amplitude q := Real.sqrt_nonneg _
  have bound : amplitude q ≤ 2*K*X^751 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [amplitude_pow]
    calc
      _ ≤ 2*(X^1000)^3*(K*X)^3 := by gcongr
      _ = 2*K^3*X^3003 := by ring
      _ ≤ 2^4*K^4*X^3004 := by gcongr <;> norm_num
      _ = _ := by ring
  have time : (∑ d ∈ D, ((hi d:ℝ)+q*(1+Real.log q)))≤1004*q*X^m*X := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    have h := mul_le_mul card (mul_le_mul_of_nonneg_left (show 1+Real.log q≤1001*X by linarith)
      (Nat.cast_nonneg (α:=ℝ) q)) (by positivity) (by positivity)
    linarith only [total,h,mul_le_mul_of_nonneg_left xp (show 0≤(q:ℝ)*X^m by positivity)]
  apply le_of_mul_le_mul_left _ qpos
  calc
    _ ≤ (N.divisors.card:ℝ)*(amplitude q*∑ d ∈ D, ((hi d:ℝ)+q*(1+Real.log q))) := by
      simp only [mul_sum]; exact sum_le_sum fun d hd => screened_bound N _ _ hn _ (unit d hd)
    _ ≤ (K*X)*(2*K*X^751*(1004*q*X^m*X)) := by
      exact mul_le_mul dn (mul_le_mul bound time (sum_nonneg fun _ _ => by positivity)
        (by positivity)) (mul_nonneg amp (sum_nonneg fun _ _ => by positivity)) (by positivity)
    _ = _ := by ring

#print axioms length_type_one

/-- Power saving in the critical Type I range, with the original coprimality
screen and arbitrary independent sharp subintervals in all short rows. -/
theorem critical_screened_type_one_dyadic :
    ∃ C : ℝ, 0<C ∧ ∀ (N q B : ℕ) [NeZero q], 0<N → q≤N →
    ∀ (D : Finset ℕ) (lo hi : ℕ → ℕ) (c : ℕ → ZMod q),
    (∀ d ∈ D, IsUnit (c d)) → (∀ d ∈ D, hi d≤B) →
    let X := (N:ℝ)^((1:ℝ)/1000)
    X^920≤q → (B:ℝ)≤2*X^1001 → (D.card:ℝ)≤X^200 →
    (∑ d ∈ D, ‖screenedInverseSum N (lo d) (hi d) (c d)‖)≤C*X^973 := by
  obtain ⟨A,divisors⟩ := divisor_power_envelope 1000
  let K : ℝ := (A:ℝ)+1
  have kp : 1≤K := by dsimp [K]; linarith [Nat.cast_nonneg (α:=ℝ) A]
  have k0 : 0≤K := by linarith
  refine ⟨2006*K^2,by positivity,?_⟩
  intro N q B inst hn qn D lo hi c unit cap X qlo Bhi Dhi
  have np : (1:ℝ)≤N := by exact_mod_cast hn
  have xp : 1≤X := Real.one_le_rpow np (by norm_num)
  have xn : 0≤X := by linarith
  have qpos : 0<(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have exactN : X^1000=(N:ℝ) := by
    dsimp only [X]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have div (n : ℕ) (pos : 0<n) (le : n≤N) : (n.divisors.card:ℝ)≤K*X := by
    apply le_of_pow_le_pow_left₀ (n:=1000) (by decide) (mul_nonneg k0 xn)
    rw [mul_pow,exactN]
    have v := (divisors n pos).trans (Nat.mul_le_mul_left _ le)
    have ak : (A:ℝ)≤K^1000 := (show (A:ℝ)≤K by dsimp [K]; linarith).trans (le_self_pow₀ kp (by decide))
    exact (show (n.divisors.card:ℝ)^1000≤(A:ℝ)*N by exact_mod_cast v).trans (mul_le_mul_of_nonneg_right ak (Nat.cast_nonneg _))
  have qr : (q:ℝ)≤X^1000 := by rw [exactN]; exact_mod_cast qn
  have lg : Real.log q≤1000*X := by
    have t := Real.log_le_log qpos qr
    rw [Real.log_pow] at t; push_cast at t
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0<X)]
  -- Keep the q³ from the fourth moment until the q⁴ on the left
  -- can absorb it. Bounding the amplitude and B/q separately loses here.
  have time : (B:ℝ)+q*(1+Real.log q)≤1003*X^1001 := by
    have cost : 1+Real.log q≤1001*X := by linarith
    have lg0 := Real.log_natCast_nonneg q
    have h := mul_le_mul qr cost (by positivity) (by positivity)
    linarith only [h,Bhi]
  have bound := screened_type_one_bound N B hn D lo hi c unit cap
  have dt := div q (Nat.pos_of_ne_zero (NeZero.ne q)) qn
  have dn := div N hn le_rfl
  have lg0 := Real.log_natCast_nonneg q
  apply le_of_mul_le_mul_left _ qpos
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  apply bound.trans
  calc
    _ ≤ 2*(q:ℝ)^3*(K*X)^3*(X^200*(K*X)*(1003*X^1001))^4 := by gcongr
    _ = 2*1003^4*(q:ℝ)^3*K^7*X^4811 := by ring
    _ ≤ 2*1003^4*(q:ℝ)^3*K^8*(X^920*X^3892) := by
      rw [←pow_add]; gcongr <;> norm_num
    _ ≤ 2006^4*(q:ℝ)^3*K^8*(q*X^3892) := by gcongr; norm_num
    _ = _ := by ring

#print axioms critical_screened_type_one_dyadic

theorem critical_screened_type_one :
    ∃ C : ℝ, 0<C ∧ ∀ (N q B : ℕ) [NeZero q], 0<N → q≤N →
    ∀ (D : Finset ℕ) (lo hi : ℕ → ℕ) (c : ℕ → ZMod q),
    (∀ d ∈ D, IsUnit (c d)) → (∀ d ∈ D, hi d≤B) →
    let X := (N:ℝ)^((1:ℝ)/1000)
    X^920≤q → (B:ℝ)≤X^1001 → (D.card:ℝ)≤X^200 →
    (∑ d ∈ D, ‖screenedInverseSum N (lo d) (hi d) (c d)‖)≤C*X^973 := by
  obtain ⟨C,cp,h⟩ := critical_screened_type_one_dyadic
  refine ⟨C,cp,?_⟩
  intro N q B inst hn qn D lo hi c cu cap X qlo b row
  exact h N q B hn qn D lo hi c cu cap qlo (b.trans (by linarith [pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) N) ((1:ℝ)/1000)) 1001])) row

#print axioms critical_screened_type_one

private noncomputable def logStep (j : ℕ) : ℝ := Real.log (j+1:ℕ)-Real.log j

private lemma logStep_nonneg (j : ℕ) : 0≤logStep j := by
  cases j with
  | zero => simp [logStep]
  | succ j =>
    apply sub_nonneg.mpr
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)

private lemma logStep_sum (B : ℕ) : (∑ j ∈ range B,logStep j)=Real.log B := by
  induction B with
  | zero => simp
  | succ B ih => rw [sum_range_succ,ih]; dsimp only [logStep]; ring

private lemma log_parts (F A H B : ℕ) (hb : H≤B) (a : ZMod q) :
    (∑ n ∈ (Ioc A H).filter (fun n => n.Coprime F), (Real.log n:ℂ)*inverseSample a n)=
      ∑ j ∈ range B,(logStep j:ℂ)*screenedInverseSum F (max A j) H a := by
  classical
  let E := (Ioc A H).filter (fun n => n.Coprime F)
  have suffix (j : ℕ) : (Ioc (max A j) H).filter (fun n => n.Coprime F) = E.filter (fun n => j<n) := by
    ext n; simp only [E,mem_filter,mem_Ioc,max_lt_iff]; tauto
  have ex (j : ℕ) : screenedInverseSum F (max A j) H a = ∑ n ∈ E, if j<n then inverseSample a n else 0 := by
    rw [screenedInverseSum,suffix,sum_filter]
  simp_rw [ex,mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro n hn
  have nB := (mem_Ioc.mp (mem_filter.mp hn).1).2.trans hb
  have vals : (range B).filter (fun j => j<n)=range n := by ext i; simp; omega
  calc
    _ = (∑ j ∈ (range B).filter (fun j => j<n),(logStep j:ℂ))*inverseSample a n := by
      rw [vals,← Complex.ofReal_sum,logStep_sum]
    _ = _ := by rw [sum_mul,sum_filter]; apply sum_congr rfl; intro j _; split_ifs <;> simp

/-- The logarithm on the free variable in the Type I convolution. -/
theorem critical_log_type_one_dyadic :
    ∃ C : ℝ, 0<C ∧ ∀ (N q B : ℕ) [NeZero q], 0<N → q≤N →
    ∀ (D : Finset ℕ) (lo hi : ℕ → ℕ) (c : ℕ → ZMod q),
    (∀ d ∈ D, IsUnit (c d)) → (∀ d ∈ D, hi d≤B) →
    let X := (N:ℝ)^((1:ℝ)/1000)
    X^920≤q → (B:ℝ)≤2*X^1001 → (D.card:ℝ)≤X^200 →
    (∑ d ∈ D, ‖∑ n ∈ (Ioc (lo d) (hi d)).filter (fun n => n.Coprime N),
      (Real.log n:ℂ)*inverseSample (c d) n‖)≤C*X^973*Real.log B := by
  classical
  obtain ⟨C,cp,plain⟩ := critical_screened_type_one_dyadic
  refine ⟨C,cp,?_⟩
  intro N q B inst hn qn D lo hi c unit cap X qlo Bhi Dhi
  let row (d j : ℕ) := screenedInverseSum N (max (lo d) j) (hi d) (c d)
  have each (d : ℕ) (hd : d∈D) :
      ‖∑ n ∈ (Ioc (lo d) (hi d)).filter (fun n => n.Coprime N),(Real.log n:ℂ)*inverseSample (c d) n‖≤
      ∑ j ∈ range B,logStep j*‖row d j‖ := by
    rw [log_parts N (lo d) (hi d) B (cap d hd)]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [row,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (logStep_nonneg _)]
  calc
    _ ≤ _ := sum_le_sum each
    _ = ∑ j ∈ range B,logStep j*(∑ d ∈ D, ‖row d j‖) := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ j ∈ range B,logStep j*(C*X^973) := by
      apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (plain N q B hn qn D (fun d => max (lo d) j) hi c unit cap qlo Bhi Dhi)
        (logStep_nonneg j)
    _ = _ := by rw [← sum_mul,logStep_sum,mul_comm]

#print axioms critical_log_type_one_dyadic

theorem length_log_type_one (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (N q B : ℕ) [NeZero q], 0<N → q≤N →
    ∀ (D : Finset ℕ) (lo hi : ℕ → ℕ) (c : ℕ → ZMod q),
    (∀ d ∈ D, IsUnit (c d)) → (∀ d ∈ D, hi d≤B) →
    let X := (N:ℝ)^((1:ℝ)/1000)
    (D.card:ℝ)≤X^m → (∑ d ∈ D,(hi d:ℝ))≤3*q*X^m →
    (∑ d ∈ D, ‖∑ n ∈ (Ioc (lo d) (hi d)).filter (fun n => n.Coprime N),
      (Real.log n:ℂ)*inverseSample (c d) n‖)≤C*X^(m+753)*Real.log B := by
  classical
  obtain ⟨C,cp,plain⟩ := length_type_one m
  refine ⟨C,cp,?_⟩
  intro N q B inst hn qn D lo hi c unit cap X card total
  let row (d j : ℕ) := screenedInverseSum N (max (lo d) j) (hi d) (c d)
  have each (d : ℕ) (hd : d∈D) :
      ‖∑ n ∈ (Ioc (lo d) (hi d)).filter (fun n => n.Coprime N),(Real.log n:ℂ)*inverseSample (c d) n‖≤
      ∑ j ∈ range B,logStep j*‖row d j‖ := by
    rw [log_parts N (lo d) (hi d) B (cap d hd)]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [row,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (logStep_nonneg _)]
  calc
    _ ≤ _ := sum_le_sum each
    _ = ∑ j ∈ range B,logStep j*(∑ d ∈ D, ‖row d j‖) := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ j ∈ range B,logStep j*(C*X^(m+753)) := by
      apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (plain N q hn qn D (fun d => max (lo d) j) hi c unit card total)
        (logStep_nonneg j)
    _ = _ := by rw [← sum_mul,logStep_sum,mul_comm]

#print axioms length_log_type_one

theorem critical_log_type_one :
    ∃ C : ℝ, 0<C ∧ ∀ (N q B : ℕ) [NeZero q], 0<N → q≤N →
    ∀ (D : Finset ℕ) (lo hi : ℕ → ℕ) (c : ℕ → ZMod q),
    (∀ d ∈ D, IsUnit (c d)) → (∀ d ∈ D, hi d≤B) →
    let X := (N:ℝ)^((1:ℝ)/1000)
    X^920≤q → (B:ℝ)≤X^1001 → (D.card:ℝ)≤X^200 →
    (∑ d ∈ D, ‖∑ n ∈ (Ioc (lo d) (hi d)).filter (fun n => n.Coprime N),
      (Real.log n:ℂ)*inverseSample (c d) n‖)≤C*X^973*Real.log B := by
  obtain ⟨C,cp,h⟩ := critical_log_type_one_dyadic
  refine ⟨C,cp,?_⟩
  intro N q B inst hn qn D lo hi c cu cap X qlo b row
  exact h N q B hn qn D lo hi c cu cap qlo (b.trans (by linarith [pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) N) ((1:ℝ)/1000)) 1001])) row

#print axioms critical_log_type_one

end HypothesisS
