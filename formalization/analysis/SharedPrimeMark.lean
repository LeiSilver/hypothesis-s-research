module

public import RoughPrimeGrid

/-! Shared prime marks in the signed small-input rows on one critical packet. -/
public section
namespace HypothesisS

private lemma short_signed_eq {N a b : ℕ} [NeZero N] (e f : Bool)
    (ap : 0<a) (small : a+b<N)
    (h : (if e then (a:ZMod N) else -a)=(if f then (b:ZMod N) else -b)) :
    e=f ∧ a=b := by
  have same (eq : (a:ZMod N)=b) : a=b := by
    have v := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast_of_lt (show a<N by omega),ZMod.val_natCast_of_lt (show b<N by omega)] using v
  have opposite (eq : (a:ZMod N)+(b:ZMod N)=0) : False := by
    rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff] at eq
    exact small.not_ge (Nat.le_of_dvd (by omega) eq)
  cases e <;> cases f <;> simp at h ⊢
  · exact same h
  · exact opposite (by linear_combination -h)
  · exact opposite (by linear_combination h)
  · exact same h

/-- A mark with cofactor t can approach a signed rational class b/h only
after the cross-products wrap around the modulus, unless t divides h*n. -/
theorem marked_residue_separation {N : ℕ} [NeZero N] (p t n h b : ℕ) (e f : Bool)
    (hp : 0<h) (np : 0<n) (indiv : ¬t∣h*n)
    (row : (p:ZMod N)*t=(if e then (n:ZMod N) else -n))
    (near : (p:ZMod N)*h=(if f then (b:ZMod N) else -b)) : N≤b*t+h*n := by
  by_contra! short
  have cross : (if e then ((h*n:ℕ):ZMod N) else -(h*n:ℕ))=
      (if f then ((b*t:ℕ):ZMod N) else -(b*t:ℕ)) := by
    calc
      _ = (if e then (n:ZMod N) else -n)*h := by cases e <;> simp [mul_comm]
      _ = (if f then (b:ZMod N) else -b)*t := by rw [←row,←near]; ring
      _ = _ := by cases f <;> simp [mul_comm]
  have eq := (short_signed_eq e f (Nat.mul_pos hp np) (by omega) cross).2
  exact indiv (eq ▸ dvd_mul_left t b)

#print axioms marked_residue_separation

private lemma equal_base_gap {q i j : ℕ} (prime : q.Prime) (diff : i<j) : 2*q^i≤q^j := by
  calc
    _ ≤ q*q^i := Nat.mul_le_mul_right _ prime.two_le
    _ = q^(i+1) := by rw [pow_succ,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right prime.pos diff

private lemma critical_cross_labels {N : ℕ} [NeZero N] (p n m t s : ℕ) (e f : Bool) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    0<n → 0<m → 0<s → 2*(n:ℝ)≤X → 2*(m:ℝ)≤X →
    (t:ℝ)<X^999 → (s:ℝ)<X^999 →
    (p:ZMod N)*t=(if e then (n:ZMod N) else -n) →
    (p:ZMod N)*s=(if f then (m:ZMod N) else -m) → e=f ∧ s*n=t*m := by
  intro X np mp sp ns ms tc sc row₁ row₂
  have xp : 0<X := Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) _
  have eqN : X^1000=(N:ℝ) := by
    dsimp only [X]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have small : s*n+t*m<N := by
    have h := mul_lt_mul_of_pos_right sc (by exact_mod_cast np : 0<(n:ℝ))
    have k := mul_lt_mul_of_pos_right tc (by exact_mod_cast mp : 0<(m:ℝ))
    have sum := mul_le_mul_of_nonneg_left (show (n:ℝ)+m≤X by linarith only [ns,ms]) (pow_nonneg xp.le 999)
    rw [mul_add,show X^999*X=X^1000 by ring,eqN] at sum
    exact_mod_cast (by linarith only [h,k,sum] : (s:ℝ)*n+t*m<N)
  have cross : (if e then ((s*n:ℕ):ZMod N) else -(s*n:ℕ))=
      (if f then ((t*m:ℕ):ZMod N) else -(t*m:ℕ)) := by
    calc
      _ = (if e then (n:ZMod N) else -n)*s := by cases e <;> simp [mul_comm]
      _ = (if f then (m:ZMod N) else -m)*t := by rw [← row₁,← row₂]; ring
      _ = _ := by cases f <;> simp [mul_comm]
  exact short_signed_eq e f (Nat.mul_pos sp np) small cross

/-- With coprime cofactors a residue class of surviving marks determines its signed label and
cofactor on the union of all critical heights, including different packets. -/
theorem critical_coprime_residue_unique {N : ℕ} [NeZero N] (p q n m t s : ℕ) (e f : Bool) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    ⌊2*X^1002⌋₊<p → ⌊2*X^1002⌋₊<q → (p:ZMod N)=q → 2*(n:ℝ)≤X → 2*(m:ℝ)≤X → 0<n → 0<m → 0<s →
    n.Coprime t → m.Coprime s → (p:ℝ)*t≤2*X^2001 → (q:ℝ)*s≤2*X^2001 →
    (p:ZMod N)*t=(if e then (n:ZMod N) else -n) →
    (q:ZMod N)*s=(if f then (m:ZMod N) else -m) → n=m ∧ t=s ∧ e=f := by
  intro X hp hq same ns ms np mp sp nt mc tc sc row₁ row₂
  rw [← same] at row₂
  obtain ⟨sgn,ratio⟩ := critical_cross_labels p n m t s e f np mp sp ns ms
    (even_tail_cofactor_bound (X^2001) p t le_rfl hp tc)
    (even_tail_cofactor_bound (X^2001) q s le_rfl hq sc) row₁ row₂
  have nm : n∣m := nt.dvd_of_dvd_mul_left (ratio ▸ dvd_mul_left n s)
  have mn : m∣n := mc.dvd_of_dvd_mul_left (ratio.symm ▸ dvd_mul_left m t)
  obtain rfl := Nat.dvd_antisymm nm mn
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right np ratio.symm,sgn⟩

#print axioms critical_coprime_residue_unique

/-- A surviving prime shared by distinct small prime-power rows has a common
sign and an integer cofactor ratio, with the common product in class ±1. -/
theorem critical_shared_mark {N : ℕ} [NeZero N] (W : ℝ) (p n m t s : ℕ) (e f : Bool) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → W≤X^2001 → ⌊2*X^1002⌋₊<p → 2*(n:ℝ)≤X → 2*(m:ℝ)≤X →
    IsPrimePow n → IsPrimePow m → n≠m → n.Coprime N →
    W<(p:ℝ)*t → (p:ℝ)*t<2*W → W<(p:ℝ)*s → (p:ℝ)*s<2*W →
    (p:ZMod N)*t=(if e then (n:ZMod N) else -n) →
    (p:ZMod N)*s=(if f then (m:ZMod N) else -m) →
    e=f ∧ ∃ k : ℕ, 0<k ∧ t=n*k ∧ s=m*k ∧ (p:ZMod N)*k=(if e then 1 else -1) := by
  intro X x2 wh hp ns ms pn pm diff nc lt₁ hi₁ lt₂ hi₂ row₁ row₂
  have xp : 0<X := by linarith
  have pp : 0<(p:ℝ) := (show 0≤2*X^1002 by positivity).trans_lt (Nat.lt_of_floor_lt hp)
  have wp : 0<W := by linarith only [lt₁,hi₁]
  have tp : 0<t := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.cast_zero,mul_zero] at lt₁; linarith)
  have sp : 0<s := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.cast_zero,mul_zero] at lt₂; linarith)
  have sn2 : s<2*t := by
    have h : (p:ℝ)*s<p*(2*(t:ℝ)) := by linarith only [hi₂,lt₁]
    exact_mod_cast (lt_of_mul_lt_mul_left h pp.le)
  have tn2 : t<2*s := by
    have h : (p:ℝ)*t<p*(2*(s:ℝ)) := by linarith only [hi₁,lt₂]
    exact_mod_cast (lt_of_mul_lt_mul_left h pp.le)
  have tc := even_tail_cofactor_bound W p t wh hp hi₁.le
  have sc := even_tail_cofactor_bound W p s wh hp hi₂.le
  obtain ⟨q,i,prime,ip,qi⟩ := (isPrimePow_nat_iff _).mp pn
  obtain ⟨r,j,prime',jp,rj⟩ := (isPrimePow_nat_iff _).mp pm
  have np : 0<n := qi ▸ pow_pos prime.pos i
  have mp : 0<m := rj ▸ pow_pos prime'.pos j
  obtain ⟨sign,ratio⟩ := critical_cross_labels p n m t s e f np mp sp ns ms tc sc row₁ row₂
  have cop : n.Coprime m := by
    by_cases base : q=r
    · subst r
      have neq : i≠j := by intro eq; subst j; exact diff (qi.symm.trans rj)
      rcases lt_or_gt_of_ne neq with ij|ji
      · have gap := equal_base_gap prime ij
        rw [qi,rj] at gap
        have a := Nat.mul_le_mul_left t gap
        have b := Nat.mul_lt_mul_of_pos_right sn2 np
        nlinarith only [a,b,ratio]
      · have gap := equal_base_gap prime ji
        rw [qi,rj] at gap
        have a := Nat.mul_le_mul_left s gap
        have b := Nat.mul_lt_mul_of_pos_right tn2 mp
        nlinarith only [a,b,ratio]
    · rw [← qi,← rj]; exact ((Nat.coprime_primes prime prime').mpr base).pow i j
  have dv : n∣t := cop.dvd_of_dvd_mul_right (ratio ▸ dvd_mul_left n s)
  obtain ⟨k,tk⟩ := dv
  have sk : s=m*k := by
    apply Nat.eq_of_mul_eq_mul_right np
    rw [ratio,tk]; ring
  have kr : (p:ZMod N)*k=(if e then 1 else -1) := by
    apply ((ZMod.isUnit_iff_coprime n N).mpr nc).mul_left_cancel
    calc
      _ = (p:ZMod N)*t := by rw [tk]; push_cast; ring
      _ = _ := by rw [row₁]; cases e <;> simp
  have kp : 0<k := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at tk; omega)
  exact ⟨sign,k,kp,tk,sk,kr⟩

#print axioms critical_shared_mark

/-- After removing its multiples from each input row, a mark occurs in
at most one small prime-power row in the packet. -/
theorem critical_unshared_row {N : ℕ} [NeZero N] (W : ℝ) (p n m t s : ℕ) (e f : Bool) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    2≤X → W≤X^2001 → ⌊2*X^1002⌋₊<p → 2*(n:ℝ)≤X → 2*(m:ℝ)≤X →
    IsPrimePow n → IsPrimePow m → n.Coprime N → ¬n∣t →
    W<(p:ℝ)*t → (p:ℝ)*t<2*W → W<(p:ℝ)*s → (p:ℝ)*s<2*W →
    (p:ZMod N)*t=(if e then (n:ZMod N) else -n) →
    (p:ZMod N)*s=(if f then (m:ZMod N) else -m) → n=m := by
  intro X x2 wh hp ns ms pn pm nc indiv lo₁ hi₁ lo₂ hi₂ row₁ row₂
  by_contra diff
  obtain ⟨_,k,_,tk,_,_⟩ := critical_shared_mark W p n m t s e f x2 wh hp ns ms
    pn pm diff nc lo₁ hi₁ lo₂ hi₂ row₁ row₂
  exact indiv ⟨k,tk⟩

#print axioms critical_unshared_row

open Filter

/-- The mixed small-input cutoff is eventually below any fixed positive power. -/
theorem mixed_labels_fit_power (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ N : ℕ in atTop, 4*(Real.log N)^2*(Real.log (Real.log N))^4≤(N:ℝ)^δ := by
  have h := (isLittleO_log_rpow_rpow_atTop (6:ℝ) hδ).bound
    (by norm_num : 0<(1:ℝ)/4)
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (p := fun x : ℝ =>
    4*(Real.log x)^2*(Real.log (Real.log x))^4≤x^δ)
  filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (0:ℝ)] with x bound lx xn
  have lp : 0≤Real.log x := by linarith
  have lg := Real.log_nonneg lx
  have ll : Real.log (Real.log x)≤Real.log x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0<Real.log x)]
  have smaller := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lg ll 4) (pow_nonneg lp 2)
  change ‖Real.log x ^ (6:ℝ)‖≤1/4*‖x^δ‖ at bound
  rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg lp _),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg xn _)] at bound
  nlinarith only [bound,smaller]

#print axioms mixed_labels_fit_power

/-- The actual polylogarithmic small-input range in Theorem 12.2 satisfies
the size condition in the shared-mark classification for all large moduli. -/
theorem mixed_labels_fit_critical :
    ∀ᶠ N : ℕ in atTop, 4*(Real.log N)^2*(Real.log (Real.log N))^4≤(N:ℝ)^((1:ℝ)/1000) := by
  exact mixed_labels_fit_power _ (by norm_num)

#print axioms mixed_labels_fit_critical

/-- All short projective relations between two marks with primitive label/cofactor
fractions and coprime cofactors lie on a single explicitly determined integer ray. -/
theorem critical_short_mark_ratio {N : ℕ} [NeZero N] (p q t s n m h k : ℕ) (e f : Bool) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    ⌊2*X^1002⌋₊<p → ⌊2*X^1002⌋₊<q →
    (p:ℝ)*t≤2*X^2001 → (q:ℝ)*s≤2*X^2001 →
    0<t → 0<s → 0<n → 0<m → 0<h → 0<k →
    2*((h*n:ℕ):ℝ)≤X → 2*((k*m:ℕ):ℝ)≤X →
    n.Coprime t → m.Coprime s → t.Coprime s →
    (p:ZMod N)*t=(if e then (n:ZMod N) else -n) →
    (q:ZMod N)*s=(if f then (m:ZMod N) else -m) →
    ((h:ZMod N)*p=k*q ∨ (h:ZMod N)*p= -(k*q)) →
    ∃ l : ℕ, 0<l ∧ h=t*(m/n.gcd m)*l ∧ k=s*(n/n.gcd m)*l := by
  intro X hp hq wt ws tp sp np mp hp' kp short₁ short₂ nt ms ts left right near
  have tc := even_tail_cofactor_bound (X^2001) p t le_rfl hp wt
  have sc := even_tail_cofactor_bound (X^2001) q s le_rfl hq ws
  have r₁ : (((h*p:ℕ):ZMod N)*t)=(if e then ((h*n:ℕ):ZMod N) else -(h*n:ℕ)) := by
    rw [Nat.cast_mul,mul_assoc,left]; cases e <;> simp
  have r₂ : ((k:ZMod N)*q)*s=(if f then ((k*m:ℕ):ZMod N) else -(k*m:ℕ)) := by
    rw [mul_assoc,right]; cases f <;> simp
  have eq : s*(h*n)=t*(k*m) := by
    rcases near with same|neg
    · exact (critical_cross_labels (h*p) (h*n) (k*m) t s e f (Nat.mul_pos hp' np)
        (Nat.mul_pos kp mp) sp short₁ short₂ tc sc r₁ (by rw [Nat.cast_mul,same]; exact r₂)).2
    · apply (critical_cross_labels (h*p) (h*n) (k*m) t s e (!f) (Nat.mul_pos hp' np)
        (Nat.mul_pos kp mp) sp short₁ short₂ tc sc r₁ _).2
      rw [Nat.cast_mul,neg,neg_mul,r₂]; cases f <;> simp
  have th : t∣h := nt.symm.dvd_of_dvd_mul_right (ts.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_right t (k*m)))
  have sk : s∣k := ms.symm.dvd_of_dvd_mul_right (ts.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right s (h*n)))
  obtain ⟨a,ha⟩ := th
  obtain ⟨b,kb⟩ := sk
  have ratio : a*n=b*m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos sp tp)
    calc
      (s*t)*(a*n) = s*(h*n) := by rw [ha]; ring
      _ = t*(k*m) := eq
      _ = _ := by rw [kb]; ring
  let d := n.gcd m
  have dp : 0<d := Nat.gcd_pos_of_pos_left m np
  have nd : n/d*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have md : m/d*d=m := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have nc : (n/d).Coprime (m/d) := Nat.coprime_div_gcd_div_gcd dp
  have mp' : 0<m/d := Nat.div_pos (Nat.le_of_dvd mp (Nat.gcd_dvd_right ..)) dp
  have reduced : a*(n/d)=b*(m/d) := by
    apply Nat.eq_of_mul_eq_mul_right dp
    simpa only [Nat.mul_assoc,nd,md] using ratio
  have ma : m/d∣a := nc.symm.dvd_of_dvd_mul_right (reduced.symm ▸ dvd_mul_left (m/d) b)
  obtain ⟨l,al⟩ := ma
  have bl : b=n/d*l := by
    apply Nat.eq_of_mul_eq_mul_right mp'
    rw [←reduced,al]; ring
  have lp : 0<l := Nat.pos_of_ne_zero (by intro z; rw [ha,al,z] at hp'; simp at hp')
  exact ⟨l,lp,by rw [ha,al]; simp [d,Nat.mul_assoc],by rw [kb,bl]; simp [d,Nat.mul_assoc]⟩

#print axioms critical_short_mark_ratio

end HypothesisS
