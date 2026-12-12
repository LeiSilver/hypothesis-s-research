module
public import InverseCompletion
public import PrimeSpacing

/-! Inverse pair counts and one-sided fourth moments for the critical Type II sums. -/
public section
open Finset Complex AddChar
open scoped ComplexConjugate
namespace HypothesisS
variable {q : ℕ} [NeZero q]

private def invres (q x : ℕ) : ZMod q := (x:ZMod q)⁻¹
private def isum (q : ℕ) (p : ℕ × ℕ) := invres q p.1+invres q p.2
private def pairs (A : Finset ℕ) (z : ZMod q) := (A ×ˢ A).filter (fun p => isum q p=z)

private lemma short_multiplier (z : ZMod q) (T K : ℕ) (kp : 0<K) (room : q≤T*K) :
    ∃ t : ℕ, 0<t ∧ t≤T ∧ ∃ u : ℤ, u.natAbs≤K ∧ (u:ZMod q)=t*z := by
  let val (i : ℕ) := ((i:ZMod q)*z).val
  have hit := exists_ne_map_eq_of_card_lt_of_maps_to (s:=range (T+1)) (t:=range T)
    (f:=fun i => val i/K) (by simp) (fun i _ => mem_range.mpr ((Nat.div_lt_iff_lt_mul kp).mpr ((ZMod.val_lt _).trans_le room)))
  obtain ⟨i,hi,j,hj,ne,eq⟩ := hit
  have make (i j : ℕ) (ij : i<j) (hi : i≤T) (hj : j≤T) (same : val i/K=val j/K) :
      ∃ t : ℕ, 0<t ∧ t≤T ∧ ∃ u : ℤ, u.natAbs≤K ∧ (u:ZMod q)=t*z := by
    refine ⟨j-i,by omega,by omega,(val j:ℤ)-val i,?_,?_⟩
    · have h1 := Nat.mod_add_div (val i) K; have h2 := Nat.mod_add_div (val j) K
      have m1 := Nat.mod_lt (val i) kp; have m2 := Nat.mod_lt (val j) kp
      rw [same] at h1; omega
    · push_cast [Nat.cast_sub ij.le]; simp only [val,ZMod.natCast_zmod_val,sub_mul]
  have il := mem_range.mp hi; have jl := mem_range.mp hj
  rcases lt_or_gt_of_ne ne with h|h
  · exact make i j h (by omega) (by omega) eq
  · exact make j i h (by omega) (by omega) eq.symm

omit [NeZero q] in
private lemma inv_eq (x : ℕ) (hx : x.Coprime q) : (x:ZMod q)*invres q x=1 :=
  ZMod.coe_mul_inv_eq_one _ hx
omit [NeZero q] in
private lemma pair_line {A : Finset ℕ} {z : ZMod q} (p : ℕ × ℕ) (hp : p∈pairs A z)
    (cop : ∀ x ∈ A,x.Coprime q) :
    z*((p.1:ZMod q)*p.2)=p.1+p.2 := by
  obtain ⟨ab,h⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp ab
  rw [← h]; dsimp only [isum]
  linear_combination (p.2:ZMod q)*inv_eq _ (cop _ ha)+(p.1:ZMod q)*inv_eq _ (cop _ hb)

omit [NeZero q] in
private lemma row_unique {A : Finset ℕ} {z : ZMod q}
    (cap : ∀ x ∈ A,x<q) (cop : ∀ x ∈ A,x.Coprime q)
    {p r : ℕ × ℕ} (hp : p∈pairs A z) (hr : r∈pairs A z) (one : p.1=r.1) : p=r := by
  have eq : invres q p.2=invres q r.2 := by
    have a := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
    dsimp only [isum] at a; rwa [one,add_right_inj] at a
  have py := (mem_product.mp (mem_filter.mp hp).1).2
  have ry := (mem_product.mp (mem_filter.mp hr).1).2
  have same : (p.2:ZMod q)=r.2 := by
    have l := inv_eq p.2 (cop _ py); rw [eq] at l
    linear_combination (r.2:ZMod q)*l - (p.2:ZMod q)*inv_eq r.2 (cop _ ry)
  exact Prod.ext one (((ZMod.natCast_eq_natCast_iff _ _ _).mp same).eq_of_lt_of_lt (cap _ py) (cap _ ry))

omit [NeZero q] in
private lemma pair_cap {A : Finset ℕ} (z : ZMod q) (cap : ∀ x ∈ A,x<q) (cop : ∀ x ∈ A,x.Coprime q) :
    (pairs A z).card≤A.card := card_le_card_of_injOn Prod.fst
      (fun _ h => (mem_product.mp (mem_filter.mp h).1).1) (fun _ h _ h' eq => row_unique cap cop h h' eq)

private def defect (t : ℕ) (u : ℤ) (p : ℕ × ℕ) : ℤ := u*p.1*p.2-t*(p.1+p.2)
private def leftFactor (t : ℕ) (u : ℤ) (x : ℕ) : ℤ := u*x-t

private lemma factor_identity (t : ℕ) (u : ℤ) (p : ℕ × ℕ) :
    leftFactor t u p.1 * leftFactor t u p.2=(t:ℤ)^2+u*defect t u p := by
  dsimp only [leftFactor,defect]; ring

omit [NeZero q] in
private lemma defect_dvd {A : Finset ℕ} {z : ZMod q} (t : ℕ) (u : ℤ)
    (rel : (u:ZMod q)=t*z) (p : ℕ × ℕ) (hp : p∈pairs A z) (cop : ∀ x ∈ A,x.Coprime q) :
    (q:ℤ)∣defect t u p := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  dsimp only [defect]; push_cast; rw [rel]; linear_combination (t:ZMod q)*pair_line p hp cop

omit [NeZero q] in
private lemma factor_ne {A : Finset ℕ} {z : ZMod q} (t : ℕ) (tp : 0<t) (tq : t<q) (u : ℤ)
    (rel : (u:ZMod q)=t*z) (p : ℕ × ℕ) (hp : p∈pairs A z) (cop : ∀ x ∈ A,x.Coprime q) :
    leftFactor t u p.1≠0 := by
  intro eq
  have e := congrArg (fun n : ℤ => (n:ZMod q)) eq
  simp only [leftFactor,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_zero,sub_eq_zero] at e
  have ht : (t:ZMod q)=0 := by
    have h : (t:ZMod q)*p.1=0 := by
      linear_combination (p.2:ZMod q)*e - (t:ZMod q)*pair_line p hp cop -
        (p.1:ZMod q)*p.2*rel
    have hx := inv_eq p.1 (cop _ (mem_product.mp (mem_filter.mp hp).1).1)
    linear_combination (invres q p.1)*h - (t:ZMod q)*hx
  exact (Nat.not_le_of_gt tq) (Nat.le_of_dvd tp ((ZMod.natCast_eq_zero_iff _ _).mp ht))

-- The first factor gives a signed divisor, which determines the pair.
omit [NeZero q] in
private lemma fixed_defect {A : Finset ℕ} {z : ZMod q} (M T K D t : ℕ) (u k : ℤ)
    (tp : 0<t) (tT : t≤T) (Tq : T<q) (un : u≠0) (uk : u.natAbs≤K) (rel : (u:ZMod q)=t*z)
    (cap : ∀ x ∈ A, x≤M ∧ x<q) (cop : ∀ x ∈ A,x.Coprime q)
    (env : ∀ n,0<n → n≤(K*M+T)^2 → n.divisors.card≤D) :
    ((pairs A z).filter (fun p => defect t u p=(q:ℤ)*k)).card≤2*D := by
  classical
  let E := (pairs A z).filter (fun p => defect t u p=(q:ℤ)*k)
  let m := ((t:ℤ)^2+u*(q*k)).natAbs
  have factor (p : ℕ × ℕ) (hp : p∈E) : (leftFactor t u p.1).natAbs*(leftFactor t u p.2).natAbs=m := by
    rw [← Int.natAbs_mul,factor_identity,(mem_filter.mp hp).2]
  by_cases ne : E.Nonempty
  · obtain ⟨p,hp⟩ := ne
    have pos (p : ℕ × ℕ) (hp : p∈E) : 0<(leftFactor t u p.1).natAbs :=
      Int.natAbs_pos.mpr (factor_ne t tp (tT.trans_lt Tq) u rel p (mem_filter.mp hp).1 cop)
    have flip : p.swap∈pairs A z := by
      obtain ⟨ab,h⟩ := mem_filter.mp (mem_filter.mp hp).1
      obtain ⟨a,b⟩ := mem_product.mp ab
      exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,(add_comm _ _).trans h⟩
    have right := Int.natAbs_pos.mpr (factor_ne t tp (tT.trans_lt Tq) u rel p.swap flip cop)
    have mp : 0<m := (factor p hp) ▸ Nat.mul_pos (pos p hp) right
    have absbd (x : ℕ) (hx : x∈A) : (leftFactor t u x).natAbs≤K*M+T := calc
      _ ≤ (u*x).natAbs+(t:ℤ).natAbs := Int.natAbs_sub_le _ _
      _ ≤ _ := by rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]; exact Nat.add_le_add (Nat.mul_le_mul uk (cap _ hx).1) tT
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
    have mc : m≤(K*M+T)^2 := by rw [← factor p hp,sq]; exact Nat.mul_le_mul (absbd _ x) (absbd _ y)
    let sign (i : ℤ) : ℕ := if 0 ≤ i then 1 else 0
    have bound := card_le_card_of_injOn (s:=E) (t:=range 2 ×ˢ m.divisors)
      (fun p => (sign (leftFactor t u p.1),(leftFactor t u p.1).natAbs)) (by
        intro w hw; exact mem_product.mpr ⟨mem_range.mpr (by dsimp [sign]; split <;> decide),
          Nat.mem_divisors.mpr ⟨⟨_,(factor w hw).symm⟩,mp.ne'⟩⟩) (by
        intro w hw v hv eq
        have sg := congrArg Prod.fst eq
        have ab := congrArg Prod.snd eq
        change sign (leftFactor t u w.1)=sign (leftFactor t u v.1) at sg
        change (leftFactor t u w.1).natAbs=(leftFactor t u v.1).natAbs at ab
        have e : leftFactor t u w.1=leftFactor t u v.1 := by
          dsimp only [sign] at sg; split_ifs at sg <;> omega
        dsimp only [leftFactor] at e
        have same : (w.1:ℤ)=v.1 := mul_left_cancel₀ un (sub_left_inj.mp e)
        exact row_unique (fun n h => (cap n h).2) cop (mem_filter.mp hw).1 (mem_filter.mp hv).1 (by exact_mod_cast same))
    rw [card_product,card_range] at bound; exact bound.trans (Nat.mul_le_mul_left 2 (env m mp mc))
  · change E.card≤_; rw [not_nonempty_iff_eq_empty.mp ne]; simp


private lemma good_pairs {A : Finset ℕ} {z : ZMod q} (M T K D t : ℕ) (u : ℤ)
    (tp : 0<t) (tT : t≤T) (Tq : T<q) (un : u≠0) (uk : u.natAbs≤K) (rel : (u:ZMod q)=t*z)
    (cap : ∀ x ∈ A, x≤M ∧ x<q) (cop : ∀ x ∈ A,x.Coprime q)
    (env : ∀ n,0<n → n≤(K*M+T)^2 → n.divisors.card≤D) :
    (pairs A z).card ≤ (2*((K*M^2+2*T*M)/q)+1)*(2*D) := by
  classical
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  let H := (K*M^2+2*T*M)/q
  let I := Icc (-(H:ℤ)) (H:ℤ)
  let index (p : ℕ × ℕ) := defect t u p/q
  have exactK (p : ℕ × ℕ) (hp : p∈pairs A z) : defect t u p=(q:ℤ)*index p :=
    (Int.mul_ediv_cancel' (defect_dvd t u rel p hp cop)).symm
  have maps (p : ℕ × ℕ) (hp : p∈pairs A z) : index p∈I := by
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hp).1
    have bd : (defect t u p).natAbs ≤ K*M^2+2*T*M := calc
      _ ≤ (u*p.1*p.2).natAbs+((t:ℤ)*(p.1+p.2)).natAbs := Int.natAbs_sub_le _ _
      _ ≤ _ := by
        simp only [Int.natAbs_mul,Int.natAbs_natCast,← Nat.cast_add]
        have b := Nat.mul_le_mul (Nat.mul_le_mul uk (cap _ x).1) (cap _ y).1
        have c := Nat.mul_le_mul tT (Nat.add_le_add (cap _ x).1 (cap _ y).1)
        nlinarith only [b,c]
    rw [exactK p hp,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm] at bd
    have bd' : (index p).natAbs≤H := (Nat.le_div_iff_mul_le qp).mpr bd
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h := card_eq_sum_card_fiberwise (s:=pairs A z) (t:=I) (f:=index) maps
  rw [h]; refine (sum_le_sum (g:=fun _ => 2*D) (fun k (_ : k∈I) => ?_)).trans ?_
  · refine (card_le_card ?_).trans (fixed_defect M T K D t u k tp tT Tq un uk rel cap cop env)
    intro p hp; obtain ⟨hp,same⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,(exactK p hp).trans (congrArg _ same)⟩
  · simp only [sum_const,nsmul_eq_mul]
    have size : I.card=2*H+1 := by dsimp [I]; rw [Int.card_Icc]; omega
    rw [size]; exact le_rfl

-- When a small multiple of the reciprocal sum vanishes, count the ordinary
-- sums divisible by q/d across all such residues before taking the moment.
private lemma bad_pair_count (A : Finset ℕ) (M T : ℕ) (cap : ∀ n ∈ A, 0<n ∧ n≤M) :
    let E := (A ×ˢ A).filter (fun p => ∃ d ∈ q.divisors, d≤T ∧ q/d∣p.1+p.2)
    q*E.card≤q.divisors.card*(2*M^2*T) := by
  classical
  intro E
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  let row (d : ℕ) := (A ×ˢ A).filter (fun p => q/d∣p.1+p.2)
  let G := q.divisors.filter (fun d => d≤T)
  have cover : E⊆G.biUnion row := by
    intro p hp; obtain ⟨ab,d,hd,dt,dv⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,dt⟩,mem_filter.mpr ⟨ab,dv⟩⟩
  have one (d : ℕ) (hd : d∈G) : q*(row d).card≤2*M^2*T := by
    obtain ⟨dg,dt⟩ := mem_filter.mp hd
    let e := q/d
    have de : e*d=q := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors dg)
    have ep : 0<e := by apply Nat.pos_of_ne_zero; intro he; rw [he,zero_mul] at de; omega
    have bounds := card_le_card_of_injOn (s:=row d) (t:=Icc 1 M ×ˢ Icc 1 (2*M/e))
      (fun p => (p.1,(p.1+p.2)/e)) (by
        intro p hp; obtain ⟨ab,dv⟩ := mem_filter.mp hp
        obtain ⟨ax,ay⟩ := mem_product.mp ab
        obtain ⟨xp,xm⟩ := cap _ ax; obtain ⟨yp,ym⟩ := cap _ ay
        change e∣p.1+p.2 at dv
        have pos := Nat.le_of_dvd (by omega : 0<p.1+p.2) dv
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨xp,xm⟩,mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le ep).mpr (by simpa using pos),
          Nat.div_le_div_right (by omega)⟩⟩) (by
        intro p hp r hr eq
        have hx := congrArg Prod.fst eq; have hy := congrArg Prod.snd eq
        change p.1=r.1 at hx; change (p.1+p.2)/e=(r.1+r.2)/e at hy
        have eqs := congrArg (fun n => n*e) hy
        have dp : e∣p.1+p.2 := (mem_filter.mp hp).2
        have dr : e∣r.1+r.2 := (mem_filter.mp hr).2
        simp only [Nat.div_mul_cancel dp,Nat.div_mul_cancel dr] at eqs
        exact Prod.ext hx (by omega))
    simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at bounds
    calc
      _ ≤ q*(M*(2*M/e)) := Nat.mul_le_mul_left _ bounds
      _ = M*d*((2*M/e)*e) := by rw [← de]; ring
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul_left M dt) (Nat.div_mul_le_self (2*M) e)]
  have total := Nat.mul_le_mul_left q ((card_le_card cover).trans card_biUnion_le)
  rw [mul_sum] at total
  exact total.trans ((sum_le_sum one).trans (by simp only [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (card_filter_le _ _)))

/-- Additive energy of the reciprocal residues of a finite set. -/
@[expose] def inverseEnergy (q : ℕ) [NeZero q] (A : Finset ℕ) : ℕ :=
  ∑ z : ZMod q, ((A ×ˢ A).filter (fun p => (p.1:ZMod q)⁻¹+(p.2:ZMod q)⁻¹=z)).card^2

/-- Reciprocal energy with a common divisor bound for the nonzero factors. -/
theorem reciprocal_energy_bound (A : Finset ℕ) (M T K D : ℕ) (kp : 0<K) (Tq : T<q)
    (room : q≤T*K) (cap : ∀ x ∈ A,0<x ∧ x≤M ∧ x<q) (cop : ∀ x ∈ A,x.Coprime q)
    (env : ∀ n,0<n → n≤(K*M+T)^2 → n.divisors.card≤D) :
    q*inverseEnergy q A ≤ M*(q.divisors.card*(2*M^2*T))+
      q*(M^2*((2*((K*M^2+2*T*M)/q)+1)*(2*D))) := by
  classical
  let bad (z : ZMod q) := ∃ t : ℕ,0<t ∧ t≤T ∧ (t:ZMod q)*z=0
  let E := (A ×ˢ A).filter (fun p => ∃ d ∈ q.divisors, d≤T ∧ q/d∣p.1+p.2)
  let bound := (2*((K*M^2+2*T*M)/q)+1)*(2*D)
  have cardA : A.card≤M := by
    have sub : A⊆Icc 1 M := fun x hx => mem_Icc.mpr ⟨(cap _ hx).1,(cap _ hx).2.1⟩
    simpa using card_le_card sub
  have memE (z : ZMod q) (hz : bad z) (p : ℕ × ℕ) (hp : p∈pairs A z) : p∈E := by
    obtain ⟨t,tp,tT,zero⟩ := hz
    have cancel : ((t*(p.1+p.2):ℕ):ZMod q)=0 := by
      push_cast; rw [← pair_line p hp cop,← mul_assoc,zero,zero_mul]
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp cancel
    obtain ⟨d,e,dt,es,de⟩ := exists_dvd_and_dvd_of_dvd_mul dv
    have dp := Nat.pos_of_dvd_of_pos dt tp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,d,Nat.mem_divisors.mpr ⟨⟨e,de⟩,NeZero.ne q⟩,
      (Nat.le_of_dvd tp dt).trans tT,by rwa [de,Nat.mul_div_cancel_left _ dp]⟩
  have small (z : ZMod q) (hz : ¬bad z) : (pairs A z).card≤bound := by
    obtain ⟨t,tp,tT,u,uk,rel⟩ := short_multiplier z T K kp room
    have un : u≠0 := by rintro rfl; exact hz ⟨t,tp,tT,by simpa using rel.symm⟩
    exact good_pairs M T K D t u tp tT Tq un uk rel (fun x hx => (cap x hx).2) cop env
  let all := (univ : Finset (ZMod q))
  have sumNat (G : Finset (ZMod q)) : ∑ z ∈ G,(pairs A z).card=((A ×ˢ A).filter (fun p => isum q p∈G)).card :=
    sum_card_fiberwise_eq_card_filter _ _ _
  have bad_total : ∑ z ∈ all.filter bad,(pairs A z).card≤E.card := by
    rw [sumNat]; apply card_le_card; intro p hp; obtain ⟨ab,hz⟩ := mem_filter.mp hp
    exact memE (isum q p) (mem_filter.mp hz).2 p (mem_filter.mpr ⟨ab,rfl⟩)
  have good_total : ∑ z ∈ all.filter (fun z => ¬bad z),(pairs A z).card≤M^2 := by
    rw [sumNat]; refine (card_filter_le _ _).trans ?_; rw [card_product,sq]; exact Nat.mul_le_mul cardA cardA
  have lo := sum_le_sum (s:=all.filter bad) (fun z _ => Nat.mul_le_mul_left (pairs A z).card ((pair_cap z
    (fun x hx => (cap x hx).2.2) cop).trans cardA))
  have hi := sum_le_sum (s:=all.filter (fun z => ¬bad z)) (fun z hz => Nat.mul_le_mul_left (pairs A z).card
    (small z (mem_filter.mp hz).2))
  simp only [← sq,← sum_mul] at lo hi
  have mass := bad_pair_count (q:=q) A M T (fun x hx => ⟨(cap x hx).1,(cap x hx).2.1⟩)
  change q*E.card≤_ at mass
  change q*(∑ z ∈ all, (pairs A z).card^2)≤_
  rw [← all.sum_filter_add_sum_filter_not bad,mul_add]
  exact Nat.add_le_add (calc
    _ ≤ q*(E.card*M) := Nat.mul_le_mul_left _ (lo.trans (Nat.mul_le_mul_right M bad_total))
    _ = M*(q*E.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ mass) (Nat.mul_le_mul_left _ (hi.trans (Nat.mul_le_mul_right _ good_total)))

#print axioms reciprocal_energy_bound

private noncomputable def inverseRow (A : Finset ℕ) (α : ℕ → ℂ) (j : ZMod q) :=
  ∑ x ∈ A, α x * ZMod.stdAddChar (invres q x*j)

private lemma inverse_moment (A : Finset ℕ) (α : ℕ → ℂ) (wa : ∀ x ∈ A, ‖α x‖≤1) :
    ∑ j : ZMod q, ‖inverseRow A α j‖^4 ≤ (q:ℝ)*inverseEnergy q A := by
  classical
  let b (z : ZMod q) := ∑ p ∈ pairs A z, α p.1*α p.2
  have conv (j : ZMod q) : inverseRow A α j ^ 2=∑ z : ZMod q,b z*ZMod.stdAddChar (z*j) := by
    let f (p : ℕ × ℕ) := (α p.1*α p.2)*ZMod.stdAddChar (isum q p*j)
    calc
      _ = ∑ p ∈ A ×ˢ A,f p := by
        rw [sum_product]; dsimp only [inverseRow,f,isum]; rw [sq,sum_mul]
        apply sum_congr rfl; intro x _; rw [mul_sum]
        apply sum_congr rfl; intro y _; rw [add_mul,map_add_eq_mul]; ring
      _ = ∑ z : ZMod q,∑ p ∈ pairs A z,f p := (sum_fiberwise _ _ _).symm
      _ = _ := by
        apply sum_congr rfl; intro z _; dsimp only [b]; rw [sum_mul]
        apply sum_congr rfl; intro p hp; dsimp only [f]; rw [(mem_filter.mp hp).2]
  have amp (z : ZMod q) : ‖b z‖≤((pairs A z).card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ pairs A z,(1:ℝ) := by
        apply sum_le_sum; intro p hp
        obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
        rw [norm_mul]; simpa using mul_le_mul (wa _ hx) (wa _ hy) (norm_nonneg _) zero_le_one
      _ = _ := by simp
  calc
    _ = ∑ j : ZMod q, ‖∑ z : ZMod q, b z*ZMod.stdAddChar (z*j)‖^2 := by
      apply sum_congr rfl; intro j _; rw [← conv,norm_pow]; ring
    _ = _ := residue_parseval b
    _ ≤ (q:ℝ)*∑ z : ZMod q,((pairs A z).card:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (amp z) 2) (Nat.cast_nonneg _)
    _ = _ := by unfold inverseEnergy; push_cast; rfl

/-- Bilinear additive-character sum over products of reciprocal residues. -/
@[expose] noncomputable def reciprocalBox (a : ZMod q) (A B : Finset ℕ) (α β : ℕ → ℂ) : ℂ :=
  ∑ y ∈ B, β y * ∑ x ∈ A, α x * ZMod.stdAddChar ((x:ZMod q)⁻¹*(a*(y:ZMod q)⁻¹))

/-- A fourth moment on the short side bounds the bilinear sum. -/
theorem reciprocal_box_fourth (a : ZMod q) (ua : IsUnit a) (A B : Finset ℕ) (α β : ℕ → ℂ)
    (wa : ∀ x ∈ A, ‖α x‖≤1) (wb : ∀ y ∈ B, ‖β y‖≤1)
    (cap : ∀ y ∈ B, y<q) (cop : ∀ y ∈ B,y.Coprime q) :
    ‖reciprocalBox a A B α β‖^4 ≤ (B.card:ℝ)^3*q*inverseEnergy q A := by
  classical
  let j (y : ℕ) := a*invres q y
  let g (v : ZMod q) := ‖inverseRow A α v‖
  have tri : ‖reciprocalBox a A B α β‖≤∑ y ∈ B,g (j y) := by
    refine (norm_sum_le _ _).trans (sum_le_sum ?_); intro y hy
    change ‖β y*inverseRow A α (j y)‖≤_
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (wb y hy)
  have inj : Set.InjOn j B := by
    intro x hx y hy eq
    have r := ua.mul_right_inj.mp eq
    have e := inv_eq x (cop _ hx); rw [r] at e
    have h : (x:ZMod q)=y := by linear_combination (y:ZMod q)*e-(x:ZMod q)*inv_eq y (cop _ hy)
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (cap _ hx) (cap _ hy)
  have sum4 : ∑ y ∈ B,g (j y)^4 ≤ (q:ℝ)*inverseEnergy q A := calc
    _ = ∑ v ∈ B.image j,g v^4 := (sum_image inj).symm
    _ ≤ ∑ v : ZMod q,g v^4 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := inverse_moment A α wa
  have cs := sq_sum_le_card_mul_sum_sq (s:=B) (f:=fun y => g (j y))
  have cs2 := sq_sum_le_card_mul_sum_sq (s:=B) (f:=fun y => g (j y)^2)
  simp only [← pow_mul] at cs2
  have step := (pow_le_pow_left₀ (sq_nonneg _) cs 2).trans_eq (mul_pow _ _ 2)
  have both := step.trans (mul_le_mul_of_nonneg_left cs2 (sq_nonneg _))
  calc
    _ ≤ (∑ y ∈ B,g (j y))^4 := pow_le_pow_left₀ (norm_nonneg _) tri 4
    _ = ((∑ y ∈ B,g (j y))^2)^2 := by ring
    _ ≤ _ := both
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left sum4 (pow_nonneg (Nat.cast_nonneg (α:=ℝ) B.card) 3)
      convert h using 1 <;> ring

#print axioms reciprocal_box_fourth

/-- Exponents of the shorter side, product and resulting box estimate.
The last inequality accounts for the single divisor loss in the fourth moment. -/
structure InverseScale where
  m : ℕ
  u : ℕ
  e : ℕ
  short : m ≤ 120
  height : u ≤ 1026
  factors : u + 1 < 920 + m
  fourth : 1001 + 3*u ≤ m + 4*e

@[expose] def criticalScale : InverseScale := ⟨99,1001,977,by decide,by decide,by decide,by decide⟩
@[expose] def longScale : InverseScale := ⟨120,1026,990,by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 12000 in
/-- A power saving for rectangular Type II sums, uniform in the individual modulus
and in the two bounded coefficient sequences. -/
theorem scaled_reciprocal_box (P : InverseScale) :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (q M V : ℕ) [NeZero q], 2≤X →
    X^920≤q → (q:ℝ)≤X^1000 → X^P.m≤M → M≤V → (M:ℝ)*V≤4*X^P.u →
    ∀ (a : ZMod q), IsUnit a → ∀ (A B : Finset ℕ) (α β : ℕ → ℂ),
    (∀ x ∈ A, 0<x ∧ x≤M ∧ x<q ∧ x.Coprime q ∧ ‖α x‖≤1) →
    (∀ y ∈ B, 0<y ∧ y≤V ∧ y<q ∧ y.Coprime q ∧ ‖β y‖≤1) →
    ‖reciprocalBox a A B α β‖ ≤ C*X^P.e := by
  obtain ⟨c,divisors⟩ := divisor_power_envelope 5000
  let L : ℝ := (c:ℝ)+1
  have l1 : 1≤L := by dsimp [L]; linarith [Nat.cast_nonneg (α:=ℝ) c]
  have lp : 0<L := by linarith
  refine ⟨4000*L,by positivity,?_⟩
  intro X q M V inst x2 qlo qhi mlo mv prod a ua A B α β ha hb
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have step (i j : ℕ) (h : i≤j) := pow_le_pow_right₀ x1 h
  have qp : 0<(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have mp : 0≤(M:ℝ) := Nat.cast_nonneg _
  have vp : 0≤(V:ℝ) := Nat.cast_nonneg _
  have mh : (M:ℝ)≤2*X^513 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    calc
      _ ≤ (M:ℝ)*V := by rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast mv) mp
      _ ≤ _ := prod
      _ ≤ 4*X^1026 := mul_le_mul_of_nonneg_left (step P.u 1026 P.height) (by norm_num)
      _ = _ := by ring
  let T := ⌈X^700⌉₊
  let K := q/T+1
  have tt : X^700≤(T:ℝ) := Nat.le_ceil _
  have th : (T:ℝ)≤2*X^700 := by
    have h := Nat.ceil_lt_add_one (show 0≤X^700 by positivity)
    linarith [one_le_pow₀ x1 (n:=700)]
  have tp : 0<T := by exact_mod_cast (lt_of_lt_of_le (pow_pos xp _) tt)
  have tq : T<q := by
    have h := mul_le_mul_of_nonneg_right x2 (pow_nonneg xp.le 700)
    have strict := pow_lt_pow_right₀ (by linarith : 1<X) (show 701<920 by decide)
    have iden : X*X^700=X^701 := by ring
    exact_mod_cast (th.trans_lt (((h.trans_eq iden).trans_lt strict).trans_le qlo))
  have kh : (K:ℝ)≤2*X^300 := by
    have h : (q/T:ℕ) * (T:ℝ) ≤ (q:ℝ) := by exact_mod_cast Nat.div_mul_le_self q T
    have h' : ((q/T:ℕ):ℝ)≤X^300 := by
      apply le_of_mul_le_mul_right _ (show 0<X^700 from pow_pos xp _)
      calc
        _ ≤ ((q/T:ℕ):ℝ)*T := mul_le_mul_of_nonneg_left tt (Nat.cast_nonneg _)
        _ ≤ _ := h.trans qhi
        _ = _ := by ring
    dsimp only [K]; push_cast; linarith [one_le_pow₀ x1 (n:=300)]
  have room : q≤T*K := by
    dsimp only [K]; have h := Nat.mod_add_div q T; have r := Nat.mod_lt q tp
    rw [Nat.mul_add,Nat.mul_one]; omega
  have div (n : ℕ) (hn : 0<n) (bd : (n:ℝ)≤X^5000) : (n.divisors.card:ℝ)≤L*X := by
    apply le_of_pow_le_pow_left₀ (n:=5000) (by decide) (by positivity)
    rw [mul_pow]
    have raw : (n.divisors.card:ℝ)^5000≤(c:ℝ)*n := by exact_mod_cast divisors n hn
    have cl : (c:ℝ)≤L^5000 := (show (c:ℝ)≤L by dsimp [L]; linarith).trans (le_self_pow₀ l1 (by decide))
    exact raw.trans (mul_le_mul cl bd (Nat.cast_nonneg _) (by positivity))
  have km : (K:ℝ)*M≤4*X^813 := (mul_le_mul kh mh mp (by positivity)).trans_eq (by ring)
  have envcap : ((K:ℝ)*M+T)^2≤X^5000 := by
    have s := step 700 813 (by decide)
    have six : (K:ℝ)*M+T≤6*X^813 := by linarith
    have sixX : (6:ℝ)≤X^3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) x2 3
      norm_num at h; linarith
    have bd : (K:ℝ)*M+T≤X^816 := six.trans ((mul_le_mul_of_nonneg_right sixX (pow_nonneg xp.le 813)).trans_eq (by ring))
    exact (pow_le_pow_left₀ (by positivity) bd 2).trans ((show (X^816)^2=X^1632 by ring).le.trans (step 1632 5000 (by decide)))
  let D := ⌊L*X⌋₊
  have dh : (D:ℝ)≤L*X := Nat.floor_le (by positivity)
  have tauq := div q (Nat.pos_of_ne_zero (NeZero.ne q)) (qhi.trans (step 1000 5000 (by decide)))
  have energy := reciprocal_energy_bound (q:=q) A M T K D (Nat.zero_lt_succ _) tq room
    (fun x h => ⟨(ha x h).1,(ha x h).2.1,(ha x h).2.2.1⟩) (fun x h => (ha x h).2.2.2.1)
    (fun n hn h => Nat.le_floor ((div n hn) ((show (n:ℝ)≤((K:ℝ)*M+T)^2 by exact_mod_cast h).trans envcap)))
  let H := (K*M^2+2*T*M)/q
  have hq : (q:ℝ)*H≤(K:ℝ)*M^2+2*T*M := by
    exact_mod_cast (Nat.mul_comm q H ▸ Nat.div_mul_le_self (K*M^2+2*T*M) q)
  have castEn : (q:ℝ)*inverseEnergy q A ≤ M*((q.divisors.card:ℝ)*(2*M^2*T))+
      q*(M^2*((2*(H:ℝ)+1)*(2*D))) := by exact_mod_cast energy
  let d := 1000-P.m
  have eq : P.m+d=1000 := by dsimp [d]; have := P.short; omega
  have big : 813≤d := by dsimp [d]; have := P.short; omega
  have qM : (q:ℝ)≤M*X^d := qhi.trans ((show X^1000=X^P.m*X^d by rw [←pow_add,eq]).le.trans
    (mul_le_mul_of_nonneg_right mlo (pow_nonneg xp.le d)))
  have b1 : (T:ℝ)≤2*X^d := th.trans (mul_le_mul_of_nonneg_left (step 700 d (by omega)) (by norm_num))
  have b2 : (K:ℝ)*M≤4*X^d := km.trans (mul_le_mul_of_nonneg_left (step 813 d big) (by norm_num))
  have modes : (q:ℝ)*(2*H+1)≤17*M*X^d := by
    have k := mul_le_mul_of_nonneg_right b2 mp
    have t := mul_le_mul_of_nonneg_right b1 mp
    nlinarith only [hq,qM,k,t]
  have eb : (q:ℝ)*inverseEnergy q A ≤ 38*L*M^3*X^(d+1) := by
    have b := mul_le_mul tauq b1 (Nat.cast_nonneg (α:=ℝ) T) (by positivity)
    have modeBound := mul_le_mul modes dh (Nat.cast_nonneg (α:=ℝ) D) (by positivity)
    have l := mul_le_mul_of_nonneg_left b (by positivity : 0≤2*(M:ℝ)^3)
    have r := mul_le_mul_of_nonneg_left modeBound (by positivity : 0≤2*(M:ℝ)^2)
    calc
      _ ≤ _ := castEn
      _ ≤ 2*(M:ℝ)^3*((L*X)*(2*X^d))+2*M^2*((17*M*X^d)*(L*X)) := by linarith only [l,r]
      _ = _ := by ring
  have cardB : B.card≤V := by
    have sub : B⊆Icc 1 V := fun y hy => mem_Icc.mpr ⟨(hb y hy).1,(hb y hy).2.1⟩
    simpa using card_le_card sub
  have raw := reciprocal_box_fourth a ua A B α β (fun x h => (ha x h).2.2.2.2)
    (fun y h => (hb y h).2.2.2.2) (fun y h => (hb y h).2.2.1) (fun y h => (hb y h).2.2.2.1)
  have bd := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (B.card:ℝ)≤V by exact_mod_cast cardB) 3)
    eb (by positivity) (by positivity)
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  calc
    _ ≤ _ := raw
    _ = (B.card:ℝ)^3*((q:ℝ)*inverseEnergy q A) := by ring
    _ ≤ _ := bd
    _ = (38*L*X^(d+1))*((M:ℝ)*V)^3 := by ring
    _ ≤ (38*L*X^(d+1))*(4*X^P.u)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) prod 3) (by positivity)
    _ = (2432*L)*X^(d+1+3*P.u) := by ring
    _ ≤ (4000*L)^4 * X^(4*P.e) := by
      apply mul_le_mul _ (step (d+1+3*P.u) (4*P.e) (by have := P.fourth; omega)) (by positivity) (by positivity)
      exact (show 2432*L≤4000*L by linarith).trans (le_self_pow₀ (by linarith) (by decide))
    _ = _ := by ring

#print axioms scaled_reciprocal_box

theorem critical_reciprocal_box :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (q M V : ℕ) [NeZero q], 2≤X →
    X^920≤q → (q:ℝ)≤X^1000 → X^99≤M → M≤V → (M:ℝ)*V≤4*X^1001 →
    ∀ (a : ZMod q), IsUnit a → ∀ (A B : Finset ℕ) (α β : ℕ → ℂ),
    (∀ x ∈ A, 0<x ∧ x≤M ∧ x<q ∧ x.Coprime q ∧ ‖α x‖≤1) →
    (∀ y ∈ B, 0<y ∧ y≤V ∧ y<q ∧ y.Coprime q ∧ ‖β y‖≤1) →
    ‖reciprocalBox a A B α β‖ ≤ C*X^977 :=
  scaled_reciprocal_box criticalScale

#print axioms critical_reciprocal_box

/-- A separate half-open interval in the first variable for each second variable. -/
@[expose] noncomputable def clippedReciprocalBox (a : ZMod q) (A B : Finset ℕ)
    (α β : ℕ → ℂ) (lo hi : ℕ → ℕ) : ℂ :=
  ∑ y ∈ B, β y * ∑ x ∈ A, if lo y≤x ∧ x<hi y then
    α x*ZMod.stdAddChar ((x:ZMod q)⁻¹*(a*(y:ZMod q)⁻¹)) else 0

/-- The rectangular power saving persists with independently clipped rows. -/
theorem scaled_clipped_reciprocal_box (P : InverseScale) :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (q M V : ℕ) [NeZero q], 2≤X →
    X^920≤q → (q:ℝ)≤X^1000 → X^P.m≤M → M≤V → (M:ℝ)*V≤4*X^P.u →
    ∀ (a : ZMod q), IsUnit a → ∀ (A B : Finset ℕ) (α β : ℕ → ℂ) (lo hi : ℕ → ℕ),
    (∀ x ∈ A, 0<x ∧ x≤M ∧ x<q ∧ x.Coprime q ∧ ‖α x‖≤1) →
    (∀ y ∈ B, 0<y ∧ y≤V ∧ y<q ∧ y.Coprime q ∧ ‖β y‖≤1) →
    (∀ y ∈ B, lo y≤hi y ∧ hi y≤q) →
    ‖clippedReciprocalBox a A B α β lo hi‖ ≤ C*(3+Real.log q)*X^P.e := by
  obtain ⟨C,cp,box⟩ := scaled_reciprocal_box P
  refine ⟨2*C,by positivity,?_⟩
  intro X q M V inst x2 qlo qhi mlo mv prod a ua A B α β lo hi ha hb ends
  classical
  obtain ⟨w,c,wp,total,amp,inv⟩ := residue_prefix_modes (q:=q)
  let v (h : ZMod q) : ℂ := (2*w h:ℝ)
  let d (y : ℕ) (h : ZMod q) := c (hi y) h-c (lo y) h
  let f (h : ZMod q) (x : ℕ) := α x*ZMod.stdAddChar (-(x:ZMod q)*h)
  let g (h : ZMod q) (y : ℕ) := β y * d y h/v h
  let phase (x y : ℕ) := ZMod.stdAddChar ((x:ZMod q)⁻¹*(a*(y:ZMod q)⁻¹))
  have vp (h : ZMod q) : 0<2*w h := by linarith [wp h]
  have vn (h : ZMod q) : v h≠0 := by dsimp [v]; exact_mod_cast (vp h).ne'
  have nv (h : ZMod q) : ‖v h‖=2*w h := by simp [v,abs_of_pos (wp h)]
  have row (y : ℕ) (hy : y∈B) (x : ℕ) (hx : x∈A) :
      ∑ h : ZMod q,d y h*ZMod.stdAddChar (-(x:ZMod q)*h) =
        if lo y≤x ∧ x<hi y then (q:ℂ) else 0 := by
    obtain ⟨ordered,upper⟩ := ends y hy
    simp only [d,sub_mul,sum_sub_distrib,inv _ upper,inv _ (ordered.trans upper),
      ZMod.val_natCast_of_lt (ha x hx).2.2.1]
    split_ifs <;> first | omega | ring
  have identity : (q:ℂ)*clippedReciprocalBox a A B α β lo hi =
      ∑ h : ZMod q, v h*reciprocalBox a A B (f h) (g h) := by
    unfold clippedReciprocalBox reciprocalBox
    simp only [mul_sum]; conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro y hy
    rw [sum_comm]; apply sum_congr rfl; intro x hx
    change _ = ∑ h : ZMod q,v h*(g h y*(f h x*phase x y))
    have term (h : ZMod q) : v h*(g h y*(f h x*phase x y)) =
        (β y*(α x*phase x y))*(d y h*ZMod.stdAddChar (-(x:ZMod q)*h)) := by
      dsimp only [f,g]; field_simp [vn]
    simp_rw [term]; rw [← mul_sum,row y hy x hx]
    split_ifs <;> dsimp only [phase] <;> ring
  have qp : 0<(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have xp : 0<X := by linarith
  have ys (h : ZMod q) (y : ℕ) (hy : y∈B) : ‖g h y‖≤1 := by
    have el := ends y hy
    have dc := (norm_sub_le (c (hi y) h) (c (lo y) h)).trans
      (add_le_add (amp _ el.2 h) (amp _ (el.1.trans el.2) h))
    dsimp only [g]; rw [norm_div,norm_mul,nv,div_le_one (vp h)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb y hy).2.2.2.2).trans (by dsimp only [d]; linarith only [dc])
  have uniform (h : ZMod q) : ‖reciprocalBox a A B (f h) (g h)‖≤C*X^P.e := by
    apply box X q M V x2 qlo qhi mlo mv prod a ua A B
    · intro x hx; obtain ⟨p,m,b,cop,weight⟩ := ha x hx
      refine ⟨p,m,b,cop,?_⟩; dsimp only [f]; rw [norm_mul,show ‖ZMod.stdAddChar (-(x:ZMod q)*h)‖=1 from Circle.norm_coe _,mul_one]; exact weight
    · intro y hy; obtain ⟨p,m,b,cop,_⟩ := hb y hy
      exact ⟨p,m,b,cop,ys h y hy⟩
  apply le_of_mul_le_mul_left (a:=(q:ℝ)) _ qp
  calc
    _ = ‖(q:ℂ)*clippedReciprocalBox a A B α β lo hi‖ := by rw [norm_mul,Complex.norm_natCast]
    _ ≤ ∑ h : ZMod q, ‖v h*reciprocalBox a A B (f h) (g h)‖ := by rw [identity]; apply norm_sum_le
    _ ≤ ∑ h : ZMod q, w h*(2*(C*X^P.e)) := by
      apply sum_le_sum; intro h _; rw [norm_mul,nv]
      exact (mul_le_mul_of_nonneg_left (uniform h) (vp h).le).trans_eq (by ring)
    _ ≤ ((q:ℝ)*(3+Real.log q))*(2*(C*X^P.e)) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right total (by positivity)
    _ = _ := by ring

#print axioms scaled_clipped_reciprocal_box

theorem critical_clipped_reciprocal_box :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (q M V : ℕ) [NeZero q], 2≤X →
    X^920≤q → (q:ℝ)≤X^1000 → X^99≤M → M≤V → (M:ℝ)*V≤4*X^1001 →
    ∀ (a : ZMod q), IsUnit a → ∀ (A B : Finset ℕ) (α β : ℕ → ℂ) (lo hi : ℕ → ℕ),
    (∀ x ∈ A, 0<x ∧ x≤M ∧ x<q ∧ x.Coprime q ∧ ‖α x‖≤1) →
    (∀ y ∈ B, 0<y ∧ y≤V ∧ y<q ∧ y.Coprime q ∧ ‖β y‖≤1) →
    (∀ y ∈ B, lo y≤hi y ∧ hi y≤q) →
    ‖clippedReciprocalBox a A B α β lo hi‖ ≤ C*(3+Real.log q)*X^977 :=
  scaled_clipped_reciprocal_box criticalScale

#print axioms critical_clipped_reciprocal_box
end HypothesisS
