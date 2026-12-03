module
public import SparseCofactorPairs

/-! Mean square in additive twists of the prime mark, with the energy norm
taken separately at each twist and each critical height. -/
public section
open Finset MeasureTheory Filter
open scoped Classical ComplexConjugate
namespace HypothesisS

/-- Two records in the same unit class with the same dilated prime residue
have the same cofactor, even when the dilation is not a unit modulo N. -/
theorem dilated_mark_cofactor_unique {N : ℕ} [NeZero N] (W D : ℝ) (z : ZMod N)
    (x y : ℕ × ℕ) (b : ℕ) :
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    2≤X → 0<W → W≤X^2001 → 0≤D → IsUnit z → 0<b → (b:ℝ)≤X →
    x∈markedTailPairs Q Z D W z → y∈markedTailPairs Q Z D W z →
    (b:ZMod N)*(x.1:ZMod N)=b*y.1 → x.2=y.2 := by
  intro X Q Z x2 wp wh dp unit bp bx hx hy eq
  have xp : 0<X := by linarith
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg N)]; norm_num
  have props (v) (hv : v∈markedTailPairs Q Z D W z) :
      b*v.2<N ∧ (v.1:ZMod N)*v.2=z := by
    obtain ⟨qp,_,_,_,row,cap⟩ := marked_pair_properties dp (critical_tail_cutoff x2 wp wh) v hv
    have pcap : (v.1:ℝ)*v.2≤2*W := (by exact_mod_cast cap : (v.1:ℝ)*v.2≤⌊2*W⌋₊).trans (Nat.floor_le (by positivity))
    have small := even_tail_cofactor_bound W v.1 v.2 wh qp pcap
    have bound : (b:ℝ)*v.2<(N:ℝ) := calc
      _ ≤ X*v.2 := mul_le_mul_of_nonneg_right bx (Nat.cast_nonneg _)
      _ < X*X^999 := mul_lt_mul_of_pos_left small xp
      _ = _ := by rw [←scale]; ring
    exact ⟨by exact_mod_cast bound,by simpa only [Nat.cast_mul] using row⟩
  obtain ⟨sx,rx⟩ := props x hx
  obtain ⟨sy,ry⟩ := props y hy
  have same : ((b*x.2:ℕ):ZMod N)=((b*y.2:ℕ):ZMod N) := by
    apply unit.mul_left_inj.mp
    push_cast
    calc
      _ = ((b:ZMod N)*y.1)*(x.2*y.2) := by rw [←ry]; ring
      _ = ((b:ZMod N)*(x.1:ZMod N))*(x.2*y.2) := by rw [eq]
      _ = _ := by rw [←rx]; ring
  apply Nat.eq_of_mul_eq_mul_left bp
  simpa only [ZMod.val_natCast_of_lt sx,ZMod.val_natCast_of_lt sy] using congrArg ZMod.val same

#print axioms dilated_mark_cofactor_unique

private lemma packet_step_bound (x y : ℝ) : ‖packetStep x y‖≤2 := by
  let t := max 1 (min x 2)
  have lo : 1≤t := le_max_left ..
  have hi : t≤2 := max_le (by norm_num) (min_le_right ..)
  have a : ‖(if 1<y ∧ y≤t then 1 else 0 : ℂ)‖≤1 := by split_ifs <;> simp
  have b : ‖(if 1<y ∧ y≤2 then ((t-1:ℝ):ℂ) else 0)‖≤1 := by
    split_ifs
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]; linarith
    · simp
  exact (norm_sub_le ..).trans ((add_le_add a b).trans_eq (by norm_num))

private lemma profile_twist_energy {N : ℕ} [NeZero N] {ι : Type*} (S : Finset ι)
    (x : ι → ℝ) (w : ι → ℂ) (f : ι → ZMod N) {M U : ℝ}
    (cap : ∀ z, (∑ i∈S.filter (fun i => f i=z), ‖w i‖)≤M)
    (total : (∑ i∈S,‖w i‖)≤U) :
    let P (l : ZMod N) := packetProfile S x (fun i => w i*ZMod.stdAddChar (f i*l))
    (∑ l : ZMod N,∫ y,‖P l y‖^2)≤4*N*M*U := by
  intro P
  have pos (z) : 0≤∑ i∈S.filter (fun i => f i=z),‖w i‖ := by positivity
  have mp := (pos 0).trans (cap 0)
  have up : 0≤U := (by positivity : 0≤∑ i∈S,‖w i‖).trans total
  have estimate (y : ℝ) : (∑ l : ZMod N,‖P l y‖^2)≤4*N*M*U := by
    let A z := ∑ i∈S.filter (fun i => f i=z), w i*packetStep (x i) y
    let V z := ∑ i∈S.filter (fun i => f i=z), ‖w i‖
    have av (z) : ‖A z‖≤2*V z := by
      calc
        _ ≤ ∑ i∈S.filter (fun i => f i=z), ‖w i*packetStep (x i) y‖ := norm_sum_le ..
        _ ≤ ∑ i∈S.filter (fun i => f i=z), ‖w i‖*2 := sum_le_sum (fun i _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (packet_step_bound ..) (norm_nonneg _))
        _ = _ := by rw [←sum_mul,mul_comm]
    have eq (l) : P l y=∑ z : ZMod N,A z*ZMod.stdAddChar (z*l) := by
      dsimp only [A,P,packetProfile]; simp_rw [sum_mul]
      rw [←sum_fiberwise_of_maps_to (s:=S) (t:=(univ : Finset (ZMod N))) (g:=f) (fun _ _ => mem_univ _) (fun i => w i*ZMod.stdAddChar (f i*l)*packetStep (x i) y)]
      apply sum_congr rfl; intro z _; apply sum_congr rfl; intro i hi
      rw [(mem_filter.mp hi).2]; ring
    simp_rw [eq]; rw [residue_parseval]
    calc
      _ ≤ (N:ℝ)*∑ z : ZMod N,(2*M)*(2*V z) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); apply sum_le_sum; intro z _
        rw [sq]; exact mul_le_mul ((av z).trans (mul_le_mul_of_nonneg_left (cap z) (by norm_num))) (av z) (norm_nonneg _) (by positivity)
      _ = 4*N*M*(∑ z : ZMod N,V z) := by simp_rw [←mul_sum]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [V]; rwa [sum_fiberwise]
  have integr (l) : Integrable (fun y => ‖P l y‖^2) := (profile_lp S x _ 2).integrable_norm_pow (p:=2) (by decide)
  let F y := ∑ l : ZMod N,‖P l y‖^2
  have fint : Integrable F := integrable_finsetSum _ (fun l _ => integr l)
  rw [←integral_finsetSum _ (fun l _ => integr l)]
  change (∫ y,F y)≤_
  have support : (Set.Ioc (1:ℝ) 2).indicator F=F := by
    funext y; by_cases hy : y∈Set.Ioc (1:ℝ) 2
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy]; dsimp only [F,P]; simp [profile_out _ _ _ y hy]
  rw [←support,integral_indicator measurableSet_Ioc]
  calc
    _ ≤ ∫ _y in Set.Ioc (1:ℝ) 2,(4*N*M*U:ℝ) := by
      apply setIntegral_mono_on fint.integrableOn (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc
      intro y _; exact estimate y
    _ = _ := by rw [setIntegral_const,Real.volume_real_Ioc_of_le (by norm_num : (1:ℝ)≤2),smul_eq_mul]; ring

private lemma single_class_mass :
    ∃ K : ℝ, 0<K ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    2≤X → X^1999≤W → W≤X^2001 → 1≤D → ∀ z : ZMod N, IsUnit z →
    let S := markedTailPairs Q Z D W z
    let w := markedPairWeight D W (fun _ => 1)
    (∑ x∈S,‖w x‖)≤K*r^2*W/N ∧ ∀ t, (∑ x∈S.filter (fun x => x.2=t),‖w x‖)≤K*r^2*W/(N*D) := by
  obtain ⟨K,kp,est⟩ := bounded_cofactor_mass
  refine ⟨K,kp,?_⟩
  intro N inst D W X r Q Z x2 wl wh d1 z unit S w
  let B := ⌊2*W⌋₊
  let V t := ∑ x∈S.filter (fun x => x.2=t), ‖w x‖
  have xp : 0<X := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have wp := (pow_pos xp _).trans_le wl
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have bound := est N D W x2 wl wh d1 {0} (fun _ => (r:ℂ)) (fun _ => z) (fun _ => z)
    (by change (∑ _n∈({0}:Finset ℕ),‖(r:ℂ)‖)≤r; rw [sum_singleton,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]) (fun _ _ => ⟨unit,unit⟩) (fun _ => (1:ℂ)) (by intro _ _; norm_num)
  let A := cofactorRecordMass Q Z D W {0} (fun _ => (r:ℂ)) (fun _ => z) (fun _ => z) (fun _ => 1)
  have eq (t) : A t=r*(V t+V t) := by simp [A,V,S,w,cofactorRecordMass,rp.le]
  have all : (∑ t∈Icc 1 B,V t)=∑ x∈S,‖w x‖ := by
    apply sum_fiberwise_of_maps_to
    intro x hx
    obtain ⟨_,p,tp,_,_,cap⟩ := marked_pair_properties (by linarith : 0≤D) (critical_tail_cutoff x2 wp wh) x hx
    exact mem_Icc.mpr ⟨tp,(Nat.le_mul_of_pos_left _ p.pos).trans cap⟩
  obtain ⟨mass,one⟩ := bound
  change (∑ t∈Icc 1 B,A t)≤K*r^3*W/N at mass
  simp_rw [eq] at mass
  rw [←mul_sum,sum_add_distrib,all] at mass
  constructor
  · apply (mul_le_mul_iff_right₀ rp).mp
    calc
      _ ≤ r*((∑ x∈S,‖w x‖)+∑ x∈S,‖w x‖) := by gcongr; exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := mass
      _ = _ := by ring
  · intro t
    have q : A t≤K*r^3*W/(N*D) := one t
    rw [eq] at q
    apply (mul_le_mul_iff_right₀ rp).mp
    calc
      _ ≤ r*(V t+V t) := by apply mul_le_mul_of_nonneg_left _ rp.le; exact le_add_of_nonneg_right (by dsimp only [V]; positivity)
      _ ≤ _ := q
      _ = _ := by ring

/-- Fourier twist in the prime mark; sample positions remain the actual products. -/
@[expose] noncomputable def markTwistedSum {N : ℕ} [NeZero N] (S : Finset (ℕ × ℕ)) (D W : ℝ)
    (b : ℕ) (l : ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ x∈S,markedPairWeight D W g x*ZMod.stdAddChar (((b:ZMod N)*(x.1:ZMod N))*l)

private noncomputable def classRadius {N : ℕ} [NeZero N] (S : Finset (ℕ × ℕ)) (D W : ℝ)
    (b : ℕ) (l : ZMod N) : ℝ :=
  Real.sqrt ((∫ y, ‖packetProfile S (fun x => (x.1:ℝ)*x.2/W)
    (fun x => markedPairWeight D W (fun _ => 1) x*ZMod.stdAddChar (((b:ZMod N)*(x.1:ZMod N))*l)) y‖^2)/W)

private lemma class_radius_bound {N : ℕ} [NeZero N] (S : Finset (ℕ × ℕ)) (D W : ℝ)
    (b : ℕ) (l : ZMod N) (g : ℝ → ℂ) (test : packetEnergyTest g) :
    ‖markTwistedSum S D W b l g‖/Real.sqrt W≤classRadius S D W b l := by
  let w := markedPairWeight D W (fun _ => 1)
  let pos (x : ℕ × ℕ) := (x.1:ℝ)*x.2/W
  let c (x : ℕ × ℕ) := w x*ZMod.stdAddChar (((b:ZMod N)*(x.1:ZMod N))*l)
  have eq : markTwistedSum S D W b l g=∑ x∈S,c x*g (pos x) := by
    apply sum_congr rfl; intro x _; dsimp only [w,c,pos,markedPairWeight]; ring
  rw [eq,classRadius,Real.sqrt_div (integral_nonneg (fun _ => sq_nonneg _))]
  exact div_le_div_of_nonneg_right ((packet_profile_duality S pos c).1 g test) (Real.sqrt_nonneg _)

private lemma class_radius_mean :
    ∃ K : ℝ, 0<K ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let T := heightCofactorCutoff N W
    2≤X → 2≤r → X^1999≤W → W≤X^2001 → ∀ (z : ZMod N), IsUnit z →
    ∀ b : ℕ, 0<b → (b:ℝ)≤X → ∀ S⊆markedTailPairs Q Z T W z,
    (∑ l : ZMod N,(classRadius S T W b l)^2)≤K*N/r^28 := by
  obtain ⟨K,kp,est⟩ := single_class_mass
  refine ⟨16*K^2,by positivity,?_⟩
  intro N inst W X r Q Z T x2 r2 wl wh z unit b bp bx S sub
  have xp : 0<X := by linarith
  have rp : 0<r := by linarith
  have wp := (pow_pos xp _).trans_le wl
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨rt,_,_,ratio⟩ := critical_scales x2 r2 wl wh
  change r≤(T:ℝ) at rt
  change W/((N:ℝ)^2*T)≤4/r^32 at ratio
  have t1 : (1:ℝ)≤T := by linarith
  let w := markedPairWeight (T:ℝ) W (fun _ => 1)
  let f (x : ℕ × ℕ) : ZMod N := (b:ZMod N)*(x.1:ZMod N)
  let pos (x : ℕ × ℕ) := (x.1:ℝ)*x.2/W
  let M := K*r^2*W/(N*T)
  let U := K*r^2*W/N
  obtain ⟨total,single⟩ := est N T W x2 wl wh t1 z unit
  have cap (a : ZMod N) : (∑ x∈S.filter (fun x => f x=a),‖w x‖)≤M := by
    by_cases ne : (S.filter (fun x => f x=a)).Nonempty
    · obtain ⟨y,hy⟩ := ne
      have inc : S.filter (fun x => f x=a)⊆(markedTailPairs Q Z T W z).filter (fun x => x.2=y.2) := by
        intro x hx
        obtain ⟨mem,eq⟩ := mem_filter.mp hx
        obtain ⟨mem',eq'⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨sub mem,dilated_mark_cofactor_unique W T z x y b x2 wp wh (by linarith) unit bp bx (sub mem) (sub mem') (eq.trans eq'.symm)⟩
      exact (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => norm_nonneg _)).trans (single y.2)
    · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]; dsimp only [M]; positivity
  have mass : (∑ x∈S,‖w x‖)≤U := (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => norm_nonneg _)).trans total
  have mean := profile_twist_energy S pos w f cap mass
  let P (l : ZMod N) := packetProfile S pos (fun x => w x*ZMod.stdAddChar (f x*l))
  change (∑ l : ZMod N,∫ y,‖P l y‖^2)≤4*N*M*U at mean
  have sqr (l : ZMod N) : (classRadius S T W b l)^2=(∫ y,‖P l y‖^2)/W :=
    Real.sq_sqrt (div_nonneg (integral_nonneg fun _ => sq_nonneg _) wp.le)
  simp_rw [sqr]; rw [←sum_div]
  calc
    _ ≤ (4*N*M*U)/W := div_le_div_of_nonneg_right mean wp.le
    _ = (4*N*K^2*r^4)*(W/((N:ℝ)^2*T)) := by dsimp only [M,U]; field_simp
    _ ≤ (4*N*K^2*r^4)*(4/r^32) := mul_le_mul_of_nonneg_left ratio (by positivity)
    _ = _ := by field_simp; norm_num

@[expose] noncomputable def twistedPacketSum {N : ℕ} [NeZero N] (Q Z : ℕ) (D W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (a b : ℕ → ℕ) (l : ZMod N) (g : ℝ → ℂ) : ℂ :=
  let row n z := markTwistedSum (survivingPairs Q Z (a n) D W z) D W (b n) l g
  ∑ n∈I,c n*(row n (u n)-row n (v n))

@[expose] noncomputable def twistedPacketNorm {N : ℕ} [NeZero N] (Q Z : ℕ) (D W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (a b : ℕ → ℕ) (l : ZMod N) : ℝ :=
  sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=‖twistedPacketSum Q Z D W I c u v a b l g‖/Real.sqrt W}

private lemma twist_norm_majorant {N : ℕ} [NeZero N] (Q Z : ℕ) (D W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (a b : ℕ → ℕ) (l : ZMod N)
    (wp : 0<W) (coeff : ∀ n∈I,‖c n‖≤1) :
    let R n z := classRadius (survivingPairs Q Z (a n) D W z) D W (b n) l
    0≤twistedPacketNorm Q Z D W I c u v a b l ∧
      twistedPacketNorm Q Z D W I c u v a b l≤∑ n∈I,(R n (u n)+R n (v n)) := by
  intro R
  let S := {y : ℝ | ∃ g, packetEnergyTest g ∧ y=‖twistedPacketSum Q Z D W I c u v a b l g‖/Real.sqrt W}
  have zeroTest : packetEnergyTest 0 := ⟨0,MemLp.zero,by simp,by simp,by simp,by simp⟩
  let f g := ‖twistedPacketSum Q Z D W I c u v a b l g‖/Real.sqrt W
  have zero : f 0∈S := ⟨_,zeroTest,rfl⟩
  have bound (g) (test : packetEnergyTest g) : f g≤∑ n∈I,(R n (u n)+R n (v n)) := by
    let row n (z : ZMod N) := markTwistedSum (survivingPairs Q Z (a n) D W z) D W (b n) l g
    have each n z : ‖row n z‖/Real.sqrt W≤R n z := class_radius_bound _ _ _ _ _ g test
    change ‖∑ n∈I,c n*(row n (u n)-row n (v n))‖/Real.sqrt W≤_
    apply (div_le_div_of_nonneg_right (norm_sum_le ..) (Real.sqrt_nonneg _)).trans
    rw [sum_div]; apply sum_le_sum; intro n hn
    rw [norm_mul]
    calc
      _ ≤ (‖row n (u n)‖+‖row n (v n)‖)/Real.sqrt W := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact (mul_le_mul (coeff n hn) (norm_sub_le ..) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ ≤ _ := by rw [add_div]; exact add_le_add (each ..) (each ..)
  have upper : ∀ y∈S, y≤∑ n∈I,(R n (u n)+R n (v n)) := by rintro _ ⟨g,hg,rfl⟩; exact bound g hg
  exact ⟨(by dsimp only [f]; positivity : 0≤f 0).trans (le_csSup ⟨_,upper⟩ zero),csSup_le ⟨_,zero⟩ upper⟩

/-- Cauchy–Schwarz in a finite family, summed in the twist variable. -/
private lemma family_square_sum {ι κ : Type*} [Fintype κ] (J : Finset ι) (A : ι → κ → ℝ) {M : ℝ}
    (row : ∀ j∈J,(∑ l,A j l^2)≤M) :
    (∑ l,(∑ j∈J,A j l)^2)≤(J.card:ℝ)^2*M := by
  calc
    _ ≤ ∑ l,(J.card:ℝ)*∑ j∈J,A j l^2 := sum_le_sum (fun l _ => sq_sum_le_card_mul_sum_sq)
    _ ≤ (J.card:ℝ)*∑ _j∈J,M := by rw [←mul_sum,sum_comm (s:=univ) (t:=J)]; exact mul_le_mul_of_nonneg_left (sum_le_sum row) (Nat.cast_nonneg _)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

private lemma critical_twist_energy :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let T := heightCofactorCutoff N W
    2≤X → 2≤r → X^1999≤W → W≤X^2001 →
    ∀ (I : Finset ℕ) (c : ZMod N → ℕ → ℂ) (u v : ℕ → ZMod N) (a b : ℕ → ℕ),
    (I.card:ℝ)≤r → (∀ l, ∀ n∈I,‖c l n‖≤1) →
    (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n) ∧ 0<b n ∧ (b n:ℝ)≤X) →
    (∑ l : ZMod N,(twistedPacketNorm Q Z T W I (c l) u v a b l)^2)≤C*N/r^26 := by
  obtain ⟨K,kp,est⟩ := class_radius_mean
  refine ⟨4*K,by positivity,?_⟩
  intro N inst W X r Q Z T x2 r2 wl wh I c u v a b cnt coeff data
  have xp : 0<X := by linarith
  have rp : 0<r := by linarith
  have wp := (pow_pos xp _).trans_le wl
  let R n (z : ZMod N) (l : ZMod N) := classRadius (survivingPairs Q Z (a n) T W z) T W (b n) l
  let A n l := R n (u n) l+R n (v n) l
  have row (n) (hn : n∈I) : (∑ l : ZMod N,A n l^2)≤4*(K*N/r^28) := by
    obtain ⟨hu,hv,bp,bx⟩ := data n hn
    have bound z (hz : IsUnit z) : (∑ l : ZMod N,R n z l^2)≤K*N/r^28 :=
      est N W x2 r2 wl wh z hz (b n) bp bx _ (filter_subset ..)
    calc
      _ ≤ ∑ l : ZMod N,2*(R n (u n) l^2+R n (v n) l^2) := sum_le_sum (fun l _ => by dsimp only [A]; nlinarith only [sq_nonneg (R n (u n) l-R n (v n) l)])
      _ ≤ _ := by rw [←mul_sum,sum_add_distrib]; linarith only [bound _ hu,bound _ hv]
  calc
    _ ≤ ∑ l : ZMod N,(∑ n∈I,A n l)^2 := by
      apply sum_le_sum; intro l _
      have e := twist_norm_majorant Q Z T W I (c l) u v a b l wp (coeff l)
      exact pow_le_pow_left₀ e.1 e.2 _
    _ ≤ (I.card:ℝ)^2*(4*(K*N/r^28)) := family_square_sum I A row
    _ ≤ r^2*(4*(K*N/r^28)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) cnt 2) (by positivity)
    _ = _ := by field_simp

/-- Mean square of the sum of critical operator norms, at every sufficiently
large modulus. Each twist and each height may choose its own small coefficients. -/
theorem mixed_mark_twist_mean :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    ∀ (J : Finset ℕ) (I : ℕ → Finset ℕ) (c : ℕ → ZMod N → ℕ → ℂ)
      (u v : ℕ → ℕ → ZMod N) (a b : ℕ → ℕ → ℕ),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, ∀ l, ∀ n∈I j, ‖c j l n‖≤1) →
    (∀ j∈J, ∀ n∈I j, IsUnit (u j n) ∧ IsUnit (v j n) ∧ 0<b j n ∧ (b j n:ℝ)≤X) →
    let F j (l : ZMod N) := twistedPacketNorm Q Z (heightCofactorCutoff N (W j)) (W j) (I j) (c j l) (u j) (v j) (a j) (b j) l
    (∑ l : ZMod N,(∑ j∈J,F j l)^2)/(N:ℝ)≤C/r^24 := by
  obtain ⟨K,kp,est⟩ := critical_twist_energy
  refine ⟨1000001^2*K,by positivity,?_⟩
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have xt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp nt
  have rt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/100)).comp xt
  filter_upwards [critical_window_sizes,rt.eventually_ge_atTop 2] with N sizes r2
  intro inst X r Q Z Y W J I c u v a b data coeff items F
  obtain ⟨x2,yc,count⟩ := @sizes inst
  change (Y:ℝ)≤r at yc
  change 2≤r at r2
  have rp : 0<r := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have heights := count J (fun j hj => (data j hj).2.1)
  change (J.card:ℝ)≤1000001*r at heights
  have row (j) (hj : j∈J) : (∑ l : ZMod N,F j l^2)≤K*N/r^26 := by
    obtain ⟨wl,wh,sub⟩ := data j hj
    have len := card_le_card sub
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at len
    exact est N (W j) x2 r2 wl wh (I j) (c j) (u j) (v j) (a j) (b j)
      ((by exact_mod_cast len : ((I j).card:ℝ)≤Y).trans yc) (coeff j hj) (items j hj)
  calc
    _ ≤ (J.card:ℝ)^2*(K*N/r^26)/N := div_le_div_of_nonneg_right (family_square_sum J F row) np.le
    _ ≤ (1000001*r)^2*(K*N/r^26)/N := by gcongr
    _ = _ := by field_simp

#print axioms mixed_mark_twist_mean

lemma zero_twist_sum {N : ℕ} [NeZero N] {Q Z : ℕ} {D W : ℝ} (dp : 0≤D)
    (big : ⌊2*W⌋₊≤Q^2) (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (a b : ℕ → ℕ) (g : ℝ → ℂ) :
    twistedPacketSum Q Z D W I c u v a b 0 g =
      ∑ t∈Icc 1 ⌊2*W⌋₊,baseFilteredCofactor Q Z D W I c u v a g t := by
  let B := ⌊2*W⌋₊
  let w := markedPairWeight D W g
  let S n (z : ZMod N) := survivingPairs Q Z (a n) D W z
  let V (z : ZMod N) t := ∑ x∈(markedTailPairs Q Z D W z).filter (fun x => x.2=t),w x
  have fiber (n) (z : ZMod N) (t) :
      (∑ x∈(S n z).filter (fun x => x.2=t),w x)=if a n∣t then 0 else V z t := by
    have eq : (S n z).filter (fun x => x.2=t) =
        if a n∣t then ∅ else (markedTailPairs Q Z D W z).filter (fun x => x.2=t) := by
      ext x
      by_cases ht : x.2=t <;> by_cases dv : a n∣t <;> simp [S,survivingPairs,ht,dv]
    rw [eq]; split_ifs <;> simp [V]
  have row (n) (z : ZMod N) : markTwistedSum (S n z) D W (b n) (0:ZMod N) g =
      ∑ t∈Icc 1 B,if a n∣t then 0 else V z t := by
    have eq : (∑ t∈Icc 1 B,∑ x∈(S n z).filter (fun x => x.2=t),w x)=∑ x∈S n z,w x := by
      apply sum_fiberwise_of_maps_to; intro x hx
      obtain ⟨_,pr,tp,_,_,cap⟩ := marked_pair_properties dp big x (mem_filter.mp hx).1
      exact mem_Icc.mpr ⟨tp,(Nat.le_mul_of_pos_left _ pr.pos).trans cap⟩
    simp_rw [fiber] at eq
    simpa only [markTwistedSum,mul_zero,AddChar.map_zero_eq_one,mul_one] using eq.symm
  change (∑ n∈I,c n*(markTwistedSum (S n (u n)) D W (b n) (0:ZMod N) g-markTwistedSum (S n (v n)) D W (b n) (0:ZMod N) g))=_
  simp_rw [row,←sum_sub_distrib,mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro t _
  dsimp only [baseFilteredCofactor]
  apply sum_congr rfl; intro n _
  split_ifs <;> simp [V,testedCofactor,w]

#print axioms zero_twist_sum

/-- At zero twist the signed operator norms recover the original critical
norms, summed over all heights, with the height-dependent cutoff on one side. -/
theorem mixed_zero_mark_twist :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ)
      (u v : ℕ → ℕ → ZMod N) (a b : ℕ → ℕ → ℕ),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤r ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n) ∧ (a j n).Prime ∧ a j n≤Y) →
    (∑ j∈J,|signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      twistedPacketNorm Q Z (heightCofactorCutoff N (W j)) (W j) (I j) (c j) (u j) (v j) (a j) (b j) 0|)≤C/r^14 := by
  obtain ⟨K,kp,sums⟩ := critical_filtered_cutoff_comparison
  refine ⟨1000001*K,by positivity,?_⟩
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have xt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp nt
  have rt := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/100)).comp xt
  filter_upwards [critical_window_sizes,rt.eventually_ge_atTop 2] with N sizes r2
  intro inst X r Q Z Y W even J D I c u v a b data items
  obtain ⟨x2,yc,count⟩ := @sizes inst
  change (Y:ℝ)≤r at yc
  change 2≤r at r2
  have rp : 0<r := by linarith
  have r1 : 1≤r := by linarith
  have heights := count J (fun j hj => (data j hj).2.1)
  change (J.card:ℝ)≤1000001*r at heights
  calc
    _ ≤ ∑ _j∈J,K/r^15 := by
      apply sum_le_sum; intro j hj
      obtain ⟨wl,wh,d1,dr,sub⟩ := data j hj
      have len := card_le_card sub
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at len
      have coeff : (∑ n∈I j,‖c j n‖)≤r := calc
        _ ≤ ∑ _n∈I j,(1:ℝ) := sum_le_sum (fun n hn => (items j hj n hn).1)
        _ = ((I j).card:ℝ) := by simp
        _ ≤ (Y:ℝ) := by exact_mod_cast len
        _ ≤ r := yc
      have xp : 0<X := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) x2
      have wp := (pow_pos xp _).trans_le wl
      let V := heightCofactorCutoff N (W j)
      have rv : r≤(V:ℝ) := (critical_scales x2 r2 wl wh).1
      let F := rawPacket Q Z (D j) (W j) (I j) (c j) (u j) (v j)
      let G := twistedPacketSum Q Z V (W j) (I j) (c j) (u j) (v j) (a j) (b j) (0:ZMod N)
      let M (z : ZMod N) := ((markedTailPairs Q Z (D j) (W j) z).card:ℝ)*(2*D j*Real.log ⌊2*W j⌋₊)
      apply test_sup_distance (fun g => ‖F g‖/Real.sqrt (W j)) (fun g => ‖G g‖/Real.sqrt (W j))
        (M:=(∑ n∈I j,‖c j n‖*(M (u j n)+M (v j n)))/Real.sqrt (W j))
      · intro g test
        rw [←sub_div,abs_div,abs_of_pos (Real.sqrt_pos.mpr wp)]
        have eq := zero_twist_sum (by linarith : 0≤(V:ℝ)) (critical_tail_cutoff x2 wp wh) (I j) (c j) (u j) (v j) (a j) (b j) g (Z:=Z)
        have e := sums N (D j) V (W j) even x2 r2 wl wh d1 (dr.trans rv) (r1.trans rv) le_rfl (I j) (c j) (u j) (v j) (a j) coeff
          (fun n hn => ⟨(items j hj n hn).2.1,(items j hj n hn).2.2.1,(items j hj n hn).2.2.2.1,
            (by exact_mod_cast (items j hj n hn).2.2.2.2 : (a j n:ℝ)≤Y).trans yc⟩) g test
        change G g=_ at eq
        change ‖F g-_‖/Real.sqrt (W j)≤K/r^15 at e
        rw [←eq] at e
        exact (div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)).trans e
      · exact signed_test_mass Q Z (D j) (W j) wp (by linarith) (I j) (c j) (u j) (v j)
    _ ≤ (1000001*r)*(K/r^15) := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right heights (by positivity)
    _ = _ := by field_simp

#print axioms mixed_zero_mark_twist

/-- Counting exceptional twists from their squared norm sum. -/
lemma twist_exception_fraction {N : ℕ} [NeZero N] (F : ZMod N → ℝ) {C r : ℝ}
    (rp : 0<r) (energy : (∑ l,F l^2)/(N:ℝ)≤C/r^24) :
    (((univ : Finset (ZMod N)).filter (fun l => 1/r^6≤F l)).card:ℝ)/N≤C/r^12 := by
  let A := (univ : Finset (ZMod N)).filter (fun l => 1/r^6≤F l)
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have low : (A.card:ℝ)*(1/r^6)^2≤∑ l,F l^2 := calc
    _ = ∑ _l∈A,(1/r^6)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ l∈A,F l^2 := sum_le_sum (fun l hl => pow_le_pow_left₀ (by positivity) (mem_filter.mp hl).2 2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h := (div_le_div_of_nonneg_right low np.le).trans energy
  have e : (A.card:ℝ)/N = ((A.card:ℝ)*(1/r^6)^2/N)*r^12 := by field_simp
  change (A.card:ℝ)/N≤_; rw [e]
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg rp.le _)).trans_eq (by field_simp)

#print axioms twist_exception_fraction

end HypothesisS
