module
public import PowerFreePrimeTail
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Dual energy norm of the signed, power-free block table on a single packet. -/
public section
open MeasureTheory Finset
open scoped Interval ComplexConjugate Classical
namespace HypothesisS

/-- Unit energy tests extended by zero from the packet interval. -/
@[expose] def packetEnergyTest (g : ℝ → ℂ) : Prop :=
  ∃ h : ℝ → ℂ, MemLp h 2 volume ∧
    (∀ a b, a≤b → g b-g a=∫ z in a..b,h z) ∧
    (∀ x, x≤1 → g x=0) ∧ (∀ x, 2≤x → g x=0) ∧ (∫ z, ‖h z‖^2)≤1

private def clip (x : ℝ) := max 1 (min x 2)
private lemma clip_lo (x : ℝ) : 1≤clip x := le_max_left ..
private lemma clip_hi (x : ℝ) : clip x≤2 := max_le (by norm_num) (min_le_right ..)

private noncomputable def slab (x : ℝ) (c : ℂ) : ℝ → ℂ :=
  (Set.Ioc 1 x).indicator (fun _ => c)

/-- The centered step at a sample location, including the zero traces. -/
@[expose] noncomputable def packetStep (x y : ℝ) : ℂ :=
  (if 1<y ∧ y≤max 1 (min x 2) then 1 else 0) -
  (if 1<y ∧ y≤2 then ((max 1 (min x 2)-1:ℝ):ℂ) else 0)

private lemma step_eq (x : ℝ) : packetStep x = slab (clip x) 1 - slab 2 ((clip x-1:ℝ):ℂ) := by
  funext y; simp only [packetStep,Pi.sub_apply,slab,Set.indicator,Set.mem_Ioc,clip]


private lemma slab_lp (x : ℝ) (c : ℂ) (p : ENNReal) : MemLp (slab x c) p volume :=
  memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet _ (.inr (measure_Ioc_lt_top.ne))

private lemma step_lp (x : ℝ) (p : ENNReal) : MemLp (packetStep x) p volume := by
  rw [step_eq]; exact (slab_lp ..).sub (slab_lp ..)

private lemma slab_int {x : ℝ} (hx : 1≤x) (c : ℂ) : (∫ y, slab x c y)=((x-1:ℝ):ℂ)*c := by
  rw [slab,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc_of_le hx,Complex.real_smul]

private lemma step_zero (x : ℝ) : (∫ y, packetStep x y)=0 := by
  simp only [step_eq,Pi.sub_apply]
  rw [integral_sub (memLp_one_iff_integrable.mp (slab_lp (clip x) 1 1)) (memLp_one_iff_integrable.mp (slab_lp 2 ((clip x-1:ℝ):ℂ) 1))]
  rw [slab_int (clip_lo x),slab_int (by norm_num : (1:ℝ)≤2)]; norm_num

private lemma slab_pair (x : ℝ) (c : ℂ) (h : ℝ → ℂ) :
    (∫ y, slab x c y*h y)=c*∫ y in Set.Ioc 1 x,h y := by
  have eq : (fun y => slab x c y*h y)=(Set.Ioc 1 x).indicator (fun y => c*h y) := by
    funext y; by_cases hy : y∈Set.Ioc 1 x <;> simp [slab,hy]
  rw [eq,integral_indicator measurableSet_Ioc,integral_const_mul]

private lemma step_pair {g h : ℝ → ℂ} (hh : MemLp h 2 volume)
    (prim : ∀ a b, a≤b → g b-g a=∫ z in a..b,h z)
    (left : ∀ x,x≤1 → g x=0) (right : ∀ x,2≤x → g x=0) (x : ℝ) :
    (∫ y, packetStep x y*h y)=g x := by
  simp only [step_eq,Pi.sub_apply,sub_mul]
  rw [integral_sub (f:=fun y => slab (clip x) 1 y*h y) (g:=fun y => slab 2 ((clip x-1:ℝ):ℂ) y*h y) ((slab_lp _ _ 2).integrable_mul hh) ((slab_lp _ _ 2).integrable_mul hh),slab_pair,slab_pair,
    ←intervalIntegral.integral_of_le (clip_lo x),←intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2),
    ←prim _ _ (clip_lo x),←prim _ _ (by norm_num : (1:ℝ)≤2),left 1 le_rfl,right 2 le_rfl]
  simp only [sub_zero,mul_zero,one_mul]
  by_cases lo : x≤1
  · rw [left x lo]; exact left _ (max_le le_rfl ((min_le_left x 2).trans lo))
  · by_cases hi : 2≤x
    · rw [right x hi,right _ (by simp [clip,min_eq_right hi])]
    · simp [clip,min_eq_left (le_of_not_ge hi),max_eq_right (le_of_not_ge lo)]

@[expose] noncomputable def packetProfile {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c : ι → ℂ) (y : ℝ) :=
  ∑ i ∈ S,c i*packetStep (x i) y

private lemma profile_lp {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c : ι → ℂ) (p : ENNReal) :
    MemLp (packetProfile S x c) p volume := memLp_finsetSum S (fun i _ => (step_lp (x i) p).const_mul (c i))

private lemma profile_int {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c : ι → ℂ) :
    (∫ y,packetProfile S x c y)=0 := by
  unfold packetProfile; rw [integral_finsetSum S (fun i _ => ((memLp_one_iff_integrable.mp (step_lp (x i) 1)).const_mul (c i)))]
  simp_rw [integral_const_mul,step_zero,mul_zero]; simp

private lemma profile_out {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c : ι → ℂ) (y : ℝ)
    (out : y∉Set.Ioc (1:ℝ) 2) : packetProfile S x c y=0 := by
  have no (i : ι) : ¬(1<y ∧ y≤clip (x i)) := fun v => out ⟨v.1,v.2.trans (clip_hi _)⟩
  change ¬(1<y ∧ y≤2) at out
  unfold clip at no
  simp only [packetProfile,packetStep,ite_eq_right (no _),ite_eq_right out,sub_zero,mul_zero,sum_const_zero]

private lemma profile_pair {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c : ι → ℂ) {g h : ℝ → ℂ}
    (hh : MemLp h 2 volume) (prim : ∀ a b,a≤b → g b-g a=∫ z in a..b,h z)
    (left : ∀ x,x≤1 → g x=0) (right : ∀ x,2≤x → g x=0) :
    (∫ y,packetProfile S x c y*h y)=∑ i∈S,c i*g (x i) := by
  simp only [packetProfile,sum_mul,mul_assoc]
  rw [integral_finsetSum (f:=fun i y => c i*(packetStep (x i) y*h y)) S (fun i _ => ((step_lp (x i) 2).integrable_mul hh).const_mul (c i))]
  simp_rw [integral_const_mul,step_pair hh prim left right]

private lemma primitive_of_step {h : ℝ → ℂ} (hi : Integrable h)
    (out : ∀ y, y∉Set.Ioc (1:ℝ) 2 → h y=0) (mean : (∫ y,h y)=0) :
    let g (x : ℝ) := ∫ y in (1:ℝ)..x,h y
    (∀ a b : ℝ, a≤b → g b-g a=∫ y in a..b,h y) ∧
    (∀ x : ℝ,x≤1 → g x=0) ∧ (∀ x : ℝ,2≤x → g x=0) := by
  intro g
  refine ⟨fun a b _ => intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable,?_,?_⟩
  · intro x hx
    dsimp [g]; rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hx]
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun y hy => out y (fun h => h.1.not_ge hy.2)),neg_zero]
  · intro x hx
    dsimp [g]; rw [intervalIntegral.integral_of_le (by linarith),←integral_indicator measurableSet_Ioc]
    have eq : (Set.Ioc (1:ℝ) x).indicator h=h := by
      funext y; by_cases hy : y∈Set.Ioc (1:ℝ) x
      · exact Set.indicator_of_mem hy _
      · rw [Set.indicator_of_notMem hy,out y (fun v => hy ⟨v.1,v.2.trans hx⟩)]
    rwa [eq]

/-- The centered cumulative step gives the exact norm, attained by a unit
energy test, even with coincident sample locations and complex coefficients. -/
theorem packet_profile_duality {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c : ι → ℂ) :
    let R := Real.sqrt (∫ y,‖packetProfile S x c y‖^2)
    (∀ g, packetEnergyTest g → ‖∑ i∈S,c i*g (x i)‖≤R) ∧
    ∃ g, packetEnergyTest g ∧ ‖∑ i∈S,c i*g (x i)‖=R := by
  intro R
  let F := packetProfile S x c
  have lp := profile_lp S x c 2
  have rp : 0≤R := Real.sqrt_nonneg _
  have rs : R^2=∫ y,‖F y‖^2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  constructor
  · intro g hg; obtain ⟨h,hh,prim,left,right,unit⟩ := hg
    rw [←profile_pair S x c hh prim left right]
    have en := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (show MemLp F (ENNReal.ofReal 2) volume by simpa using lp)
      (show MemLp h (ENNReal.ofReal 2) volume by simpa using hh)
    have est : (∫ y,‖F y‖*‖h y‖)≤R*Real.sqrt (∫ y,‖h y‖^2) := by
      simpa [R,F,Real.sqrt_eq_rpow] using en
    have norm := norm_integral_le_integral_norm (fun y => F y*h y) (μ:=volume)
    simp only [norm_mul] at norm
    have small := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr unit) rp
    exact (norm.trans est).trans (by simpa using small)
  · by_cases zero : R=0
    · refine ⟨fun _ => 0,⟨fun _ => 0,MemLp.zero,?_,by simp,by simp,by simp⟩,by simp [zero]⟩
      simp
    let h (y : ℝ) := ((R⁻¹:ℝ):ℂ)*conj (F y)
    have hl : MemLp h 2 volume := lp.star.const_mul _
    have hi : Integrable h := memLp_one_iff_integrable.mp ((profile_lp S x c 1).star.const_mul _)
    have out (y : ℝ) (hy : y∉Set.Ioc (1:ℝ) 2) : h y=0 := by simp [h,F,profile_out S x c y hy]
    have mean : (∫ y,h y)=0 := by simp [h,integral_const_mul,integral_conj,F,profile_int]
    have unit : (∫ y,‖h y‖^2)≤1 := by
      dsimp only [h]; simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr rp),
        RCLike.norm_conj,mul_pow,integral_const_mul]
      rw [←rs]; field_simp; exact le_rfl
    let g (x : ℝ) := ∫ y in (1:ℝ)..x,h y
    obtain ⟨prim,left,right⟩ := primitive_of_step hi out mean
    refine ⟨g,⟨h,hl,prim,left,right,unit⟩,?_⟩
    rw [←profile_pair S x c hl prim left right]
    have prod (y : ℝ) : F y*h y=((R⁻¹:ℝ):ℂ)*((‖F y‖^2:ℝ):ℂ) := by
      dsimp only [h]; rw [mul_left_comm,Complex.mul_conj']; push_cast; rfl
    change ‖∫ y,F y*h y‖=R
    simp_rw [prod]; rw [integral_const_mul,integral_complex_ofReal,←rs,←Complex.ofReal_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    field_simp

#print axioms packet_profile_duality

/-- The original packet norm for a fixed combination of small-input rows. -/
@[expose] noncomputable def signedPacketNorm {N : ℕ} (Q B Z : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (u v : ℕ → ZMod N) : ℝ :=
  sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=
    ‖∑ n∈I,c n*(signedMarkedBand Q B Z D W (u n) g-signedMarkedBand Q B Z D W (v n) g)‖/Real.sqrt W}

/-- A common test on all endpoints, with the small-side coefficient already applied. -/
@[expose] noncomputable def weightedPowerTable {N : ℕ} (Q B L Z k : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (a : ℕ → ℕ) (u v : ℕ → ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ n∈I,c n*(powerFreeBlockTail Q B L Z (a n) k D W (u n) g-powerFreeBlockTail Q B L Z (a n) k D W (v n) g)

private lemma table_is_atomic {N : ℕ} (Q B L Z k : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (a : ℕ → ℕ) (u v : ℕ → ZMod N) :
    ∃ (S : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ)) (x : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ) (b : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℂ),
    (∀ i∈S,∃ m : ℕ,x i=(m:ℝ)*L/W) ∧ (∀ g, weightedPowerTable Q B L Z k D W I c a u v g=∑ i∈S,b i*g (x i)) := by
  let T (n : ℕ) := (markedCofactors N Q B Z (a n) D).filter (cofactorPowerFree k)
  let J (t : ℕ) := range (blockNumber B L t)
  let e (j : ℕ) := (j+1)*L
  let f (z : ZMod N) (t j : ℕ) : ℂ := ((criticalBlockPrimes Q L j (z*(t:ZMod N)⁻¹)).card:ℂ)
  refine ⟨I.sigma (fun n => (T n).sigma J),fun i => (e i.2.2:ℝ)*i.2.1/W,
    fun i => c i.1*cofactorMu D i.2.1*(f (u i.1) i.2.1 i.2.2-f (v i.1) i.2.1 i.2.2)*(Real.log (e i.2.2):ℂ),?_,?_⟩
  · intro i _; refine ⟨(i.2.2+1)*i.2.1,?_⟩; dsimp only [e]; push_cast; ring
  intro g
  unfold weightedPowerTable powerFreeBlockTail blockCountTail
  rw [sum_sigma]; apply sum_congr rfl; intro n _
  rw [←sum_sub_distrib,mul_sum,sum_sigma]
  apply sum_congr rfl; intro t _
  rw [←mul_sub]; unfold countTailRow
  rw [←sum_sub_distrib,mul_sum,mul_sum]
  apply sum_congr rfl; intro j _; dsimp only [f,e]; ring

/-- Signed class counts are combined before centering and taking the L² norm. -/
theorem power_table_energy_norm {N : ℕ} (Q B L Z k : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (a : ℕ → ℕ) (u v : ℕ → ZMod N) :
    let T := weightedPowerTable Q B L Z k D W I c a u v
    let R := Real.sqrt (∫ y,‖T (fun x => packetStep x y)‖^2)
    (∀ g, packetEnergyTest g → ‖T g‖≤R) ∧ ∃ g, packetEnergyTest g ∧ ‖T g‖=R := by
  intro T R
  obtain ⟨S,x,b,_,atom⟩ := table_is_atomic Q B L Z k D W I c a u v
  have eq : R=Real.sqrt (∫ y,‖packetProfile S x b y‖^2) := by
    dsimp only [R,T]; simp_rw [atom]; rfl
  rw [eq]
  have dual := packet_profile_duality S x b
  constructor
  · intro g hg; dsimp only [T]; rw [atom]; exact dual.1 g hg
  · obtain ⟨g,test,hit⟩ := dual.2
    exact ⟨g,test,(congrArg norm (atom g)).trans hit⟩

#print axioms power_table_energy_norm

private lemma profile_mesh {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c : ι → ℂ)
    (z : ℕ → ℝ) (M : ℕ) (mono : Monotone z) (first : z 0=1) (last : z M=2)
    (gap : ∀ m<M,∀ i∈S,clip (x i)≤z m ∨ z (m+1)≤clip (x i)) :
    (∫ y,‖packetProfile S x c y‖^2)=
      ∑ m∈range M,(z (m+1)-z m)*‖packetProfile S x c (z (m+1))‖^2 := by
  let F (y : ℝ) := ‖packetProfile S x c y‖^2
  have integrable : Integrable F := (profile_lp S x c 2).integrable_norm_pow (p:=2) (by decide)
  have supported : (Set.Ioc (1:ℝ) 2).indicator F=F := by
    funext y; by_cases hy : y∈Set.Ioc (1:ℝ) 2
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy]; simp [F,profile_out S x c y hy]
  have all : (∫ y,F y)=∫ y in z 0..z M,F y := by
    rw [first,last,intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2),←integral_indicator measurableSet_Ioc,supported]
  change (∫ y,F y)=_
  rw [all,←intervalIntegral.sum_integral_adjacent_intervals (a:=z) (n:=M) (fun _ _ => integrable.intervalIntegrable)]
  apply sum_congr rfl; intro m hm
  have ml := mem_range.mp hm
  have lo : 1≤z m := first ▸ mono (Nat.zero_le m)
  have hi : z (m+1)≤2 := last ▸ mono ml
  have inc := mono (Nat.le_succ m)
  rw [intervalIntegral.integral_of_le inc]
  calc
    _ = ∫ _y in Set.Ioc (z m) (z (m+1)),F (z (m+1)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      obtain ⟨yl,yr⟩ := hy
      have ly := lo.trans_lt yl
      have lr := ly.trans_le yr
      have yr2 := yr.trans hi
      have step (i) (hi' : i∈S) : packetStep (x i) y=packetStep (x i) (z (m+1)) := by
        change (if 1<y ∧ y≤clip (x i) then _ else _)-(if 1<y ∧ y≤2 then _ else _)=_
        unfold packetStep; change _=(if 1<z (m+1) ∧ z (m+1)≤clip (x i) then _ else _)-_
        rcases gap m ml i hi' with before|after
        · have a := (before.trans_lt yl).not_ge
          have b := ((before.trans_lt yl).trans_le yr).not_ge
          simp [a,b,ly,lr,yr2,hi]
        · simp [yr.trans after,after,ly,lr,yr2,hi]
      have same : packetProfile S x c y=packetProfile S x c (z (m+1)) := by
        apply sum_congr rfl; intro i hi'; rw [step i hi']
      exact congrArg (fun x : ℂ => ‖x‖^2) same
    _ = _ := by rw [setIntegral_const,Real.volume_real_Ioc_of_le inc]; rfl

/-- The squared dual norm is an exact sum over the common product grid,
regardless of coincidences between labels, cofactors or prime blocks. -/
theorem power_table_product_grid {N : ℕ} (Q B L Z k : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (a : ℕ → ℕ) (u v : ℕ → ZMod N) (wp : 0<W) (lp : 0<L) :
    let T := weightedPowerTable Q B L Z k D W I c a u v
    let F (y : ℝ) := T (fun x => packetStep x y)
    let M := ⌊2*W/(L:ℝ)⌋₊+1
    let z (m : ℕ) := max 1 (min ((m:ℝ)*L/W) 2)
    (∫ y,‖F y‖^2)=∑ m∈range M,(z (m+1)-z m)*‖F (z (m+1))‖^2 := by
  intro T F M z
  obtain ⟨S,x,b,grid,atom⟩ := table_is_atomic Q B L Z k D W I c a u v
  have eq : F=packetProfile S x b := by funext y; exact atom _
  have mono : Monotone z := by intro i j ij; dsimp only [z]; gcongr
  have start : z 0=1 := by dsimp only [z]; norm_num
  have last : z M=2 := by
    have lim := Nat.lt_floor_add_one (2*W/(L:ℝ))
    have r : 2*W/(L:ℝ) < (M:ℝ) := by simpa [M] using lim
    have height := (div_lt_iff₀ (by exact_mod_cast lp : 0<(L:ℝ))).mp r
    have bound := (le_div_iff₀ wp).mpr height.le
    simp [z,min_eq_right bound]
  rw [eq]; apply profile_mesh S x b z M mono start last
  intro j _ i hi
  obtain ⟨m,atGrid⟩ := grid i hi
  rw [atGrid]; change z m≤z j ∨ z (j+1)≤z m
  rcases le_or_gt m j with le|lt
  · exact Or.inl (mono le)
  · exact Or.inr (mono lt)

#print axioms power_table_product_grid

/-- Transfer an attained energy norm through a uniform error on its tests. -/
lemma packet_norm_comparison (A T : (ℝ → ℂ) → ℂ) {r R E : ℝ} (rp : 0<r)
    (approx : ∀ g, packetEnergyTest g → ‖A g-T g‖/r≤E)
    (upper : ∀ g, packetEnergyTest g → ‖T g‖≤R)
    (attained : ∃ g, packetEnergyTest g ∧ ‖T g‖=R) :
    |sSup {y : ℝ | ∃ g,packetEnergyTest g ∧ y=‖A g‖/r}-R/r|≤E := by
  obtain ⟨g,hg,hit⟩ := attained
  let V := {y : ℝ | ∃ g,packetEnergyTest g ∧ y=‖A g‖/r}
  have ne : V.Nonempty := ⟨_,g,hg,rfl⟩
  have close (f) (hf : packetEnergyTest f) : |‖A f‖/r-‖T f‖/r|≤E := by
    rw [←sub_div,abs_div,abs_of_pos rp]
    exact (div_le_div_of_nonneg_right (abs_norm_sub_norm_le ..) rp.le).trans (approx f hf)
  have up : ∀ y∈V,y≤R/r+E := by
    rintro y ⟨f,hf,rfl⟩
    have raw := (abs_le.mp (close f hf)).2
    have small := div_le_div_of_nonneg_right (upper f hf) rp.le
    change ‖T f‖/r≤R/r at small
    linarith
  change |sSup V-R/r|≤E
  apply abs_le.mpr
  have hi := csSup_le ne up
  have lo := le_csSup (show BddAbove V from ⟨_,up⟩) (show ‖A g‖/r∈V from ⟨g,hg,rfl⟩)
  have lower := (abs_le.mp (close g hg)).1
  rw [hit] at lower
  constructor <;> linarith

#print axioms packet_norm_comparison

/-- A scalar packet variance with a uniform error for arbitrary projected
small-input coefficients. Only the original prime tail occurs on the norm side. -/
theorem critical_signed_packet_variance :
    ∃ C : ℝ,0<C ∧ ∀ (N s : ℕ) [NeZero N] (W D : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    let L := ⌊X⌋₊*N
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤X^((1:ℝ)/100) →
    s≤1 → (s=0 → W≤(N:ℝ)^2*X^((4:ℝ)/10)) →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (a : ℕ → ℕ) (u v : ℕ → ZMod N),
    (∀ n∈I,1<a n ∧ (a n:ℝ)≤X^((1:ℝ)/100) ∧ IsUnit (u n) ∧ IsUnit (v n)) →
    let T := weightedPowerTable Q B L Z (2+s) D W I c a u v
    |signedPacketNorm Q B Z D W I c u v - Real.sqrt (∫ y,‖T (fun x => packetStep x y)‖^2)/Real.sqrt W|≤
      (∑ n∈I,‖c n‖)*(C*X^((-8:ℝ)/100)) := by
  obtain ⟨C,cp,row⟩ := critical_power_free_blocks
  refine ⟨C,cp,?_⟩
  intro N s inst W D X Q Z B L even x2 wl wh d1 dx ss extra I c a u v data T
  let A (g : ℝ → ℂ) := ∑ n∈I,c n*(signedMarkedBand Q B Z D W (u n) g-signedMarkedBand Q B Z D W (v n) g)
  let r := Real.sqrt W
  let R := Real.sqrt (∫ y,‖T (fun x => packetStep x y)‖^2)
  let E := (∑ n∈I,‖c n‖)*(C*X^((-8:ℝ)/100))
  have wp := (pow_pos (by linarith : 0<X) 1999).trans_le wl
  have rp : 0<r := Real.sqrt_pos.mpr wp
  have approx (g) (hg : packetEnergyTest g) : ‖A g-T g‖/r≤E := by
    obtain ⟨h,hh,prim,left,right,unit⟩ := hg
    dsimp only [A,T,weightedPowerTable]
    rw [←sum_sub_distrib]
    simp_rw [←mul_sub]
    refine (div_le_div_of_nonneg_right (norm_sum_le ..) rp.le).trans ?_
    rw [sum_div]; dsimp only [E]; rw [sum_mul]
    apply sum_le_sum; intro n hn
    obtain ⟨ap,ax,hu,hv⟩ := data n hn
    rw [norm_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (row N (a n) s W D even x2 wl wh d1 dx ap ax ss extra
      (u n) (v n) hu hv g h hh prim left right unit) (norm_nonneg _)
  obtain ⟨upper,g,hg,hit⟩ := power_table_energy_norm Q B L Z (2+s) D W I c a u v
  change ‖T g‖=R at hit
  exact packet_norm_comparison A T rp approx upper ⟨g,hg,hit⟩

#print axioms critical_signed_packet_variance

open Filter

/-- The scalar variance approximation is summable over all critical half-dyadic
packets, for uniformly bounded combinations on the actual small-input window. -/
theorem mixed_packet_variances :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let A := (Real.log N)^2*(Real.log (Real.log N))^4
    let I := Icc 2 ⌊2*A⌋₊
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let L := ⌊X⌋₊*N
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (s : ℕ → ℕ) (a : ℕ → ℕ → ℕ)
      (c : ℕ → ℕ → ℂ) (u v : ℕ → ℕ → ZMod N),
    (∀ j∈J,X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^((1:ℝ)/100) ∧ s j≤1 ∧ (s j=0 → W j≤(N:ℝ)^2*X^((4:ℝ)/10))) →
    (∀ j∈J, ∀ n∈I,1<a j n ∧ a j n≤n ∧ ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n)) →
    let T (j : ℕ) := weightedPowerTable Q ⌊2*W j⌋₊ L Z (2+s j) (D j) (W j) I (c j) (a j) (u j) (v j)
    (∑ j∈J,|signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) I (c j) (u j) (v j)-
      Real.sqrt (∫ y,‖T j (fun x => packetStep x y)‖^2)/Real.sqrt (W j)|)≤C*X^((-6:ℝ)/100) := by
  obtain ⟨C,cp,row⟩ := critical_signed_packet_variance
  refine ⟨C,cp,?_⟩
  have window := mixed_labels_fit_power ((1:ℝ)/100000) (by norm_num)
  have grows := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [sum_mixed_packet_errors cp.le,window,grows.eventually_ge_atTop 2] with N heights win big
  intro inst X A I Q Z L W even J D s a c u v packets items T
  change 2≤X at big
  have xp : 0<X := by linarith
  have labels : (⌊2*A⌋₊:ℝ)≤X^((1:ℝ)/100) := by
    have eq : X^((1:ℝ)/100)=(N:ℝ)^((1:ℝ)/100000) := by dsimp only [X]; rw [←Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    rw [eq]; refine (Nat.floor_le (by dsimp [A]; positivity)).trans ?_
    dsimp only [A]; nlinarith only [win,mul_nonneg (sq_nonneg (Real.log N)) (pow_nonneg (sq_nonneg (Real.log (Real.log N))) 2)]
  have num : (I.card:ℝ)≤X^((1:ℝ)/100) := by
    have raw : I.card≤⌊2*A⌋₊ := by dsimp [I]; rw [Nat.card_Icc]; omega
    exact (by exact_mod_cast raw : (I.card:ℝ)≤⌊2*A⌋₊).trans labels
  let E (j : ℕ) := |signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) I (c j) (u j) (v j)-
      Real.sqrt (∫ y,‖T j (fun x => packetStep x y)‖^2)/Real.sqrt (W j)|
  let f := X^((-40:ℝ)/100)
  have fp : 0<f := Real.rpow_pos_of_pos xp _
  have lift := heights J (fun j => E j*f) (fun j hj => (packets j hj).2.1)
  have each (j) (hj : j∈J) : E j*f≤C*X^((-47:ℝ)/100) := by
    obtain ⟨wl,wh,d1,dx,ss,extra⟩ := packets j hj
    have h := row N (s j) (W j) (D j) even big wl wh d1 dx ss extra I (c j) (a j) (u j) (v j) (by
      intro n hn; obtain ⟨ap,an,_,hu,hv⟩ := items j hj n hn
      exact ⟨ap,(show (a j n:ℝ)≤⌊2*A⌋₊ by exact_mod_cast an.trans (mem_Icc.mp hn).2).trans labels,hu,hv⟩)
    have count : (∑ n∈I,‖c j n‖)≤X^((1:ℝ)/100) := calc
      _ ≤ ∑ _n∈I,(1:ℝ) := sum_le_sum (fun n hn => (items j hj n hn).2.2.1)
      _ ≤ _ := by simpa using num
    have step := h.trans (mul_le_mul_of_nonneg_right count (by positivity))
    refine (mul_le_mul_of_nonneg_right step fp.le).trans_eq ?_
    dsimp only [f]; rw [mul_left_comm,mul_assoc,←Real.rpow_add xp,←Real.rpow_add xp]; norm_num
  have total := lift each
  rw [←sum_mul] at total
  change (∑ j∈J,E j)≤_
  apply le_of_mul_le_mul_right (a:=f) _ fp
  refine total.trans_eq ?_
  change C*X^((-46:ℝ)/100)=C*X^((-6:ℝ)/100)*X^((-40:ℝ)/100)
  rw [mul_assoc,←Real.rpow_add xp]; norm_num

#print axioms mixed_packet_variances

end HypothesisS
