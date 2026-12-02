module
public import CofactorVariance

/-! Coprime cofactor pairs in the squared, tested critical packet. -/
public section
open Finset ArithmeticFunction MeasureTheory Filter
open scoped ArithmeticFunction.Moebius ComplexConjugate Classical
namespace HypothesisS

/-- Ordered coprime pairs of cofactors in a tested packet. -/
@[expose] noncomputable def coprimePairForm (B : ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ t ∈ Icc 1 B, ∑ s ∈ (Icc 1 B).filter (fun s => t.Coprime s), a t * conj (a s)


/-- The quadratic packet tested against a weight on the gcd of its two cofactors. -/
@[expose] noncomputable def gcdPairForm (B : ℕ) (a : ℕ → ℂ) (β : ArithmeticFunction ℂ) : ℂ :=
  ∑ t ∈ Icc 1 B, ∑ s ∈ Icc 1 B, β (t.gcd s)*(a t*conj (a s))

private lemma gcd_divisors {B t s : ℕ} (ht : t ∈ Icc 1 B) (hs : s ∈ Icc 1 B) :
    (Icc 1 B).filter (fun d => d∣t ∧ d∣s) = (t.gcd s).divisors := by
  have kp : 0<t.gcd s := Nat.gcd_pos_of_pos_left s (mem_Icc.mp ht).1
  ext d
  rw [mem_filter,mem_Icc,Nat.mem_divisors,and_iff_left kp.ne']
  refine ⟨fun h => Nat.dvd_gcd h.2.1 h.2.2,fun h => ?_⟩
  have ds := h.trans (Nat.gcd_dvd_right t s)
  exact ⟨⟨Nat.pos_of_dvd_of_pos ds (mem_Icc.mp hs).1, (Nat.le_of_dvd (mem_Icc.mp hs).1 ds).trans (mem_Icc.mp hs).2⟩,
    h.trans (Nat.gcd_dvd_left t s),ds⟩

private lemma mobius_pair_form (B : ℕ) (a : ℕ → ℂ) (β : ArithmeticFunction ℂ) :
    let S := Icc 1 B
    let H (d : ℕ) := ∑ t ∈ S.filter (fun t => d∣t), a t
    let b := (μ : ArithmeticFunction ℂ)*β
    gcdPairForm B a β = ∑ d ∈ S, b d*(H d * conj (H d)) := by
  intro S H b
  have factor (d : ℕ) : b d*(H d*conj (H d)) =
      ∑ t ∈ S, ∑ s ∈ S, (if d∣t ∧ d∣s then b d else 0)*(a t*conj (a s)) := by
    rw [mul_comm (H d) (conj (H d))]
    dsimp only [H]
    simp only [map_sum, sum_mul, mul_sum, sum_filter]
    apply sum_congr rfl; intro t _
    by_cases dt : d∣t
    · simp only [dt,ite_true,true_and]
      apply sum_congr rfl; intro s _; by_cases ds : d∣s <;> simp [ds,mul_comm]
    · simp [dt]
  simp_rw [factor]
  rw [sum_comm]
  unfold gcdPairForm
  apply sum_congr rfl; intro t ht
  rw [sum_comm]
  apply sum_congr rfl; intro s hs
  rw [←sum_mul,←sum_filter,gcd_divisors ht hs,←coe_zeta_mul_apply]
  dsimp only [b]; rw [←mul_assoc (zeta : ArithmeticFunction ℂ),coe_zeta_mul_coe_moebius,one_mul]

private lemma gcd_form_error {B : ℕ} (bp : 1≤B) (a : ℕ → ℂ) (β : ArithmeticFunction ℂ)
    (cap : ∀ k ∈ Icc 1 B, ‖β k‖ ≤ 1) :
    let S := Icc 1 B
    let H (d : ℕ) := ∑ t ∈ S.filter (fun t => d∣t), a t
    ‖gcdPairForm B a β - β 1*(H 1*conj (H 1))‖ ≤
      ∑ d ∈ Ioc 1 B,(d.divisors.card:ℝ)*‖H d‖^2 := by
  intro S H
  let b := (μ : ArithmeticFunction ℂ)*β
  have wt (d) (hd : d∈S) : ‖b d‖≤d.divisors.card := by
    dsimp only [b]
    rw [mul_apply]; simp only [intCoe_apply]; rw [Nat.sum_divisorsAntidiagonal (fun k l => (μ k:ℂ)*β l)]
    calc
      _ ≤ ∑ k ∈ d.divisors, ‖(μ k:ℂ)*β (d/k)‖ := norm_sum_le ..
      _ ≤ ∑ _k ∈ d.divisors,(1:ℝ) := by
        apply sum_le_sum; intro k hk
        have mu : ‖(μ k:ℂ)‖≤1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=k)
        have into : d/k ∈ S := mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hd).1 (Nat.dvd_of_mem_divisors hk)) (Nat.pos_of_mem_divisors hk),
          (Nat.div_le_self ..).trans (mem_Icc.mp hd).2⟩
        rw [norm_mul]; simpa only [one_mul] using mul_le_mul mu (cap _ into) (norm_nonneg _) zero_le_one
      _ = _ := by simp
  have mem : 1∈S := mem_Icc.mpr ⟨le_rfl,bp⟩
  have erase : S.erase 1 = Ioc 1 B := by ext d; simp only [mem_erase,mem_Icc,mem_Ioc,S]; omega
  let F (d : ℕ) := b d*(H d*conj (H d))
  have exp : gcdPairForm B a β = (∑ d ∈ Ioc 1 B,F d)+β 1*(H 1*conj (H 1)) := by
    rw [mobius_pair_form]; change (∑ d ∈ S,F d)=_
    rw [←sum_erase_add S F mem,erase]; simp [F,b]
  rw [exp,add_sub_cancel_right]
  refine (norm_sum_le ..).trans (sum_le_sum (fun d hd => ?_))
  dsimp only [F]; rw [norm_mul,norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul_of_nonneg_right (wt d (mem_Icc.mpr ⟨(mem_Ioc.mp hd).1.le,(mem_Ioc.mp hd).2⟩)) (by positivity)

private lemma coprime_form_eq (B : ℕ) (a : ℕ → ℂ) : coprimePairForm B a = gcdPairForm B a 1 := by
  unfold coprimePairForm gcdPairForm
  apply sum_congr rfl; intro t _
  rw [sum_filter]; apply sum_congr rfl; intro s _
  by_cases cop : t.Coprime s <;> simp [one_apply,Nat.Coprime] at cop ⊢

/-- The signed amplitudes, before the prime cutoff or test locations are changed. -/
@[expose] noncomputable def testedCofactor {N : ℕ} (Q Z : ℕ) (D W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (g : ℝ → ℂ) (t : ℕ) : ℂ :=
  let slice (z : ZMod N) :=
    ∑ x ∈ (markedTailPairs Q Z D W z).filter (fun x => x.2=t), markedPairWeight D W g x
  ∑ n ∈ I, c n * (slice (u n) - slice (v n))

@[expose] noncomputable def testedDivisor {N : ℕ} (Q Z d : ℕ) (D W : ℝ)
    (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (g : ℝ → ℂ) : ℂ :=
  ∑ n ∈ I,c n*(sharedPrimeTail Q Z d D W (u n) g - sharedPrimeTail Q Z d D W (v n) g)

private lemma tested_divisor_as_slices {N Q Z d : ℕ} {D W : ℝ} (dp : 0≤D) (wp : 0<W)
    (large : ⌊2*W⌋₊≤Q^2) (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N)
    (g : ℝ → ℂ) (right : ∀ x,2≤x → g x=0) :
    testedDivisor Q Z d D W I c u v g =
      ∑ t ∈ (Icc 1 ⌊2*W⌋₊).filter (fun t => d∣t), testedCofactor Q Z D W I c u v g t := by
  let S := (Icc 1 ⌊2*W⌋₊).filter (fun t => d∣t)
  let E (z : ZMod N) := markedTailPairs Q Z D W z
  let w := markedPairWeight D W g
  have row (z : ZMod N) : sharedPrimeTail Q Z d D W z g =
      ∑ t ∈ S, ∑ x ∈ (E z).filter (fun x => x.2=t), w x := by
    let A := (E z).filter (fun x => d∣x.2)
    have into (x) (hx : x∈A) : x.2∈S := by
      obtain ⟨h,dv⟩ := mem_filter.mp hx
      obtain ⟨_,pr,tp,_,_,cap⟩ := marked_pair_properties dp large x h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨tp,(Nat.le_mul_of_pos_left _ pr.pos).trans cap⟩,dv⟩
    rw [shared_as_pairs _ _ _ _ _ _ _ wp right]
    change (∑ x ∈ A,w x)=_
    rw [←sum_fiberwise_of_maps_to into w]
    apply sum_congr rfl; intro t ht
    congr 1; ext x
    simp only [A,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ (mem_filter.mp ht).2⟩,h.2⟩⟩
  unfold testedDivisor testedCofactor
  rw [sum_comm (s:=(Icc ..).filter _) (t:=I)]
  apply sum_congr rfl; intro n _
  rw [row,row,←sum_sub_distrib,mul_sum]

private lemma shared_physical_bound {N Q Z d : ℕ} [NeZero N] {D W : ℝ}
    (dp : 0≤D) (wp : 0<W) (dd : 0<d) (nq : N≤Q) (large : ⌊2*W⌋₊≤Q^2)
    (z : ZMod N) (unit : IsUnit z) (g : ℝ → ℂ) (test : packetEnergyTest g) :
    ‖sharedPrimeTail Q Z d D W z g‖ ≤ 8*D*Real.log ⌊2*W⌋₊*W/((N:ℝ)*d) := by
  obtain ⟨h,hh,prim,_,right,energy⟩ := test
  let B := ⌊2*W⌋₊
  let E := (markedTailPairs Q Z D W z).filter (fun x => d∣x.2)
  let M := 2*D*Real.log B
  have mp : 0≤M := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  rw [shared_as_pairs _ _ _ _ _ _ _ wp right]
  by_cases ne : E.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨pr,_,tp,_,_,cap⟩ := marked_pair_properties dp large x (mem_filter.mp hx).1
    have db : N*d ≤ B := (Nat.mul_le_mul (nq.trans pr.le) (Nat.le_of_dvd tp (mem_filter.mp hx).2)).trans cap
    have nz : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have dr : 0<(d:ℝ) := by exact_mod_cast dd
    have one : (1:ℝ)≤B/((N:ℝ)*d) := (one_le_div (mul_pos nz dr)).mpr (by exact_mod_cast db)
    have count := power_row_card z unit dp dd large E (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2)
    have bb : (B:ℝ)≤2*W := Nat.floor_le (by positivity)
    calc
      _ ≤ ∑ x ∈ E, ‖markedPairWeight D W g x‖ := norm_sum_le ..
      _ ≤ ∑ _x ∈ E,M := sum_le_sum (fun _ hx => marked_pair_weight_bound g h hh prim right energy wp dp (mem_filter.mp hx).1)
      _ = (E.card:ℝ)*M := by simp [nsmul_eq_mul]
      _ ≤ (2*((B:ℝ)/(N*d)))*M := mul_le_mul_of_nonneg_right (by change (E.card:ℝ)≤(B:ℝ)/(N*d)+1 at count; linarith only [count,one]) mp
      _ ≤ (2*((2*W)/(N*d)))*M := by gcongr
      _ = _ := by dsimp only [M,B]; ring
  · change ‖∑ x ∈ E, _‖ ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) wp.le) (by positivity)


private lemma divisor_harmonic_square (B : ℕ) :
    (∑ d ∈ Icc 1 B,(d.divisors.card:ℝ)*(d:ℝ)⁻¹) ≤ (1+Real.log B)^2 := by
  let S := Icc 1 B
  have indices (d) (hd : d∈S) : S.filter (fun k => k∣d) = d.divisors := by
    ext k; rw [mem_filter,Nat.mem_divisors,and_iff_left (Nat.ne_of_gt (mem_Icc.mp hd).1)]
    exact ⟨And.right, fun dv => ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv (mem_Icc.mp hd).1,
      (Nat.le_of_dvd (mem_Icc.mp hd).1 dv).trans (mem_Icc.mp hd).2⟩,dv⟩⟩
  have harm := harmonic_le_one_add_log B
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at harm
  calc
    _ = ∑ d ∈ S, ∑ k ∈ S, if k∣d then (d:ℝ)⁻¹ else 0 := by
      apply sum_congr rfl; intro d hd
      rw [←sum_filter,indices d hd]; simp [nsmul_eq_mul]
    _ = ∑ k ∈ S, ∑ d ∈ S.filter (fun d => k∣d), 1/(d:ℝ) := by
      rw [sum_comm]; simp only [sum_filter,one_div]
    _ ≤ ∑ k ∈ S, (1+Real.log B)*(k:ℝ)⁻¹ := by
      apply sum_le_sum; intro k hk
      simpa only [one_mul,div_eq_mul_inv] using
        (multiple_mass_bound B k (mem_Icc.mp hk).1 (fun d => 1/(d:ℝ)) (K:=1) zero_le_one (by intros; rfl))
    _ ≤ _ := by rw [←mul_sum,sq]; exact mul_le_mul_of_nonneg_left harm (by linarith [Real.log_natCast_nonneg B])

private lemma divisor_square_budget {B T : ℕ} (tp : 0<T) (H : ℕ → ℂ)
    {U V : ℝ} (up : 0≤U) (vp : 0≤V)
    (short : ∀ d∈Ioc 1 B, d≤T → ‖H d‖≤U)
    (absBound : ∀ d∈Ioc 1 B, ‖H d‖≤V/d) :
    (∑ d∈Ioc 1 B,(d.divisors.card:ℝ)*‖H d‖^2) ≤ (U*V+V^2/T)*(1+Real.log B)^2 := by
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  have each (d) (hd : d∈Ioc 1 B) : ‖H d‖^2 ≤ (U*V+V^2/T)*(d:ℝ)⁻¹ := by
    have dr : 0<(d:ℝ) := by exact_mod_cast (zero_lt_one.trans (mem_Ioc.mp hd).1)
    rw [sq,add_mul]
    by_cases dt : d≤T
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (mul_le_mul (short d hd dt) (absBound d hd) (norm_nonneg _) up).trans_eq (by ring)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have rel : V/d ≤ V/T := div_le_div_of_nonneg_left vp tr (by exact_mod_cast (le_of_not_ge dt))
      exact (mul_le_mul ((absBound d hd).trans rel) (absBound d hd) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ d ∈ Ioc 1 B, (U*V+V^2/T)*((d.divisors.card:ℝ)*(d:ℝ)⁻¹) := by
      apply sum_le_sum; intro d hd
      exact (mul_le_mul_of_nonneg_left (each d hd) (Nat.cast_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans (divisor_harmonic_square B)
      intro d hd; exact mem_Icc.mpr ⟨(mem_Ioc.mp hd).1.le,(mem_Ioc.mp hd).2⟩

/-- Total squared mass of the tested signed divisor rows with d > 1,
including the original, possibly nonintegral Möbius cutoff. -/
theorem critical_divisor_square_energy :
    ∃ K : ℝ, 0<K ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤r →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ), (∑ n∈I, ‖c n‖) ≤ r →
    ∀ u v : ℕ → ZMod N, (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n)) →
    ∀ g : ℝ → ℂ, packetEnergyTest g →
    (∑ d ∈ Ioc 1 ⌊2*W⌋₊, (d.divisors.card:ℝ)*‖testedDivisor Q Z d D W I c u v g‖^2)/W ≤ K/r^90 := by
  obtain ⟨C,cp,rows⟩ := critical_shared_prime_at_height
  let A : ℝ := 16*200201
  refine ⟨(C*A+2*A^2)*200201^2,by dsimp [A]; positivity,?_⟩
  intro N inst D W X r Q Z even x2 wl wh d1 dx I c weights u v units g test
  obtain ⟨h,hh,prim,left,right,energy⟩ := test
  have test : packetEnergyTest g := ⟨h,hh,prim,left,right,energy⟩
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have scale : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have w1 : 1≤W := (one_le_pow₀ x1 (n:=1999)).trans wl
  have wp : 0<W := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have r1 : 1≤r := Real.one_le_rpow x1 (by norm_num)
  have rx : r^100=X := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
  have sqr := Real.sqrt_pos.mpr wp
  have nq : N≤Q := Nat.le_floor (by
    rw [←scale]; have := pow_le_pow_right₀ x1 (by decide : 1000≤1002); linarith only [this,pow_pos xp 1002])
  let B := ⌊2*W⌋₊
  have large := critical_tail_cutoff x2 wp wh
  have bp : 1≤B := Nat.le_floor (by push_cast; linarith)
  have bcap : (B:ℝ)≤X^2002 := (Nat.floor_le (by positivity : 0≤2*W)).trans
    ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring))
  have lb := Real.log_le_log (by exact_mod_cast bp : 0<(B:ℝ)) bcap
  rw [Real.log_pow] at lb
  have lr := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/100)
  change Real.log X ≤ r/(1/100) at lr
  have logs : 1+Real.log B ≤ 200201*r := by push_cast at lb; linarith only [lr,lb,r1]
  let T := ⌊r^198⌋₊
  have tp : 0<T := Nat.floor_pos.mpr (one_le_pow₀ r1)
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  have tc : (T:ℝ)≤r^198 := Nat.floor_le (by positivity)
  have rt : r^198≤2*(T:ℝ) := by
    have a : (1:ℝ)≤T := by exact_mod_cast tp
    have b := Nat.lt_floor_add_one (r^198)
    change r^198 < (T:ℝ)+1 at b; linarith only [a,b]
  let H (d : ℕ) := testedDivisor Q Z d D W I c u v g
  let R (d : ℕ) (z : ZMod N) := sharedPrimeTail Q Z d D W z g
  let U := C*r^3*X^999
  let V := A*r^3*W/N
  have ap : 0<A := by norm_num [A]
  have sum_bound (d : ℕ) (E : ℝ) (ep : 0≤E)
      (cap : ∀ n∈I, ‖R d (u n)-R d (v n)‖ ≤ E) : ‖H d‖ ≤ r*E := calc
    _ ≤ ∑ n ∈ I, ‖c n*(R d (u n)-R d (v n))‖ := norm_sum_le ..
    _ ≤ ∑ n ∈ I, ‖c n‖*E := sum_le_sum (fun n hn => by rw [norm_mul]; gcongr; exact cap n hn)
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right weights ep
  have short (d) (hd : d∈Ioc 1 B) (dt : d≤T) : ‖H d‖≤U := by
    have dc : (d:ℝ)≤X^((198:ℝ)/100) := calc
      _ ≤ r^198 := (show (d:ℝ)≤T by exact_mod_cast dt).trans tc
      _ = _ := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
    have ex : X^((2:ℝ)/100)=r^2 := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
    refine (sum_bound d (C*r^2*X^999) (by positivity) (fun n hn => ?_)).trans_eq (by dsimp only [U]; ring)
    have bnd := rows N d W D even x2 wl wh d1 dx (mem_Ioc.mp hd).1 dc
      (u n) (v n) (units n hn).1 (units n hn).2 g h hh prim left right energy
    rw [ex] at bnd
    exact (div_le_div_iff_of_pos_right sqr).mp (by simpa only [←mul_div_assoc,mul_assoc] using bnd)
  have absBound (d) (hd : d∈Ioc 1 B) : ‖H d‖ ≤ V/d := by
    have dd : 0<d := by have := (mem_Ioc.mp hd).1; omega
    have E : 0≤16*D*Real.log B*W/((N:ℝ)*d) := by have := Real.log_natCast_nonneg B; positivity
    have row (z : ZMod N) (hz : IsUnit z) := shared_physical_bound (Z:=Z) (by linarith : 0≤D) wp dd nq large z hz g test
    have pair (n) (hn : n∈I) := (norm_sub_le (R d (u n)) (R d (v n))).trans
      (add_le_add (row _ (units n hn).1) (row _ (units n hn).2))
    refine (sum_bound d _ E (fun n hn => (pair n hn).trans_eq (by dsimp only [B]; ring))).trans ?_
    have prod := mul_le_mul dx (by linarith only [logs] : Real.log B≤200201*r) (Real.log_natCast_nonneg _) rp.le
    calc
      _ = (16*r*W/((N:ℝ)*d))*(D*Real.log B) := by ring
      _ ≤ (16*r*W/((N:ℝ)*d))*(r*(200201*r)) := mul_le_mul_of_nonneg_left prod (by positivity)
      _ = _ := by dsimp only [V,A]; ring
  have bud := divisor_square_budget tp (B:=B) H (by dsimp [U]; positivity)
    (by dsimp only [V]; positivity) short absBound
  have height : W/(N:ℝ)^2 ≤ X := (div_le_iff₀ (sq_pos_of_pos np)).mpr (by
    rw [←scale]; exact wh.trans_eq (by ring))
  have inv : 1/(T:ℝ) ≤ 2/r^198 := (div_le_div_iff₀ tr (pow_pos rp _)).mpr (by linarith only [rt])
  have hi : V^2/T/W ≤ 2*A^2/r^92 := calc
    _ = (A*r^3)^2*(W/(N:ℝ)^2)*(1/T) := by dsimp only [V]; field_simp
    _ ≤ (A*r^3)^2*X*(2/r^198) := by gcongr
    _ = _ := by rw [←rx]; field_simp
  have lo : U*V/W ≤ C*A/r^92 := calc
    _ = C*A*(r^6/X) := by dsimp only [U,V]; rw [←scale]; field_simp
    _ ≤ C*A*(1/r^92) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ xp (pow_pos rp _)).mpr
      rw [←pow_add,one_mul,←rx]; exact pow_le_pow_right₀ r1 (by decide : 6+92≤100)
    _ = _ := by ring
  have lb0 : 0≤1+Real.log B := by linarith [Real.log_natCast_nonneg B]
  change (∑ d ∈ Ioc 1 B, (d.divisors.card:ℝ)*‖H d‖^2)/W ≤ _
  refine (div_le_div_of_nonneg_right bud wp.le).trans ?_
  calc
    _ = (U*V/W+V^2/T/W)*(1+Real.log B)^2 := by ring
    _ ≤ (C*A/r^92+2*A^2/r^92)*(200201*r)^2 := mul_le_mul (add_le_add lo hi)
      (pow_le_pow_left₀ lb0 logs 2) (sq_nonneg _) (by positivity)
    _ = _ := by field_simp

#print axioms critical_divisor_square_energy

private lemma divisor_one_packet {N : ℕ} (Q Z : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (u v : ℕ → ZMod N) (g : ℝ → ℂ) :
    testedDivisor Q Z 1 D W I c u v g =
      ∑ n ∈ I, c n*(signedMarkedBand Q ⌊2*W⌋₊ Z D W (u n) g-
        signedMarkedBand Q ⌊2*W⌋₊ Z D W (v n) g) := by
  simp [testedDivisor,sharedPrimeTail,signedMarkedBand]

/-- A bounded gcd weight acts like its value at one on the squared original packet,
uniformly on the energy ball, with no change of Möbius cutoff or physical test. -/
theorem critical_tested_gcd_form :
    ∃ K : ℝ, 0<K ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤r →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ), (∑ n∈I, ‖c n‖) ≤ r →
    ∀ u v : ℕ → ZMod N, (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n)) →
    ∀ g : ℝ → ℂ, packetEnergyTest g → ∀ β : ArithmeticFunction ℂ, (∀ k∈Icc 1 B, ‖β k‖≤1) →
    let a := testedCofactor Q Z D W I c u v g
    let S := ∑ n ∈ I, c n*(signedMarkedBand Q B Z D W (u n) g - signedMarkedBand Q B Z D W (v n) g)
    ‖gcdPairForm B a β - β 1*(S*conj S)‖/W ≤ K/r^90 := by
  obtain ⟨K,kp,squares⟩ := critical_divisor_square_energy
  refine ⟨K,kp,?_⟩
  intro N inst D W X r Q Z B even x2 wl wh d1 dx I c weights u v units g test β cap a S
  have xp : 0<X := by linarith
  have w1 : 1≤W := (one_le_pow₀ (by linarith : 1≤X) (n:=1999)).trans wl
  have wp : 0<W := by linarith
  have bp : 1≤B := Nat.le_floor (by push_cast; linarith)
  have raw := gcd_form_error bp a β cap
  let H (d : ℕ) := testedDivisor Q Z d D W I c u v g
  have eq (d : ℕ) : (∑ t ∈ (Icc 1 B).filter (fun t => d∣t), a t) = H d :=
    (tested_divisor_as_slices (by linarith : 0≤D) wp (critical_tail_cutoff x2 wp wh) I c u v g
      test.choose_spec.2.2.2.1).symm
  change ‖gcdPairForm B a β-β 1*((∑ t ∈ (Icc 1 B).filter (fun t => 1∣t),a t)*
    conj (∑ t ∈ (Icc 1 B).filter (fun t => 1∣t),a t))‖ ≤ _ at raw
  simp_rw [eq] at raw
  have full : H 1=S := divisor_one_packet ..
  rw [full] at raw
  exact (div_le_div_of_nonneg_right raw wp.le).trans (squares N D W even x2 wl wh d1 dx I c weights u v units g test)

#print axioms critical_tested_gcd_form

/-- Supremum of the square root of the magnitude of the primitive ordered-pair form. -/
@[expose] noncomputable def coprimePacketNorm {N : ℕ} (Q Z : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (u v : ℕ → ZMod N) : ℝ :=
  sSup {y : ℝ | ∃ g, packetEnergyTest g ∧
    y=Real.sqrt (‖coprimePairForm ⌊2*W⌋₊ (testedCofactor Q Z D W I c u v g)‖/W)}

private lemma sqrt_distance {x y e : ℝ} (xp : 0≤x) (yp : 0≤y) (ep : 0≤e) (err : |x^2-y^2|≤e^2) :
    |x-y|≤e := by
  apply le_of_sq_le_sq _ ep
  rw [sq_abs]
  obtain ⟨lo,hi⟩ := abs_le.mp err
  rcases le_total x y with h|h
  · nlinarith only [lo,mul_nonneg xp (sub_nonneg.mpr h)]
  · nlinarith only [hi,mul_nonneg yp (sub_nonneg.mpr h)]

private lemma test_sup_distance (F G : (ℝ → ℂ) → ℝ) {e M : ℝ}
    (err : ∀ g, packetEnergyTest g → |F g-G g|≤e) (bound : ∀ g, packetEnergyTest g → F g≤M) :
    |sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=F g} -
     sSup {y : ℝ | ∃ g, packetEnergyTest g ∧ y=G g}| ≤ e := by
  let S (f : (ℝ → ℂ) → ℝ) := {y : ℝ | ∃ g, packetEnergyTest g ∧ y=f g}
  have zeroTest : packetEnergyTest 0 := ⟨0,MemLp.zero,by simp,by simp,by simp,by simp⟩
  have ne (f) : (S f).Nonempty := ⟨_,0,zeroTest,rfl⟩
  have fb : BddAbove (S F) := ⟨M,by rintro _ ⟨g,hg,rfl⟩; exact bound g hg⟩
  have gb : BddAbove (S G) := ⟨M+e,by rintro _ ⟨g,hg,rfl⟩; linarith only [(abs_le.mp (err g hg)).1,bound g hg]⟩
  have high : sSup (S F) ≤ sSup (S G)+e := by
    apply csSup_le (ne _); rintro _ ⟨g,hg,rfl⟩
    linarith only [(abs_le.mp (err g hg)).2,le_csSup gb (show G g∈S G from ⟨g,hg,rfl⟩)]
  have low : sSup (S G) ≤ sSup (S F)+e := by
    apply csSup_le (ne _); rintro _ ⟨g,hg,rfl⟩
    linarith only [(abs_le.mp (err g hg)).1,le_csSup fb (show F g∈S F from ⟨g,hg,rfl⟩)]
  change |sSup (S F)-sSup (S G)|≤e; apply abs_le.mpr; constructor <;> linarith

private lemma critical_coprime_norm :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤r →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ), (∑ n∈I, ‖c n‖) ≤ r →
    ∀ u v : ℕ → ZMod N, (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n)) →
    |signedPacketNorm Q B Z D W I c u v - coprimePacketNorm Q Z D W I c u v| ≤ C/r^45 := by
  obtain ⟨K,kp,tests⟩ := critical_tested_gcd_form
  refine ⟨Real.sqrt K,Real.sqrt_pos.mpr kp,?_⟩
  intro N inst D W X r Q Z B even x2 wl wh d1 dx I c weights u v units
  have xp : 0<X := by linarith
  have wp := (pow_pos xp 1999).trans_le wl
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  let F (g : ℝ → ℂ) := ∑ n ∈ I, c n*(signedMarkedBand Q B Z D W (u n) g - signedMarkedBand Q B Z D W (v n) g)
  let P (g : ℝ → ℂ) := coprimePairForm B (testedCofactor Q Z D W I c u v g)
  let M (z : ZMod N) := ((markedTailPairs Q Z D W z).card:ℝ)*(2*D*Real.log B)
  apply test_sup_distance (fun g => ‖F g‖/Real.sqrt W) (fun g => Real.sqrt (‖P g‖/W)) (M:=(∑ n∈I, ‖c n‖*(M (u n)+M (v n)))/Real.sqrt W)
  · intro g hg
    have raw := tests N D W even x2 wl wh d1 dx I c weights u v units g hg 1
      (by intro k _; rw [one_apply]; split_ifs <;> simp)
    change ‖gcdPairForm B _ 1 - (1 : ArithmeticFunction ℂ) 1*(F g*conj (F g))‖/W ≤ _ at raw
    rw [one_one,one_mul,←coprime_form_eq] at raw
    have close := (div_le_div_of_nonneg_right (abs_norm_sub_norm_le (P g) (F g*conj (F g))) wp.le).trans raw
    rw [norm_mul,Complex.norm_conj,←sq] at close
    apply sqrt_distance (by positivity) (by positivity) (by positivity)
    rw [div_pow,Real.sq_sqrt wp.le,Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt kp.le,
      ←pow_mul,show 45*2=90 by decide,←sub_div,abs_div,abs_of_pos wp,abs_sub_comm]
    exact close
  · intro g hg
    obtain ⟨h,hh,prim,_,right,energy⟩ := hg
    have mass (z : ZMod N) : ‖signedMarkedBand Q B Z D W z g‖≤M z := by
      rw [signed_tail_as_pairs Q Z D W z g wp right]
      refine (norm_sum_le ..).trans ((sum_le_sum (fun _ hx => marked_pair_weight_bound g h hh prim right energy wp
        (by linarith : 0≤D) hx)).trans_eq ?_)
      simp [M,B,nsmul_eq_mul]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    refine (norm_sum_le ..).trans (sum_le_sum ?_)
    intro n _; rw [norm_mul]; exact mul_le_mul_of_nonneg_left
      ((norm_sub_le ..).trans (add_le_add (mass (u n)) (mass (v n)))) (norm_nonneg _)

/-- Across all critical heights at every sufficiently large even modulus, the original
mixed norms may be computed using only ordered pairs with coprime cofactors. -/
theorem mixed_coprime_packet_norms :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ)
      (u v : ℕ → ℕ → ZMod N),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤X^((1:ℝ)/100) ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n)) →
    (∑ j∈J, |signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      coprimePacketNorm Q Z (D j) (W j) (I j) (c j) (u j) (v j)|) ≤ C*X^((-44:ℝ)/100) := by
  obtain ⟨K,kp,bound⟩ := critical_coprime_norm
  refine ⟨1000001*K,by positivity,?_⟩
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have top := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/1000)).comp nt
  filter_upwards [top.eventually_ge_atTop 2, mixed_labels_fit_power ((1:ℝ)/100000) (by norm_num),
    (Real.tendsto_log_atTop.comp nt).eventually_ge_atTop 1] with N x2 labels l1
  intro inst X Q Z Y W even J D I c u v data inputs
  change 2≤X at x2
  change 1≤Real.log N at l1
  let r := X^((1:ℝ)/100)
  have xp : 0<X := by linarith
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have r1 : 1≤r := Real.one_le_rpow (by linarith) (by norm_num)
  have yc : (Y:ℝ) ≤ r := by
    have f : (Y:ℝ) ≤ 2*((Real.log N)^2*(Real.log (Real.log N))^4) := Nat.floor_le (by positivity)
    dsimp only [r,X]; rw [←Real.rpow_mul np.le]; norm_num
    refine f.trans (le_trans ?_ labels)
    nlinarith only [mul_nonneg (sq_nonneg (Real.log N)) (pow_nonneg (sq_nonneg (Real.log (Real.log N))) 2)]
  have ct := critical_height_count N l1 J (fun j h => (data j h).2.1)
  have lg : Real.log X=Real.log N/1000 := by dsimp only [X]; rw [Real.log_rpow np]; ring
  have cost := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/100)
  change Real.log X ≤ r/(1/100) at cost
  have jc : (J.card:ℝ) ≤ 1000001*r := by linarith only [ct,lg,cost,r1]
  calc
    _ ≤ ∑ _j ∈ J,K/r^45 := by
      apply sum_le_sum; intro j hj
      obtain ⟨wl,wh,d1,dx,sub⟩ := data j hj
      apply bound N (D j) (W j) even x2 wl wh d1 dx (I j) (c j) _ (u j) (v j)
        (fun n hn => (inputs j hj n hn).2)
      have cnt := card_le_card sub
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at cnt
      calc
        _ ≤ ∑ _n ∈ I j,(1:ℝ) := sum_le_sum (fun n hn => (inputs j hj n hn).1)
        _ = ((I j).card:ℝ) := by simp
        _ ≤ _ := (show ((I j).card:ℝ) ≤ Y by exact_mod_cast cnt).trans yc
    _ = (J.card:ℝ)*(K/r^45) := by simp [nsmul_eq_mul]
    _ ≤ (1000001*r)*(K/r^45) := mul_le_mul_of_nonneg_right jc (by positivity)
    _ = 1000001*K*(1/r^44) := by field_simp
    _ = _ := by
      dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le,one_div,←Real.rpow_neg xp.le]; norm_num

#print axioms mixed_coprime_packet_norms

end HypothesisS
