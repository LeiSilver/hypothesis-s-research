module
public import CoprimePacket

/-! Uniform cancellation when the right cofactor chooses the divisibility conditions
on the left side of the critical prime-pair form. -/
public section
open Finset ArithmeticFunction Filter MeasureTheory
open scoped ArithmeticFunction.Moebius ComplexConjugate Classical
namespace HypothesisS

private lemma conditional_row_size :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤r →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b : ℕ → ℕ),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n) ∧ (b n).Prime) →
    ∀ g, packetEnergyTest g →
    let a := baseFilteredCofactor Q Z D W I c u v b g
    ((∑ t∈Icc 1 B,‖a t‖)≤C*r^3*W/N) ∧
      ∀ d : ℕ, 1<d → ‖divisorSlice B d a‖≤C*(N:ℝ)/r^95 := by
  obtain ⟨K,kp,short⟩ := critical_shared_prime_at_height
  let L : ℝ := 200201
  let C := 2*(K+16*L)
  have lp : 0<L := by norm_num [L]
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro N inst D W X r Q Z B even x2 wl wh d1 dx I c u v b coeff data g test a
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have r1 : 1≤r := Real.one_le_rpow x1 (by norm_num)
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have nn : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast np.le]; norm_num
  have rx : r^100=X := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
  have wp := (pow_pos xp _).trans_le wl
  have dp : 0≤D := by linarith
  have large := critical_tail_cutoff x2 wp wh
  have nq : N≤Q := Nat.le_floor (by
    rw [←nn]; linarith only [pow_le_pow_right₀ x1 (by decide : 1000≤1002),pow_nonneg xp.le 1002])
  have bp : 1≤B := Nat.le_floor (by push_cast; linarith only [wl,one_le_pow₀ x1 (n:=1999)])
  have bc : (B:ℝ)≤X^2002 := (Nat.floor_le (by positivity : 0≤2*W)).trans
    ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring))
  have logs : Real.log B ≤ L*r := by
    have z := Real.log_le_log (by exact_mod_cast bp : 0<(B:ℝ)) bc
    rw [Real.log_pow] at z
    have lr := Real.log_le_rpow_div xp.le (by norm_num : 0<(1:ℝ)/100)
    change Real.log X ≤ r/(1/100) at lr
    dsimp only [L]; push_cast at z; linarith only [lr,z,rp]
  have dl : D*Real.log B≤L*r^2 := (mul_le_mul dx logs (Real.log_natCast_nonneg _) rp.le).trans_eq (by ring)
  let E (z : ZMod N) := markedTailPairs Q Z D W z
  let w := markedPairWeight D W g
  let V := 8*L*r^2*W/N
  have vp : 0≤V := by dsimp only [V]; positivity
  have mass (z : ZMod N) (hz : IsUnit z) (d : ℕ) (dd : 0<d) :
      (∑ x∈(E z).filter (fun x => d∣x.2),‖w x‖) ≤ V/d := by
    refine (shared_physical_mass dp wp dd nq large z hz g test).trans ?_
    calc
      _ = (8*W/((N:ℝ)*d))*(D*Real.log B) := by ring
      _ ≤ (8*W/((N:ℝ)*d))*(L*r^2) := mul_le_mul_of_nonneg_left dl (by positivity)
      _ = _ := by dsimp only [V]; ring
  let A n := testedCofactor Q Z D W {n} (fun _ => 1) u v g
  let T := Icc 1 B
  let G n t := if b n∣t then 0 else A n t
  have agg t : a t=∑ n∈I,c n*G n t := rfl
  have fiber (z : ZMod N) : (∑ t∈T,∑ x∈(E z).filter (fun x => x.2=t), ‖w x‖) = ∑ x∈E z, ‖w x‖ := by
    apply sum_fiberwise_of_maps_to; intro x hx
    obtain ⟨_,p,t,_,_,cap⟩ := marked_pair_properties dp large x hx
    exact mem_Icc.mpr ⟨t,(Nat.le_mul_of_pos_left _ p.pos).trans cap⟩
  have total (z : ZMod N) (hz : IsUnit z) : (∑ x∈E z,‖w x‖)≤V := by simpa using mass z hz 1 one_pos
  constructor
  · have am (n) (hn : n∈I) : (∑ t∈T, ‖G n t‖)≤2*V := by
      calc
        _ ≤ ∑ t∈T, ((∑ x∈(E (u n)).filter (fun x => x.2=t), ‖w x‖) +
                    (∑ x∈(E (v n)).filter (fun x => x.2=t), ‖w x‖)) := by
          apply sum_le_sum; intro t _
          by_cases dv : b n∣t
          · simp only [G,dv,ite_true,norm_zero]; positivity
          · simp only [G,dv,ite_false,A,testedCofactor,sum_singleton,one_mul]
            exact (norm_sub_le ..).trans (add_le_add (norm_sum_le ..) (norm_sum_le ..))
        _ ≤ _ := by rw [sum_add_distrib,fiber,fiber]; linarith only [total _ (data n hn).1,total _ (data n hn).2.1]
    simp_rw [agg]
    calc
      _ ≤ ∑ t∈T,∑ n∈I, ‖c n‖*‖G n t‖ := sum_le_sum (fun t _ => by simpa only [norm_mul] using norm_sum_le I (fun n => c n*G n t))
      _ ≤ ∑ n∈I, ‖c n‖*(2*V) := by rw [sum_comm]; simp_rw [←mul_sum]; exact sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (am n hn) (norm_nonneg _))
      _ ≤ r*(2*V) := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = (16*L)*(r^3*W/N) := by dsimp only [V]; ring
      _ ≤ C*(r^3*W/N) := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
      _ = _ := by ring
  · obtain ⟨h,hh,prim,left,right,energy⟩ := test
    let R d n := sharedPrimeTail Q Z d D W (u n) g-sharedPrimeTail Q Z d D W (v n) g
    have row (d n) : divisorSlice B d (A n)=R d n := by
      have eq := tested_divisor_as_slices (d:=d) (Z:=Z) dp wp large {n} (fun _ => (1:ℂ)) u v g right
      dsimp only [divisorSlice,B,A,R,Q]; simpa only [testedDivisor,sum_singleton,one_mul] using eq.symm
    let U := (K+16*L)*N/r^96
    have up : 0≤U := by dsimp only [U]; positivity
    have all (n) (hn : n∈I) (d : ℕ) (dd : 1<d) : ‖R d n‖≤U := by
      by_cases sm : (d:ℝ)≤r^198
      · have dc : (d:ℝ)≤X^((198:ℝ)/100) := sm.trans_eq (by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num)
        have ex : X^((2:ℝ)/100)=r^2 := by dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
        have bound := short N d W D even x2 wl wh d1 dx dd dc (u n) (v n) (data n hn).1 (data n hn).2.1 g h hh prim left right energy
        rw [ex] at bound
        have raw : ‖R d n‖≤K*r^2*X^999 := (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr wp)).mp (by simpa only [←mul_div_assoc,mul_assoc] using bound)
        apply raw.trans
        calc
          _ = K*N/r^98 := by rw [←nn,show X^1000=X^999*X by ring,←rx]; field_simp
          _ ≤ K*N/r^96 := div_le_div_of_nonneg_left (by positivity) (pow_pos rp _) (pow_le_pow_right₀ r1 (by decide : 96≤98))
          _ ≤ _ := by dsimp only [U]; gcongr; linarith
      · have dd' : 0<d := by omega
        have single (z : ZMod N) (hz : IsUnit z) : ‖sharedPrimeTail Q Z d D W z g‖≤V/d := by
          rw [shared_as_pairs _ _ _ _ _ _ _ wp right]; exact (norm_sum_le ..).trans (mass z hz d dd')
        have bound := (norm_sub_le (sharedPrimeTail Q Z d D W (u n) g) _).trans
          (add_le_add (single _ (data n hn).1) (single _ (data n hn).2.1))
        have wcap : W≤(N:ℝ)^2*r^100 := by rw [rx,←nn]; exact wh.trans_eq (by ring)
        apply bound.trans; calc
          _ ≤ V/r^198+V/r^198 := by gcongr <;> exact (le_of_not_ge sm)
          _ ≤ (16*L)*N/r^96 := by
            dsimp only [V]; calc
              _ = (16*L*r^2/N/r^198)*W := by ring
              _ ≤ (16*L*r^2/N/r^198)*((N:ℝ)^2*r^100) := mul_le_mul_of_nonneg_left wcap (by positivity)
              _ = _ := by field_simp
          _ ≤ _ := by dsimp only [U]; gcongr; linarith
    intro d dd
    have gcap (n) (hn : n∈I) : ‖divisorSlice B d (G n)‖≤2*U := by
      have pr := (data n hn).2.2
      dsimp only [G]; rw [slice_filtered_prime B d (b n) pr]; split_ifs
      · rw [norm_zero]; positivity
      · rw [row,row]
        have first := all n hn d dd
        have second := all n hn (b n*d) (dd.trans_le (Nat.le_mul_of_pos_left _ pr.pos))
        exact (norm_sub_le ..).trans (by linarith only [first,second])
    have eq : divisorSlice B d a=∑ n∈I,c n*divisorSlice B d (G n) := by
      unfold divisorSlice; simp_rw [agg]; rw [sum_comm]; simp only [mul_sum]
    rw [eq]; calc
      _ ≤ ∑ n∈I,‖c n‖*(2*U) := (norm_sum_le ..).trans (sum_le_sum (fun n hn => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (gcap n hn) (norm_nonneg _)))
      _ ≤ r*(2*U) := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = _ := by dsimp only [C,U]; field_simp

/-- Möbius inversion for a fixed partner, with all weights free on its divisors. -/
private lemma fixed_partner_inversion {B k : ℕ} (kp : 0<k) (a : ℕ → ℂ)
    (β : ArithmeticFunction ℂ) (cap : ∀ d∈k.divisors, ‖β d‖≤1) {U : ℝ} (up : 0≤U)
    (rows : ∀ d : ℕ, 1<d → ‖divisorSlice B d a‖≤U) :
    ‖(∑ t∈Icc 1 B, β (t.gcd k)*a t) - β 1*(∑ t∈Icc 1 B,a t)‖ ≤ (k.divisors.card:ℝ)^2*U := by
  let b := (μ : ArithmeticFunction ℂ)*β
  have wt (d) (hd : d∈k.divisors) : ‖b d‖≤k.divisors.card := by
    dsimp only [b]; rw [mul_apply]; simp only [intCoe_apply]
    rw [Nat.sum_divisorsAntidiagonal (fun x y => (μ x:ℂ)*β y)]
    have sub := Nat.divisors_subset_of_dvd kp.ne' (Nat.dvd_of_mem_divisors hd)
    calc
      _ ≤ ∑ x∈d.divisors, ‖(μ x:ℂ)*β (d/x)‖ := norm_sum_le ..
      _ ≤ ∑ _x∈d.divisors,(1:ℝ) := by
        apply sum_le_sum; intro x hx
        have mu : ‖(μ x:ℂ)‖≤1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n:=x)
        have mem : d/x∈d.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hx),(Nat.pos_of_mem_divisors hd).ne'⟩
        rw [norm_mul]; exact (mul_le_mul mu (cap _ (sub mem)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ ≤ _ := by simp only [sum_const, nsmul_eq_mul,mul_one]; exact_mod_cast card_le_card sub
  have exp : (∑ t∈Icc 1 B, β (t.gcd k)*a t) = ∑ d∈k.divisors,b d*divisorSlice B d a := by
    simp only [divisorSlice,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm (s:=k.divisors)]; apply sum_congr rfl; intro t ht
    have fibers : k.divisors.filter (fun d => d∣t)=(t.gcd k).divisors := by
      ext d; rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
      have gp := Nat.gcd_pos_of_pos_left k (mem_Icc.mp ht).1
      rw [Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hk,_⟩,ht'⟩ => ⟨⟨ht',hk⟩,gp.ne'⟩,fun ⟨⟨ht',hk⟩,_⟩ => ⟨⟨hk,kp.ne'⟩,ht'⟩⟩
    rw [←sum_filter,fibers,←sum_mul,←coe_zeta_mul_apply]
    dsimp only [b]; rw [←mul_assoc (zeta:ArithmeticFunction ℂ),coe_zeta_mul_coe_moebius,one_mul]
  let F d := b d*divisorSlice B d a
  have one := Nat.one_mem_divisors.mpr kp.ne'
  have main : F 1=β 1*(∑ t∈Icc 1 B,a t) := by simp [F,b,divisorSlice]
  rw [exp,←main]; change ‖(∑ d∈k.divisors,F d)-F 1‖≤_
  rw [←sum_erase_add k.divisors F one,add_sub_cancel_right]
  calc
    _ ≤ ∑ d∈k.divisors.erase 1,‖F d‖ := norm_sum_le ..
    _ ≤ ∑ _d∈k.divisors.erase 1,(k.divisors.card:ℝ)*U := by
      apply sum_le_sum; intro d hd
      obtain ⟨ne,mem⟩ := mem_erase.mp hd
      have dp := Nat.pos_of_mem_divisors mem
      dsimp only [F]; rw [norm_mul]; exact mul_le_mul (wt d mem) (rows d (by omega)) (norm_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset 1 k.divisors) :
        ((k.divisors.erase 1).card:ℝ)≤k.divisors.card) (by positivity)).trans_eq (by ring)

lemma partner_divisor_count (A : ℕ) : ∃ L : ℝ, 0<L ∧ ∀ (N k : ℕ) [NeZero N],
    0<k → k≤N^A → (k.divisors.card:ℝ)≤L*((N:ℝ)^((1:ℝ)/1000))^((1:ℝ)/100) := by
  let m := 100000*(A+1)
  obtain ⟨K,bound⟩ := divisor_power_envelope m
  let L := (K:ℝ)+1
  have l1 : 1≤L := by dsimp only [L]; linarith [Nat.cast_nonneg (α:=ℝ) K]
  have mp : 0<m := by dsimp only [m]; positivity
  refine ⟨L,by linarith,?_⟩
  intro N k inst kp size
  let X := (N:ℝ)^((1:ℝ)/1000)
  let r := X^((1:ℝ)/100)
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have xp : 0<X := Real.rpow_pos_of_pos np _
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have rx : r^100000=(N:ℝ) := by
    dsimp only [r,X]; rw [←Real.rpow_mul_natCast xp.le,←Real.rpow_mul np.le]; norm_num
  apply le_of_pow_le_pow_left₀ (n:=m) mp.ne' (mul_nonneg (by linarith : 0≤L) rp.le)
  change _ ≤ (L*r)^m
  rw [mul_pow,show r^m=(N:ℝ)^(A+1) by dsimp only [m]; rw [pow_mul,rx]]
  have kl : (K:ℝ)≤L^m := (by dsimp only [L]; linarith : (K:ℝ)≤L).trans (le_self_pow₀ l1 mp.ne')
  have kn := size.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.le_succ A))
  exact (by exact_mod_cast bound k kp : (k.divisors.card:ℝ)^m≤(K:ℝ)*k).trans
    (mul_le_mul kl (by exact_mod_cast kn) (Nat.cast_nonneg _) (by positivity))

#print axioms partner_divisor_count

/-- A single right record may choose any polynomial-size integer and any bounded
complex function of its gcd with the left cofactor. Uniform before squaring. -/
theorem conditional_cofactor_discrepancy (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤r →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b : ℕ → ℕ),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n) ∧ (b n).Prime) →
    ∀ g, packetEnergyTest g → ∀ k : ℕ, 0<k → k≤N^A →
    ∀ β : ArithmeticFunction ℂ, (∀ d∈k.divisors, ‖β d‖≤1) →
    let a := baseFilteredCofactor Q Z D W I c u v b g
    ‖(∑ t∈Icc 1 B, β (t.gcd k)*a t)-β 1*(∑ t∈Icc 1 B,a t)‖≤C*N/r^93 := by
  obtain ⟨L,lp,divisors⟩ := partner_divisor_count A
  obtain ⟨K,kp,bounds⟩ := conditional_row_size
  refine ⟨L^2*K,by positivity,?_⟩
  intro N inst D W X r Q Z B even x2 wl wh d1 dx I c u v b coeff inputs g test k pos size β cap a
  have rp : 0<r := Real.rpow_pos_of_pos (by linarith : 0<X) _
  have rows := (bounds N D W even x2 wl wh d1 dx I c u v b coeff inputs g test).2
  have e := fixed_partner_inversion (B:=B) pos a β cap (by positivity : 0≤K*N/r^95) rows
  refine e.trans ?_
  calc
    _ ≤ (L*r)^2*(K*N/r^95) := by gcongr; exact divisors N k pos size
    _ = _ := by field_simp

#print axioms conditional_cofactor_discrepancy

/-- Sum over the left cofactors coprime to a prescribed integer. -/
@[expose] noncomputable def partnerSlice (B k : ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ t∈(Icc 1 B).filter (fun t => t.Coprime k), a t

/-- Each right cofactor s chooses its own integer k(s). -/
@[expose] noncomputable def partnerPairForm (B : ℕ) (k : ℕ → ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ s∈Icc 1 B, partnerSlice B (k s) a*conj (a s)

lemma partner_one_weight (B k : ℕ) (a : ℕ → ℂ) :
    (∑ t∈Icc 1 B,(1:ArithmeticFunction ℂ) (t.gcd k)*a t)=partnerSlice B k a := by
  unfold partnerSlice; rw [sum_filter]
  apply sum_congr rfl; intro t _
  by_cases cop : t.Coprime k <;> simp [one_apply,Nat.Coprime] at cop ⊢

#print axioms partner_one_weight

private lemma partner_self (B : ℕ) (a : ℕ → ℂ) : partnerPairForm B id a=coprimePairForm B a := by
  unfold partnerPairForm partnerSlice coprimePairForm
  simp only [sum_mul,sum_filter,ite_mul,zero_mul,id_eq]
  rw [sum_comm]

lemma critical_product_cap {N : ℕ} [NeZero N] {W : ℝ} (wp : 0<W)
    (wh : W≤((N:ℝ)^((1:ℝ)/1000))^2001) (x2 : 2≤(N:ℝ)^((1:ℝ)/1000)) :
    ⌊2*W⌋₊≤N^3 := by
  let X := (N:ℝ)^((1:ℝ)/1000)
  change 2≤X at x2
  change W≤X^2001 at wh
  have xp : 0<X := by linarith
  have nval : X^1000=(N:ℝ) := by dsimp only [X]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg N)]; norm_num
  have cap : (⌊2*W⌋₊:ℝ)≤X^2002 := (Nat.floor_le (by positivity : 0≤2*W)).trans
    ((mul_le_mul x2 wh wp.le xp.le).trans_eq (by ring))
  exact_mod_cast (cap.trans ((pow_le_pow_right₀ (by linarith : 1≤X) (by decide : 2002≤3000)).trans_eq
    (by rw [←nval]; ring : X^3000=(N:ℝ)^3)))

#print axioms critical_product_cap

/-- Absolute errors summed over the right cofactors. For s dividing k(s)
this bounds the signed contribution removed inside each primitive row separately. -/
theorem conditional_primitive_pair_error (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤r →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b k : ℕ → ℕ),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n) ∧ (b n).Prime) →
    (∀ s∈Icc 1 B, 0<k s ∧ k s≤N^A) →
    ∀ g, packetEnergyTest g →
    let a := baseFilteredCofactor Q Z D W I c u v b g
    (∑ s∈Icc 1 B, ‖a s‖*‖partnerSlice B s a-partnerSlice B (k s) a‖)/W≤C/r^90 := by
  obtain ⟨K,kp,rows⟩ := conditional_cofactor_discrepancy (max A 3)
  obtain ⟨L,lp,mass⟩ := conditional_row_size
  refine ⟨2*K*L,by positivity,?_⟩
  intro N inst D W X r Q Z B even x2 wl wh d1 dx I c u v b k coeff data ks g test a
  have np := Nat.pos_of_ne_zero (NeZero.ne N)
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  have xp : 0<X := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have wp := (pow_pos xp _).trans_le wl
  let S := ∑ t∈Icc 1 B, a t
  let M := K*N/r^93
  have mp : 0≤M := by dsimp only [M]; positivity
  have each (s : ℕ) (sp : 0<s) (cap : s≤N^(max A 3)) : ‖partnerSlice B s a-S‖≤M := by
    have e := rows N D W even x2 wl wh d1 dx I c u v b coeff data g test s sp cap (1:ArithmeticFunction ℂ)
      (by intro d _; rw [one_apply]; split_ifs <;> simp)
    change ‖(∑ t∈Icc 1 B,(1:ArithmeticFunction ℂ) (t.gcd s)*a t)-(1:ArithmeticFunction ℂ) 1*S‖≤M at e
    rwa [partner_one_weight,one_one,one_mul] at e
  have cap := critical_product_cap wp wh x2
  have err (s) (hs : s∈Icc 1 B) : ‖partnerSlice B s a-partnerSlice B (k s) a‖≤2*M := by
    have es := each s (mem_Icc.mp hs).1 (((mem_Icc.mp hs).2.trans cap).trans (Nat.pow_le_pow_right np (le_max_right ..)))
    have ek := each (k s) (ks s hs).1 ((ks s hs).2.trans (Nat.pow_le_pow_right np (le_max_left ..)))
    rw [norm_sub_rev] at ek
    exact (norm_sub_le_norm_sub_add_norm_sub _ S _).trans (by linarith)
  have whole := (mass N D W even x2 wl wh d1 dx I c u v b coeff data g test).1
  calc
    _ ≤ (∑ s∈Icc 1 B, ‖a s‖*(2*M))/W := by
      apply div_le_div_of_nonneg_right _ wp.le; exact sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (err s hs) (norm_nonneg _))
    _ ≤ (L*r^3*W/N)*(2*M)/W := by rw [←sum_mul]; gcongr
    _ = _ := by dsimp only [M]; field_simp

#print axioms conditional_primitive_pair_error

@[expose] noncomputable def partnerPacketNorm {N : ℕ} (Q Z : ℕ) (D W : ℝ) (I : Finset ℕ)
    (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b k : ℕ → ℕ) : ℝ :=
  sSup {y : ℝ | ∃ g, packetEnergyTest g ∧
    y=Real.sqrt (‖partnerPairForm ⌊2*W⌋₊ k (baseFilteredCofactor Q Z D W I c u v b g)‖/W)}

private lemma partner_norm_error (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (D W : ℝ),
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let B := ⌊2*W⌋₊
    Even N → 2≤X → X^1999≤W → W≤X^2001 → 1≤D → D≤r →
    ∀ (I : Finset ℕ) (c : ℕ → ℂ) (u v : ℕ → ZMod N) (b k : ℕ → ℕ),
    (∑ n∈I,‖c n‖)≤r → (∀ n∈I, IsUnit (u n) ∧ IsUnit (v n) ∧ (b n).Prime) →
    (∀ s∈Icc 1 B, 0<k s ∧ k s≤N^A) →
    |baseFilteredPacketNorm Q Z D W I c u v b-partnerPacketNorm Q Z D W I c u v b k|≤C/r^45 := by
  obtain ⟨K,kp,rows⟩ := conditional_primitive_pair_error A
  obtain ⟨L,lp,mass⟩ := conditional_row_size
  refine ⟨Real.sqrt K,Real.sqrt_pos.mpr kp,?_⟩
  intro N inst D W X r Q Z B even x2 wl wh d1 dx I c u v b k coeff data ks
  have xp : 0<X := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have wp := (pow_pos xp _).trans_le wl
  let a g := baseFilteredCofactor Q Z D W I c u v b g
  let F (l : ℕ → ℕ) g := partnerPairForm B l (a g)
  let T := Icc 1 B
  let M := L*r^3*W/N
  have mp : 0≤M := by dsimp only [M]; positivity
  unfold baseFilteredPacketNorm partnerPacketNorm
  simp_rw [←partner_self]
  apply test_sup_distance (fun g => Real.sqrt (‖F id g‖/W)) (fun g => Real.sqrt (‖F k g‖/W))
    (M:=Real.sqrt (M^2/W))
  · intro g hg
    have bound := rows N D W even x2 wl wh d1 dx I c u v b k coeff data ks g hg
    have e : ‖F id g-F k g‖/W≤K/r^90 := by
      dsimp only [F,partnerPairForm,id_eq]; rw [←sum_sub_distrib]
      apply (div_le_div_of_nonneg_right (norm_sum_le ..) wp.le).trans
      change (∑ s∈Icc 1 B,‖a g s‖*‖partnerSlice B s (a g)-partnerSlice B (k s) (a g)‖)/W≤K/r^90 at bound
      simpa only [←sub_mul,norm_mul,Complex.norm_conj,mul_comm] using bound
    have close := (div_le_div_of_nonneg_right (abs_norm_sub_norm_le (F id g) (F k g)) wp.le).trans e
    apply sqrt_distance (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity)
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt kp.le,
      ←pow_mul,show 45*2=90 by decide,←sub_div,abs_div,abs_of_pos wp]
    exact close
  · intro g hg
    have total : (∑ t∈T, ‖a g t‖)≤M := (mass N D W even x2 wl wh d1 dx I c u v b coeff data g hg).1
    apply Real.sqrt_le_sqrt; apply div_le_div_of_nonneg_right _ wp.le
    have each (s) : ‖partnerSlice B s (a g)‖≤M := (norm_sum_le ..).trans ((sum_le_sum_of_subset_of_nonneg
      (filter_subset _ T) (fun t _ _ => norm_nonneg (a g t))).trans total)
    calc
      _ ≤ ∑ s∈T, ‖partnerSlice B s (a g)*conj (a g s)‖ := norm_sum_le ..
      _ ≤ ∑ s∈T, M*‖a g s‖ := sum_le_sum (fun s _ => by rw [norm_mul,Complex.norm_conj]; gcongr; exact each s)
      _ ≤ _ := by rw [←mul_sum,sq]; exact mul_le_mul_of_nonneg_left total mp

private lemma sum_partner_errors (J : Finset ℕ) (F P R : ℕ → ℝ) {K L x r : ℝ}
    (lp : 0<L) (r1 : 1≤r) (jc : (J.card:ℝ)≤1000001*r)
    (first : (∑ j∈J,|F j-P j|)≤K*x)
    (each : ∀ j∈J, |P j-R j|≤L/r^45) (scale : 1/r^43=x) :
    (∑ j∈J,|F j-R j|)≤(K+1000001*L)*x := by
  have rp : 0<r := by linarith
  have step (j) (hj : j∈J) : |F j-R j|≤|F j-P j|+L/r^45 :=
    (abs_sub_le (F j) (P j) (R j)).trans (add_le_add_right (each j hj) _)
  calc
    _ ≤ ∑ j∈J,(|F j-P j|+L/r^45) := sum_le_sum step
    _ ≤ K*x+(1000001*r)*(L/r^45) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add first (mul_le_mul_of_nonneg_right jc (by positivity))
    _ = K*x+1000001*L*(1/r^44) := by congr 1; field_simp
    _ ≤ K*x+1000001*L*(1/r^43) := by
      apply add_le_add_right; apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos rp _) (pow_le_pow_right₀ r1 (by decide : 43≤44))
    _ = _ := by rw [scale]; ring

/-- Polynomial-size coprimality conditions may vary with both height and right
cofactor. Summation over the critical heights preserves the original power. -/
theorem polynomial_partner_packets (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    let X := (N:ℝ)^((1:ℝ)/1000)
    let r := X^((1:ℝ)/100)
    let Q := ⌊2*X^1002⌋₊
    let Z := ⌊Real.log N/400000⌋₊
    let Y := ⌊2*((Real.log N)^2*(Real.log (Real.log N))^4)⌋₊
    let W (j : ℕ) := (2:ℝ)^((j:ℝ)/2)
    Even N → ∀ (J : Finset ℕ) (D : ℕ → ℝ) (I : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ)
      (u v : ℕ → ℕ → ZMod N) (b k : ℕ → ℕ → ℕ),
    (∀ j∈J, X^1999≤W j ∧ W j≤X^2001 ∧ 1≤D j ∧ D j≤r ∧ I j⊆Icc 1 Y) →
    (∀ j∈J, ∀ n∈I j, ‖c j n‖≤1 ∧ IsUnit (u j n) ∧ IsUnit (v j n) ∧ (b j n).Prime ∧ b j n≤Y) →
    (∀ j∈J, ∀ s∈Icc 1 ⌊2*W j⌋₊, 0<k j s ∧ k j s≤N^A) →
    (∑ j∈J, |signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j) -
      partnerPacketNorm Q Z r (W j) (I j) (c j) (u j) (v j) (b j) (k j)|) ≤ C*X^((-43:ℝ)/100) := by
  obtain ⟨K,kp,old⟩ := mixed_base_filtered_packet_norms
  obtain ⟨L,lp,err⟩ := partner_norm_error A
  refine ⟨K+1000001*L,by positivity,?_⟩
  filter_upwards [old,critical_window_sizes] with N orig sizes
  intro inst X r Q Z Y W even J D I c u v b k data items ks
  obtain ⟨x2,yc,count⟩ := @sizes inst
  change 2≤X at x2
  change (Y:ℝ)≤r at yc
  have jc := count J (fun j hj => (data j hj).2.1)
  change (J.card:ℝ)≤1000001*r at jc
  have xp : 0<X := by linarith
  have r1 : 1≤r := Real.one_le_rpow (by linarith : 1≤X) (by norm_num)
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  let F j := signedPacketNorm Q ⌊2*W j⌋₊ Z (D j) (W j) (I j) (c j) (u j) (v j)
  let P j := baseFilteredPacketNorm Q Z r (W j) (I j) (c j) (u j) (v j) (b j)
  let R j := partnerPacketNorm Q Z r (W j) (I j) (c j) (u j) (v j) (b j) (k j)
  have first : (∑ j∈J,|F j-P j|)≤K*X^((-43:ℝ)/100) := @orig inst even J D I c u v b data items
  have one (j) (hj : j∈J) : |P j-R j|≤L/r^45 := by
    obtain ⟨wl,wh,_,_,sub⟩ := data j hj
    have len := card_le_card sub
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at len
    have coeff : (∑ n∈I j,‖c j n‖)≤r := calc
      _ ≤ ∑ _n∈I j,(1:ℝ) := sum_le_sum (fun n hn => (items j hj n hn).1)
      _ = ((I j).card:ℝ) := by simp
      _ ≤ (Y:ℝ) := by exact_mod_cast len
      _ ≤ r := yc
    exact err N r (W j) even x2 wl wh r1 le_rfl (I j) (c j) (u j) (v j) (b j) (k j) coeff
      (fun n hn => ⟨(items j hj n hn).2.1,(items j hj n hn).2.2.1,(items j hj n hn).2.2.2.1⟩) (ks j hj)
  have iden : 1/r^43=X^((-43:ℝ)/100) := by
    dsimp only [r]; rw [←Real.rpow_mul_natCast xp.le,one_div,←Real.rpow_neg xp.le]; norm_num
  exact sum_partner_errors J F P R lp r1 jc first one iden

#print axioms polynomial_partner_packets

/-- The product of the positive cofactors at distance at most H from s. -/
@[expose] def nearbyPartner (B H s : ℕ) : ℕ :=
  ∏ v∈Icc (max 1 (s-H)) (min B (s+H)), v

/-- A polynomial-size choice retains only primitive pairs outside the
fixed-width diagonal band, when the left cofactor exceeds one. -/
theorem nearby_partner_properties {B H s : ℕ} (hs : s∈Icc 1 B) :
    0<nearbyPartner B H s ∧ nearbyPartner B H s≤B^(2*H+1) ∧
    s∣nearbyPartner B H s ∧ ∀ t∈Icc 1 B, 1<t → t.Coprime (nearbyPartner B H s) →
      t.Coprime s ∧ (t+H<s ∨ s+H<t) := by
  let T := Icc (max 1 (s-H)) (min B (s+H))
  obtain ⟨sp,sb⟩ := mem_Icc.mp hs
  have mem (t) : t∈T ↔ 1≤t ∧ t≤B ∧ s≤t+H ∧ t≤s+H := by
    dsimp only [T]; rw [mem_Icc]; omega
  have hdiv (t) (ht : t∈T) : t∣nearbyPartner B H s := dvd_prod_of_mem id ht
  have dv := hdiv s ((mem s).mpr (by omega))
  have ct : T.card≤2*H+1 := by dsimp only [T]; rw [Nat.card_Icc]; omega
  refine ⟨prod_pos (fun t ht => ((mem t).mp ht).1),?_,dv,?_⟩
  · calc
      _ ≤ ∏ _t∈T,B := prod_le_prod (fun t ht => ((mem t).mp ht).2.1)
      _ = B^T.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) ct
  · intro t ht tp cop
    refine ⟨cop.of_dvd_right dv,?_⟩
    by_contra! close
    have td := hdiv t ((mem t).mpr ⟨(mem_Icc.mp ht).1,(mem_Icc.mp ht).2,close.1,close.2⟩)
    have eq : t=1 := by simpa only [Nat.Coprime,Nat.gcd_eq_left td] using cop
    omega

#print axioms nearby_partner_properties

end HypothesisS
