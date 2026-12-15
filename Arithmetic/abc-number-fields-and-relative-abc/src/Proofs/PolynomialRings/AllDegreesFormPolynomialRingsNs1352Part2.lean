import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

section ConvexMeasureNs280
variable {R : Type} [CommRing R] {r : ℕ}

private def PolynomialRingsNs1352 (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0

private lemma mvpoly_poly_le_lem_96 (p : MvPolynomial (Fin r) R) : PolynomialRingsNs1352 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma PolynomialRingsNs1352.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : PolynomialRingsNs1352 a p)
    (hb : b ≤ a) : PolynomialRingsNs1352 b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)

private lemma PolynomialRingsNs1352.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : PolynomialRingsNs1352 a p)
    (hq : PolynomialRingsNs1352 b q) : PolynomialRingsNs1352 (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have IsPolyCoeffNatDegLePred6 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_920 {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    PolynomialRingsNs1352 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h

private lemma PolynomialRingsNs1352.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : PolynomialRingsNs1352 a p) (k : ℕ) :
    PolynomialRingsNs1352 (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact mvpoly_poly_le_lem_96 _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

private lemma sum_prod_mem_of_mvpoly_poly_lem_20 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, PolynomialRingsNs1352 (a i) (f i)) :
    PolynomialRingsNs1352 (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_le_lem_96 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma sum_mem_of_mvpoly_poly_lem_36 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, PolynomialRingsNs1352 n (f i)) : PolynomialRingsNs1352 n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_800 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : PolynomialRingsNs1352 n p) : PolynomialRingsNs1352 n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine sum_mem_of_mvpoly_poly_lem_36 _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have mvpoly_poly_tot_deg_le_lem_206 : PolynomialRingsNs1352 d.degree (∏ i, Φ i ^ d i) := by
    have := sum_prod_mem_of_mvpoly_poly_lem_20 Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (polynomial_rings_prop_of_mvpoly_poly_lem_920 (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (mvpoly_poly_le_lem_96 (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (mvpoly_poly_tot_deg_le_lem_206.mono hn)

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_1074 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : MatrixLinearTaylorNs6 m η η') : MatrixLinearTaylorNs6 m (aeval Φ η) (aeval Φ η') := by
  have hd : PolynomialRingsNs1352 m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := polynomial_rings_prop_of_mvpoly_poly_lem_800 hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this

end ConvexMeasureNs280

section ConvexMeasureNs2232
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1186 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (mvpolyPolyMvpolyDef_258 s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyMvpolyDef_258]
  | add p q hp hq => simp only [mvpolyPolyMvpolyDef_258, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [mvpolyPolyMvpolyDef_258, map_mul] at hp ⊢; rw [hp]; simp

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_24 {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ primePrimeDef s)
    (h : MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P') (mvpolyPolyMvpolyDef_258 s P)) : P' ∈ primePrimeDef s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (mvpolyPolyMvpolyDef_258 s P') = constantCoeff (mvpolyPolyMvpolyDef_258 s P) at h0
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1186, polynomial_rings_eq_of_mvpoly_poly_lem_1186] at h0
  simp only [primePrimeDef, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP

private lemma deg_lt_lem_26 {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ mvpolyPolyIdealDef_196 r m) :
    μ.degree < m := by
  simp only [mvpolyPolyIdealDef_196, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk

private lemma deg_le_lem_6 (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)

variable (F) in
private lemma log_le_lem_1510 : 0 ≤ discrFinrankLogDef_4 F := by
  unfold discrFinrankLogDef_4
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

variable (F) in
private lemma finrank_le_lem_222 : 2 ≤ finrankExpDef_4 F := by
  unfold finrankExpDef_4
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp (log_le_lem_1510 F)
  have has_deriv_eq_lem_62 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

variable (F) in
private lemma log_le_lem_152 : Real.log (finrankExpDef_4 F) ≤ logDef_62 F := by
  unfold logDef_62
  have hc := finrank_le_lem_222 F
  have := Real.log_le_log (by linarith) (by linarith : finrankExpDef_4 F ≤ 3 * finrankExpDef_4 F)
  linarith [log_le_lem_1510 F]

variable (F) in
private lemma polynomial_rings_le_lem_424 : 0 ≤ logDef_62 F := by
  have := Real.log_nonneg (by linarith [finrank_le_lem_222 F] : (1 : ℝ) ≤ finrankExpDef_4 F)
  linarith [log_le_lem_152 F]

variable (F) in
private lemma log_le_lem_804 : 0 ≤ Real.log (finrankLogExpDef F) := by
  unfold finrankLogExpDef
  rw [Real.log_exp]
  positivity

variable (F) in
private lemma finrank_exp_le_lem : (2 : ℝ) ≤ zmod_eq_of_measurable_lem F := by
  unfold zmod_eq_of_measurable_lem
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]

private lemma exp_le_lem_444 (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

private lemma exp_le_lem_278 {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith

end ConvexMeasureNs2232

theorem polynomial_rings_eq_lem_3954 : IsWittSubspaceEqPred216 := by
  intro h_diff_on_diff_eventually_hyp hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ h_mem_hyp_26 h_exists_hyp_356 h_step_hyp_30156
  obtain ⟨h_step_hyp_7750, h_step_hyp_19148, h_step_hyp_15170⟩ := hs.size
  have h_eq_hyp_2036 := polynomial_rings_le_lem_424 F
  have hbl := log_le_lem_804 F
  have matrix_linear_eq_lem_5466 := finrank_exp_le_lem F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have h_le_hyp_6166 : (r : ℝ) ≤ Λ := by linarith
  have h_le_hyp_6870 : logDef_62 F ≤ Λ := by linarith
  have h_le_hyp_11404 : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 h_step_hyp_7750
    linarith
  have h_le_hyp_6862 : 0 ≤ Λ := by linarith
  have h_le_hyp_4022 : 0 ≤ Λ + zmod_eq_of_measurable_lem F := by linarith
  have h_ne_zero_hyp_280 : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + zmod_eq_of_measurable_lem F) := mul_nonneg (by positivity) h_le_hyp_4022
  have h_step_hyp_4904 : (0 : ℝ) ≤ m ^ 5 * logDef_62 F + 40 * m ^ 4 * (r + zmod_eq_of_measurable_lem F) * (r + 1) ^ m :=
    add_nonneg (mul_nonneg (by positivity) h_eq_hyp_2036) (by positivity)
  have matrix_linear_le_lem_796 : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  by_cases hm : m < 2
  · have h_step_hyp_39018 : mvpolyPolyIdealDef_196 r m = ∅ := by
      unfold mvpolyPolyIdealDef_196
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [h_step_hyp_39018]
      simp
    · rw [matrix_linear_le_lem_796]
      exact Real.one_le_exp h_ne_zero_hyp_280
    · simp [h_step_hyp_39018]
    · simp [h_step_hyp_39018]
    · rw [h_step_hyp_39018, Finset.sum_empty]
      exact h_step_hyp_4904
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast matrix_linear_eq_zero_lem_508
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (value_2 s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.mvpolyPolyDef_368.lift x
    exact ⟨c, hc⟩
  have h_le_hyp_8336 : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have h_eq_hyp_3994 := h_diff_on_diff_eventually_hyp F r m s δ hsurj h_exists_hyp_356
  have h_step_hyp_54354 : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * logDef_62 F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (logDef_62 F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) h_mem_hyp_26 _
      _ = Real.exp (m ^ 3 * logDef_62 F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h_eq_hyp_2912 := finrank_le_lem_222 F
  have h_eq_hyp_3196 := log_le_lem_152 F
  have h_log_le_hyp_1156 : 0 ≤ Real.log (finrankExpDef_4 F) := Real.log_nonneg (by linarith)
  obtain ⟨β, h_step_hyp_31898⟩ : ∃ β : ℝ, β = Real.log (finrankExpDef_4 F) + m ^ 3 * logDef_62 F := ⟨_, rfl⟩
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have h_le_hyp_15148 : 0 ≤ (m : ℝ) ^ 3 * logDef_62 F := mul_nonneg (by positivity) h_eq_hyp_2036
  have h_ne_zero_hyp_1696 : 0 ≤ β := by rw [h_step_hyp_31898]; linarith
  have h_le_hyp_6160 : β ≤ A := by
    rw [h_step_hyp_60346]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have h_ne_zero_hyp_1368 : 0 ≤ A := by linarith
  have h_step_hyp_3288 : finrankExpDef_4 F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [h_step_hyp_31898, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left h_step_hyp_54354 (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A matrix_linear_eq_zero_lem_508 h12 h_le_hyp_8336 h_eq_hyp_3994 h_step_hyp_30156 h_step_hyp_3288 h_le_hyp_6160
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.tot_deg_lt_fld_2 i).1
  have h_coeff_eq_hyp_48 := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 h_step_hyp_7750 h_ne_zero_hyp_1696 h_step_hyp_60346.ge hΦ h_le_hyp_8336 h_eq_hyp_3994 h_step_hyp_3288
  obtain ⟨⟨rank, h_inj_hyp_342, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have h_step_hyp_7622 : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + zmod_eq_of_measurable_lem F) ≤ (m : ℝ) ^ 5 * (Λ + zmod_eq_of_measurable_lem F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) h_le_hyp_4022
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + zmod_eq_of_measurable_lem F) := by
    have p1 : (m : ℝ) ^ 3 * logDef_62 F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left h_le_hyp_6870 (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left h_le_hyp_6166 (by positivity)
    have matrix_linear_le_lem_512 : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 h_le_hyp_6862
    have core_arithmetic_iff_lem_736 : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left h_le_hyp_6862 (one_le_pow₀ hM1)
    have val_fld_5902 : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + zmod_eq_of_measurable_lem F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have core_arithmetic_le_lem_5828 : 0 ≤ (m : ℝ) ^ 3 * zmod_eq_of_measurable_lem F := by positivity
    rw [h_step_hyp_60346, h_step_hyp_31898]
    linarith
  have h_step_hyp_16318 : 500 * (m : ℝ) ^ 5 * (Λ + zmod_eq_of_measurable_lem F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + zmod_eq_of_measurable_lem F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) h_le_hyp_4022
  have h_le_hyp_5324 : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + zmod_eq_of_measurable_lem F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have h_finrank_lt_hyp_32 : (m : ℝ) ^ 3 * (r + zmod_eq_of_measurable_lem F) ≤ (m : ℝ) ^ 3 * (Λ + zmod_eq_of_measurable_lem F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + zmod_eq_of_measurable_lem F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_62 F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, h_inj_hyp_342, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨h_le_hyp_8336, h_step_hyp_54354.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * logDef_62 F ≤ (m : ℝ) ^ 3 * (Λ + zmod_eq_of_measurable_lem F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [matrix_linear_le_lem_796]; exact Real.one_le_exp h_ne_zero_hyp_280⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (deg_lt_lem_26 hμ).le
    have polynomial_rings_lt_lem_106 : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast deg_le_lem_6 μ i₁
    have matrix_linear_eq_lem_2406 : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast deg_le_lem_6 μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_62 F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_62 F else 0) ≤
          (m : ℝ) ^ 3 * logDef_62 F := by
      split_ifs
      · exact ⟨h_le_hyp_15148, le_rfl⟩
      · exact ⟨le_rfl, h_le_hyp_15148⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul h_le_hyp_11404 hD (Nat.cast_nonneg _) h_le_hyp_6862
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg h_step_hyp_7750 (Nat.cast_nonneg _)
    have matrix_linear_eq_lem_9940 : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (matrix_linear_eq_lem_2406.trans hD) h_ne_zero_hyp_1368
    have matrix_linear_eq_lem_662 : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_1368
    have matrix_linear_eq_lem_8308 : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (polynomial_rings_lt_lem_106.trans hD) h_ne_zero_hyp_1368
    have core_arithmetic_eq_lem_18972 : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_1368
    have h_eq_hyp_5750 : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + zmod_eq_of_measurable_lem F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have witt_subspace_eq_lem_2668 : (m : ℝ) ^ 3 * logDef_62 F ≤ (m : ℝ) ^ 3 * (Λ + zmod_eq_of_measurable_lem F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have core_arithmetic_eq_lem_2660 : (m : ℝ) * 2 ≤ m * (Λ + zmod_eq_of_measurable_lem F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have artin_galois_ne_zero_lem_828 : Λ * m ≤ m * (Λ + zmod_eq_of_measurable_lem F) := by
      have : 0 ≤ (m : ℝ) * zmod_eq_of_measurable_lem F := by positivity
      linarith
    have h_eq_hyp_3380 : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + zmod_eq_of_measurable_lem F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have IsPolyCoeffNatDegLePred6 := deg_lt_lem_26 hμ
    obtain ⟨P, h_step_hyp_39192, h_step_hyp_21670, h_step_hyp_29596, h_abs_le_hyp_186⟩ := h_coeff_eq_hyp_48 μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_62 F else 0) := by
      split_ifs
      · exact h_step_hyp_54354
      · simp
    obtain ⟨P', h_step_hyp_62026, h_val_hyp_64⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P h_abs_le_hyp_186
    refine ⟨P', polynomial_rings_mem_of_mvpoly_poly_lem_24 (by omega) h_step_hyp_39192 h_step_hyp_62026, ?_, ?_, ?_⟩
    · rw [polynomial_rings_prop_of_mvpoly_poly_lem_1074 h_step_hyp_7622 h_step_hyp_62026 μ IsPolyCoeffNatDegLePred6]
      exact h_step_hyp_21670
    · intro ν hν hlt
      rw [polynomial_rings_prop_of_mvpoly_poly_lem_1074 h_step_hyp_7622 h_step_hyp_62026 ν (deg_lt_lem_26 hν)]
      refine h_step_hyp_29596 ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨h_val_hyp_64.1, fun ν => (h_val_hyp_64.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + zmod_eq_of_measurable_lem F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + zmod_eq_of_measurable_lem F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_62 F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (exp_le_lem_444 m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have h_eq_hyp_6100 : 30 * (m : ℝ) ^ 3 * (r + zmod_eq_of_measurable_lem F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + zmod_eq_of_measurable_lem F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + zmod_eq_of_measurable_lem F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have h_mem_hyp_2252 : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + zmod_eq_of_measurable_lem F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + zmod_eq_of_measurable_lem F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + zmod_eq_of_measurable_lem F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + zmod_eq_of_measurable_lem F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + zmod_eq_of_measurable_lem F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + zmod_eq_of_measurable_lem F)) :=
          add_le_add (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (exp_le_lem_278 h_eq_hyp_6100 h_mem_hyp_2252)
  · have h_abs_hyp_36 : ∀ μ ∈ mvpolyPolyIdealDef_196 r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + zmod_eq_of_measurable_lem F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_62 F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ mvpolyPolyIdealDef_196 r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + zmod_eq_of_measurable_lem F) + 3 * m) ≤
        ∑ μ ∈ mvpolyPolyIdealDef_196 r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + zmod_eq_of_measurable_lem F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ mvpolyPolyIdealDef_196 r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_62 F else 0) ≤
        ∑ μ ∈ (mvpolyPolyIdealDef_196 r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * logDef_62 F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) h_le_hyp_15148
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h_card_le_hyp_260 : ((mvpolyPolyIdealDef_196 r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have h_card_deg_le_hyp : (((mvpolyPolyIdealDef_196 r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + zmod_eq_of_measurable_lem F := by linarith
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_right h_card_le_hyp_260
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + zmod_eq_of_measurable_lem F) + 3 * m))
    have linear_recurrence_eq_lem_500 : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + zmod_eq_of_measurable_lem F) + 3 * m) ≤
        40 * m ^ 4 * (r + zmod_eq_of_measurable_lem F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + zmod_eq_of_measurable_lem F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have linear_recurrence_eq_lem_228 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500 (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_right h_card_deg_le_hyp
      (mul_nonneg (by positivity) h_le_hyp_15148 : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * logDef_62 F))
    linarith

end Arithmetic2.AllDegreesForm
