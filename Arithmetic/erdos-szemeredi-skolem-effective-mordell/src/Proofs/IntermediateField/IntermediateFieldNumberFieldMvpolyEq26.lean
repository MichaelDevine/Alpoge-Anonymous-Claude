module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module AuxNs1303

private lemma finrank_alg_hom_eq_of_number_field_lem_13 {F M ι : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [Finite ι] (x : ι → F) :
    logHeight (fun i => algebraMap F M (x i)) = finrank F M * logHeight x := by
  let e := (Finite.equivFin ι).symm
  rw [← logHeight_comp_equiv e x, ← logHeight_comp_equiv e (fun i => algebraMap F M (x i)),
    logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  have h := aux_sym_5167.AuxNs191.AuxNs380.finrank_alg_hom_eq_lem_13 (F := F) (M := M) (x ∘ e)
  rw [show ((fun i => algebraMap F M (x i)) ∘ e) = fun i => algebraMap F M ((x ∘ e) i) from rfl, h,
    Real.log_pow]

private lemma finrank_alg_hom_of_number_field_lem {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] (x : F) :
    logHeight ![(1 : M), algebraMap F M x] / finrank ℚ M =
      logHeight ![(1 : F), x] / finrank ℚ F := by
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have h : ![(1 : M), algebraMap F M x] = fun i => algebraMap F M (![(1 : F), x] i) := by
    ext i; fin_cases i <;> simp
  have h1 : (0 : ℝ) < finrank F M := by exact_mod_cast Module.finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [h, finrank_alg_hom_eq_of_number_field_lem_13, ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  field_simp

private lemma aux_eq_lem_11716 (x : ℚ) : logHeight ![(1 : ℚ), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma aux_le_lem_4650 {h C₀ J : ℝ} {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d) (aux_sym_5952 : 0 ≤ J)
    (h' : h / n ≤ C₀ * (J + 1)) : h ≤ d * max C₀ 0 * (J + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn'] at h'
  have h1 : C₀ * (J + 1) ≤ max C₀ 0 * (J + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h2 : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have h3 : 0 ≤ max C₀ 0 * (J + 1) := mul_nonneg (le_max_right _ _) (by linarith)
  nlinarith

private lemma eq_of_sum_lem_5 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ F) → ℚ}
    (h : ∑ k, (c k : F) * θ ^ (k : ℕ) = ∑ k, (c' k : F) * θ ^ (k : ℕ)) : c = c' := by
  have aux_sym_8921 : (minpoly ℚ θ).natDegree = finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).mp hθ
  have hli : LinearIndependent ℚ fun i : Fin (finrank ℚ F) => θ ^ (i : ℕ) :=
    (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast aux_sym_8921.symm) (Fin.cast_injective _)
  funext k
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    rw [h, sub_self]) k
  exact sub_eq_zero.mp this

private lemma finrank_exp_le_of_intermediate_field_lem_3 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ : ℝ}
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hH : ∀ α : F, ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1))
    (α : F) (B : ℝ) (hα : ∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      (∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂)) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) := by
  obtain ⟨c, hc, hcb⟩ := hB α B hα
  obtain ⟨c', hc', hch⟩ := hH α
  have := eq_of_sum_lem_5 hθ (hc.symm.trans hc')
  subst this
  exact ⟨c, hc, hcb, hch⟩

private lemma finrank_exp_le_of_intermediate_field_lem {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ aux_sym_1872 T J : ℝ} (aux_sym_5952 : 0 ≤ J)
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hH : ∀ α : F, ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1))
    (h_step_10994 : logHeight ![(1 : F), θ] ≤ T * (J + 1)) (α : F)
    (hα : ∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp aux_sym_1872) (h_step_3691 : logHeight ![(1 : F), α] ≤ T * (J + 1)) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      (∀ k, |(c k : ℝ)| ≤ Real.exp (aux_sym_1872 + max C₂ 0)) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
  obtain ⟨c, hc, hcb, hch⟩ := finrank_exp_le_of_intermediate_field_lem_3 hθ hB hH α aux_sym_1872 hα
  refine ⟨c, hc, fun k => (hcb k).trans (Real.exp_le_exp.mpr (by linarith [le_max_left C₂ 0])),
    fun k => ?_⟩
  have h0 : 0 ≤ logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1 := by
    linarith [logHeight_nonneg ![(1 : F), θ], logHeight_nonneg ![(1 : F), α]]
  have hm : 0 ≤ max C₃ 0 := le_max_right _ _
  calc logHeight ![(1 : ℚ), c k]
      ≤ C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) := hch k
    _ ≤ max C₃ 0 * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hm

private lemma poly_finrank_eq_of_intermediate_field_lem {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    minpoly ℚ θ = Polynomial.X ^ finrank ℚ F + ∑ k : Fin (finrank ℚ F),
      Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ (k : ℕ) := by
  have aux_sym_8921 : (minpoly ℚ θ).natDegree = finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).mp hθ
  have h_step_16576 : (minpoly ℚ θ).Monic := minpoly.monic (IsIntegral.of_finite ℚ θ)
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((minpoly ℚ θ).coeff i) * Polynomial.X ^ i),
    ← aux_sym_8921]
  exact h_step_16576.as_sum

private lemma exp_coeff_le_of_intermediate_field_lem {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ aux_sym_1872 T J : ℝ} (aux_sym_5952 : 0 ≤ J) (hT : 0 ≤ T)
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (h_step_22721 : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
      C₃ * (logHeight ![(1 : F), θ] + 1))
    (h_step_10994 : logHeight ![(1 : F), θ] ≤ T * (J + 1))
    (hα : ∀ φ : F →+* ℂ, ‖φ (θ ^ finrank ℚ F)‖ ≤ Real.exp aux_sym_1872) (k : Fin (finrank ℚ F)) :
    |((minpoly ℚ θ).coeff k : ℝ)| ≤ Real.exp (aux_sym_1872 + max C₂ 0) ∧
      logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
  have hsum : -(θ ^ finrank ℚ F) = ∑ k : Fin (finrank ℚ F),
      (((minpoly ℚ θ).coeff k : ℚ) : F) * θ ^ (k : ℕ) := by
    have h0 := minpoly.aeval ℚ θ
    rw [poly_finrank_eq_of_intermediate_field_lem hθ] at h0
    simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
      eq_ratCast] at h0
    linear_combination -h0
  obtain ⟨c, hc, hcb⟩ := hB _ aux_sym_1872 (fun φ => by rw [map_neg, norm_neg]; exact hα φ)
  have hcc := eq_of_sum_lem_5 hθ (hc.symm.trans hsum)
  have hk : (minpoly ℚ θ).coeff k = c k := (congr_fun hcc k).symm
  refine ⟨?_, ?_⟩
  · rw [hk]
    exact (hcb k).trans (Real.exp_le_exp.mpr (by linarith [le_max_left C₂ 0]))
  · have h0 : 0 ≤ logHeight ![(1 : F), θ] + 1 := by linarith [logHeight_nonneg ![(1 : F), θ]]
    have hm : 0 ≤ max C₃ 0 := le_max_right _ _
    calc logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C₃ * (logHeight ![(1 : F), θ] + 1) := h_step_22721 k
      _ ≤ max C₃ 0 * (logHeight ![(1 : F), θ] + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hT]) hm

private lemma finrank_eq_of_intermediate_field_number_field_lem {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : ℤ) (N : Fin (finrank ℚ F) → ℤ)
    (hN : ∀ k : Fin (finrank ℚ F), ((N k : ℚ) / n) = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = polySumDef_6 (finrank ℚ F) n N := by
  rw [poly_finrank_eq_of_intermediate_field_lem hθ, polySumDef_6]
  simp only [hN]

private lemma norm_le_of_number_field_ring_hom_lem_6 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {x : L} {B : ℝ}
    (h : ∀ φ : L' →+* ℂ, ‖φ (algebraMap L L' x)‖ ≤ B) (ψ : L →+* ℂ) : ‖ψ x‖ ≤ B := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have := h (NumberField.ComplexEmbedding.lift L' ψ)
  rwa [NumberField.ComplexEmbedding.lift_algebraMap_apply] at this

private def mvpolyExpCoeffDef {σ : Type} (P : MvPolynomial σ ℤ) (E : ℝ) : ℝ :=
  ∑ m ∈ P.support, |(P.coeff m : ℝ)| * ∏ v ∈ m.support, Real.exp E ^ m v

private lemma le_of_mvpoly_lem_31 {σ : Type} (P : MvPolynomial σ ℤ) (E : ℝ) : 0 ≤ mvpolyExpCoeffDef P E :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (Real.exp_pos E).le _)

private lemma norm_aeval_le_of_mvpoly_lem_4 {σ K : Type} [Field K] (P : MvPolynomial σ ℤ) (x : σ → K)
    (φ : K →+* ℂ) (E : ℝ) (hx : ∀ v, ‖φ (x v)‖ ≤ Real.exp E) :
    ‖φ (aeval x P)‖ ≤ mvpolyExpCoeffDef P E := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, map_pow, norm_pow]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
    fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hx v) _) (abs_nonneg _)

private lemma norm_le_lem {F : Type} [Field F] {x : F} {φ : F →+* ℂ} {C₀ : ℝ} {n d : ℕ}
    (hn : n ≤ d) (hx : ‖φ x‖ ≤ Real.exp C₀) : ‖φ (x ^ n)‖ ≤ Real.exp (d * max C₀ 0) := by
  rw [map_pow, norm_pow]
  calc ‖φ x‖ ^ n ≤ Real.exp (max C₀ 0) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) (hx.trans (Real.exp_le_exp.mpr (le_max_left _ _))) n
    _ = Real.exp (n * max C₀ 0) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (d * max C₀ 0) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (le_max_right _ _))

private lemma card_le_lem_260 (𝒞 : Cone) {d₀ d' d : ℕ} (h₀ : d₀ ≤ d) (h' : d' ≤ d) :
    Fintype.card (auxDef_11577 𝒞 d₀ d') ≤
      1 + (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * d := by
  simp only [auxDef_11577, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) h₀
  have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) h'
  have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) h'
  nlinarith

private lemma aux_eq_lem_5721 {K : Type} [Field K] [CharZero K] {z n : ℤ} {q : ℚ} (hn : n ≠ 0)
    (h : (z : ℚ) = q * n) : (z : K) / n = q := by
  have h' : (z : ℚ) / n = q := by
    rw [h]; field_simp
  have := congrArg (fun x : ℚ => (x : K)) h'
  simpa using this

private lemma aux_sym_6732 {K : Type} [Field K] {m : ℕ} {θ α : K} {n : ℤ} {N : Fin m → ℤ}
    {c : Fin m → ℚ} (h : α = ∑ k, (c k : K) * θ ^ (k : ℕ)) (hN : ∀ k, (N k : K) / n = c k) :
    sumDef_120 θ n N α := by
  rw [sumDef_120, h]
  exact Finset.sum_congr rfl fun k _ => by rw [hN k]

private lemma sum_le_lem_198 {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases aux_sym_6589 : v ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) aux_sym_6589
  · rw [Finsupp.notMem_support_iff.mp aux_sym_6589]
    exact Nat.zero_le _

private lemma aux_le_lem_8643 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (aux_sym_8921 : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  calc P.support.card = (P.support.image fun m : σ →₀ ℕ => (m : σ → ℕ)).card :=
        (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
    _ ≤ (Fintype.piFinset fun _ : σ => Finset.range (N + 1)).card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        refine Fintype.mem_piFinset.mpr fun v => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        exact (sum_le_lem_198 m v).trans ((le_totalDegree hm).trans aux_sym_8921)
    _ = (N + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private lemma exp_card_le_of_mvpoly_lem_3 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {E : ℝ}
    (hE : 0 ≤ E) {N : ℕ} (aux_sym_8921 : P.totalDegree ≤ N) (hc : ∀ m, |P.coeff m| ≤ N) :
    mvpolyExpCoeffDef P E ≤ ((N + 1 : ℕ) : ℝ) ^ Fintype.card σ * (N * Real.exp E ^ N) := by
  have h_step_12338 : ∀ m ∈ P.support, |(P.coeff m : ℝ)| * ∏ v ∈ m.support, Real.exp E ^ m v ≤
      N * Real.exp E ^ N := by
    intro m hm
    rw [Finset.prod_pow_eq_pow_sum]
    have h1 : ∑ v ∈ m.support, m v ≤ N := (le_totalDegree hm).trans aux_sym_8921
    have h2 : |(P.coeff m : ℝ)| ≤ N := by exact_mod_cast hc m
    exact mul_le_mul h2 (pow_le_pow_right₀ (Real.one_le_exp hE) h1) (by positivity)
      (Nat.cast_nonneg _)
  have hcard : (P.support.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ Fintype.card σ := by
    exact_mod_cast aux_le_lem_8643 P aux_sym_8921
  calc mvpolyExpCoeffDef P E ≤ ∑ _m ∈ P.support, (N * Real.exp E ^ N : ℝ) := Finset.sum_le_sum h_step_12338
    _ = P.support.card * (N * Real.exp E ^ N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma log_sum_le_lem_68 (𝒞 : Cone) {N C₀ : ℕ} (h : 𝒞.AuxNs597 N) (hC₀ : C₀ ≤ N) :
    Real.log (∑ f, mvpolyExpCoeffDef (𝒞.W f) (max (C₀ : ℝ) 0) + 1) ≤ N * (2 * N + 2) + N * N := by
  obtain ⟨_, _, _, _, _, _, hθ, hη, hΦ, _, _, _, hW, _⟩ := h
  have h_step_4308 : 0 ≤ max (C₀ : ℝ) 0 := le_max_right _ _
  have h_step_29946 : max (C₀ : ℝ) 0 ≤ N := max_le (by exact_mod_cast hC₀) (Nat.cast_nonneg _)
  have aux_sym_4200 : Real.exp (max (C₀ : ℝ) 0) ^ N ≤ Real.exp (N * N) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_step_29946 (Nat.cast_nonneg _))
  have hσ : ((N + 1 : ℕ) : ℝ) ^ Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N) :=
    pow_le_pow_right₀ (by simp) (by rw [Fintype.card_sum]; omega)
  have hP : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N) := by positivity
  have aux_sym_3753 : (1 : ℝ) ≤ Real.exp (N * N) := Real.one_le_exp (by positivity)
  have hsum : ∑ f, mvpolyExpCoeffDef (𝒞.W f) (max (C₀ : ℝ) 0) ≤
      N * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N))) := by
    calc ∑ f, mvpolyExpCoeffDef (𝒞.W f) (max (C₀ : ℝ) 0)
        ≤ ∑ _f : 𝒞.Φ, ((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N)) :=
          Finset.sum_le_sum fun f _ => (exp_card_le_of_mvpoly_lem_3 _ h_step_4308 (hW f).1 (hW f).2).trans
            (mul_le_mul hσ (mul_le_mul_of_nonneg_left aux_sym_4200 (Nat.cast_nonneg _)) (by positivity)
              hP)
      _ = Fintype.card 𝒞.Φ * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ) (by positivity)
  have aux_sym_1276 : N * ((N + 1) ^ (2 * N) * N) + 1 ≤ (N + 1) ^ (2 * N + 2) := by
    have hQ : 1 ≤ (N + 1) ^ (2 * N) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [pow_add]
    nlinarith
  have h_step_31322 : (N : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * N) + 1 ≤
      ((N + 1 : ℕ) : ℝ) ^ (2 * N + 2) := by
    exact_mod_cast aux_sym_1276
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ Real.exp N := by
    push_cast
    linarith [Real.add_one_le_exp (N : ℝ)]
  have hpos : 0 < ∑ f, mvpolyExpCoeffDef (𝒞.W f) (max (C₀ : ℝ) 0) + 1 := by
    linarith [Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => le_of_mvpoly_lem_31 (𝒞.W f)
      (max (C₀ : ℝ) 0)]
  have hfin : ∑ f, mvpolyExpCoeffDef (𝒞.W f) (max (C₀ : ℝ) 0) + 1 ≤
      Real.exp (N * (2 * N + 2) + N * N) := by
    calc ∑ f, mvpolyExpCoeffDef (𝒞.W f) (max (C₀ : ℝ) 0) + 1
        ≤ (N * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * N) + 1) * Real.exp (N * N) := by nlinarith
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N + 2) * Real.exp (N * N) :=
          mul_le_mul_of_nonneg_right h_step_31322 (Real.exp_pos _).le
      _ ≤ Real.exp N ^ (2 * N + 2) * Real.exp (N * N) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN1 _) (Real.exp_pos _).le
      _ = Real.exp (N * (2 * N + 2) + N * N) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          push_cast
          ring_nf
  calc Real.log (∑ f, mvpolyExpCoeffDef (𝒞.W f) (max (C₀ : ℝ) 0) + 1)
      ≤ Real.log (Real.exp (N * (2 * N + 2) + N * N)) := Real.log_le_log hpos hfin
    _ = _ := Real.log_exp _

private def auxDef_1197 (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

private lemma computable_lem_818 {b h : ℕ → ℕ} (hb : Computable b)
    (hh : Computable h) : Computable (auxDef_1197 b h) := by
  have add : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have c : ∀ k : ℕ, Computable fun _ : ℕ => k := fun k => Computable.const k
  have i : Computable fun n : ℕ => n := Computable.id
  exact add (mul (add (c 1) (mul (add (c 4) (mul (c 3) i)) i))
      (mul hh (add (mul (c 2) (mul i i)) (c 1))))
    (add (add (add (mul i i) (add (mul i (add (mul (c 2) i) (c 2))) (mul i i))) i) hb)

theorem aux_lem_7236 : auxDef_1769 := by
  rintro ⟨aux_sym_7528, h_step_9688, hBC⟩ ⟨h_step_34927, h_step_1316, h_step_34840⟩
  refine ⟨auxDef_1197 aux_sym_7528 h_step_34927, computable_lem_818 h_step_9688 h_step_1316, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize _ h_step_27621 _ h_step_9554
  have hC₂ := hBC N d C₀ h_step_27621 h_step_9554
  have h_step_28926 := h_step_34840 N d h_step_27621
  generalize h_step_47487 : (aux_sym_7528 N : ℝ) = C₂ at hC₂
  generalize h_step_51313 : (h_step_34927 N : ℝ) = C₃ at h_step_28926
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max (C₀ : ℝ) 0 := ⟨_, rfl⟩
  have h_step_4308 : 0 ≤ E := hE ▸ le_max_right _ _
  have h_step_20001 : C₀ ≤ E := hE ▸ le_max_left _ _
  obtain ⟨aux_sym_7144, h_step_41714⟩ : ∃ aux_sym_7144 : ℝ, aux_sym_7144 = ∑ f, mvpolyExpCoeffDef (𝒞.W f) E := ⟨_, rfl⟩
  have h_step_8370 : 0 ≤ aux_sym_7144 := h_step_41714 ▸ Finset.sum_nonneg fun f _ => le_of_mvpoly_lem_31 _ _
  have h_step_46413 : 0 ≤ Real.log (aux_sym_7144 + 1) := Real.log_nonneg (by linarith)
  have h_step_9963 : 0 ≤ (d : ℝ) * E := mul_nonneg (Nat.cast_nonneg _) h_step_4308
  obtain ⟨aux_sym_1872, aux_sym_6184⟩ : ∃ aux_sym_1872 : ℝ, aux_sym_1872 = d * E + Real.log (aux_sym_7144 + 1) + E := ⟨_, rfl⟩
  have h_step_19939 : 0 ≤ aux_sym_1872 := by rw [aux_sym_6184]; linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = d * E := ⟨_, rfl⟩
  have aux_sym_4786 : 0 ≤ T := hT ▸ h_step_9963
  obtain ⟨Hc, h_step_3871⟩ : ∃ Hc : ℝ, Hc = max C₃ 0 * (2 * T + 1) := ⟨_, rfl⟩
  have h_step_30118 : 0 ≤ Hc := h_step_3871 ▸ mul_nonneg (le_max_right _ _) (by linarith)
  obtain ⟨Cb, h_step_8670⟩ : ∃ Cb : ℝ, Cb = aux_sym_1872 + max C₂ 0 := ⟨_, rfl⟩
  have h_step_26401 : 0 ≤ Cb := by rw [h_step_8670]; linarith [le_max_right C₂ 0]
  obtain ⟨M, hM⟩ : ∃ M : ℕ,
      M = 1 + (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * d := ⟨_, rfl⟩
  have h_step_29946 : E ≤ N := by rw [hE]; exact max_le (by exact_mod_cast h_step_9554) (Nat.cast_nonneg _)
  have h_step_47446 : (d : ℝ) ≤ N := by exact_mod_cast h_step_27621
  have h_step_37246 : (d : ℝ) * E ≤ N * N := mul_le_mul h_step_47446 h_step_29946 h_step_4308 (Nat.cast_nonneg _)
  have hM' : (M : ℝ) ≤ ((1 + (4 + 3 * N) * N : ℕ) : ℝ) := by
    obtain ⟨_, _, _, _, _, _, h1, h2, h3, _⟩ := hsize
    rw [hM]
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul (by omega) h_step_27621) 1
  have h_step_48107 : Hc ≤ h_step_34927 N * (2 * (N * N) + 1) := by
    rw [h_step_3871, ← h_step_51313, max_eq_left (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by rw [hT]; linarith) (Nat.cast_nonneg _)
  have h_step_40431 : Cb ≤ N * N + (N * (2 * N + 2) + N * N) + N + aux_sym_7528 N := by
    have aux_sym_5417 : Real.log (aux_sym_7144 + 1) ≤ N * (2 * N + 2) + N * N := by
      rw [h_step_41714, hE]; exact log_sum_le_lem_68 𝒞 hsize h_step_9554
    rw [h_step_8670, aux_sym_6184, ← h_step_47487, max_eq_left (Nat.cast_nonneg _)]
    linarith
  have key : (M : ℝ) * Hc + Cb ≤ auxDef_1197 aux_sym_7528 h_step_34927 N := by
    have h := mul_le_mul hM' h_step_48107 h_step_30118 (Nat.cast_nonneg _)
    rw [auxDef_1197]
    push_cast at h ⊢
    linarith
  intro L L' _ _ _ _ _ t y D h_step_52168 hvalid hbdd h_step_14893 h_step_7003 aux_sym_2202 hG hA
  obtain ⟨hd', -, -, -, -, -, -⟩ := h_step_52168
  obtain ⟨h_step_23956, hθ, -, h_step_41509, -⟩ := hvalid
  obtain ⟨h_step_31479, aux_sym_10556, h_step_26289, sep, h_step_29387, aux_sym_9787, aux_sym_5053⟩ := hbdd
  have aux_sym_5952 : 0 ≤ numberFieldFinrankDef_40 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have h_step_40507 : finrank ℚ L ≤ d := le_trans (by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos) hd'
  have hB' := (hC₂ L' hd').1 D.aux_sym_6362 h_step_23956 h_step_31479 aux_sym_10556
  have hB := (hC₂ L h_step_40507).1 D.aux_sym_5344 hθ h_step_26289 sep
  obtain ⟨h_step_34560, h_step_47210⟩ := h_step_28926 L' hd' D.aux_sym_6362 h_step_23956
  obtain ⟨h_step_22721, hH⟩ := h_step_28926 L h_step_40507 D.aux_sym_5344 hθ
  have hL' : ∀ x : L', logHeight ![(1 : L'), x] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L'), x] ≤ T * (numberFieldFinrankDef_40 t + 1) := fun x hx => by
    rw [hT, hE]; exact aux_le_lem_4650 Module.finrank_pos hd' aux_sym_5952 hx
  have hL : ∀ x : L, logHeight ![(1 : L), x] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), x] ≤ T * (numberFieldFinrankDef_40 t + 1) := fun x hx => by
    rw [hT, hE]; exact aux_le_lem_4650 Module.finrank_pos h_step_40507 aux_sym_5952 hx
  have h_step_38478 : Real.exp C₀ ≤ Real.exp aux_sym_1872 := Real.exp_le_exp.mpr (by rw [aux_sym_6184]; linarith)
  have h_step_22910 : Real.exp (d * max (C₀ : ℝ) 0) ≤ Real.exp aux_sym_1872 :=
    Real.exp_le_exp.mpr (by rw [aux_sym_6184, ← hE]; linarith)
  have h_step_4260 : ∀ φ : L' →+* ℂ, ‖φ D.G‖ ≤ Real.exp aux_sym_1872 := by
    intro φ
    obtain ⟨f, hf⟩ := (aux_sym_9787 φ).1
    have hW : ‖φ (aeval (D.aux_sym_296 t y) (𝒞.W f))‖ ≤ aux_sym_7144 + 1 := by
      have h1 := norm_aeval_le_of_mvpoly_lem_4 (𝒞.W f) (D.aux_sym_296 t y) φ E
        (fun v => ((h_step_29387 φ).2 v).trans (Real.exp_le_exp.mpr h_step_20001))
      have h2 : mvpolyExpCoeffDef (𝒞.W f) E ≤ aux_sym_7144 := h_step_41714 ▸
        Finset.single_le_sum (fun f _ => le_of_mvpoly_lem_31 (𝒞.W f) E) (Finset.mem_univ f)
      linarith
    have hom : D.omega t y f * D.G = aeval (D.aux_sym_296 t y) (𝒞.W f) := div_mul_cancel₀ _ h_step_41509
    have aux_sym_8200 : ‖φ D.G‖ * Real.exp (-C₀) ≤ aux_sym_7144 + 1 := by
      calc ‖φ D.G‖ * Real.exp (-C₀) ≤ ‖φ D.G‖ * ‖φ (D.omega t y f)‖ :=
            mul_le_mul_of_nonneg_left hf (norm_nonneg _)
        _ = ‖φ (aeval (D.aux_sym_296 t y) (𝒞.W f))‖ := by rw [← hom, map_mul, norm_mul, mul_comm]
        _ ≤ aux_sym_7144 + 1 := hW
    calc ‖φ D.G‖ = ‖φ D.G‖ * Real.exp (-C₀) * Real.exp C₀ := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (aux_sym_7144 + 1) * Real.exp C₀ := mul_le_mul_of_nonneg_right aux_sym_8200 (Real.exp_pos _).le
      _ = Real.exp (Real.log (aux_sym_7144 + 1) + C₀) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp aux_sym_1872 := Real.exp_le_exp.mpr (by rw [aux_sym_6184]; linarith)
  have hm' := exp_coeff_le_of_intermediate_field_lem h_step_23956 aux_sym_5952 aux_sym_4786 hB' h_step_34560 (hL' _ h_step_14893)
    (fun φ => (norm_le_lem hd' (h_step_31479 φ)).trans h_step_22910)
  have hm := exp_coeff_le_of_intermediate_field_lem hθ aux_sym_5952 aux_sym_4786 hB h_step_22721 (hL _ h_step_7003)
    (fun φ => (norm_le_lem h_step_40507 (h_step_26289 φ)).trans h_step_22910)
  obtain ⟨prim, hprim, h_step_37814, h_step_1334⟩ := finrank_exp_le_of_intermediate_field_lem h_step_23956 aux_sym_5952 hB' h_step_47210 (hL' _ h_step_14893)
    (algebraMap L L' D.aux_sym_5344) (fun φ => (h_step_26289 (φ.comp (algebraMap L L'))).trans h_step_38478)
    (hL' _ (by rw [finrank_alg_hom_of_number_field_lem]; exact h_step_7003))
  have aux_sym_8976 := fun a => finrank_exp_le_of_intermediate_field_lem hθ aux_sym_5952 hB hH (hL _ h_step_7003) (D.s * t a)
    (norm_le_of_number_field_ring_hom_lem_6 fun φ => ((h_step_29387 φ).2 (Sum.inl a)).trans h_step_38478)
    (hL _ (by rw [← finrank_alg_hom_of_number_field_lem (M := L')]; exact aux_sym_2202 (Sum.inl a)))
  choose low h_step_46416 h_step_50715 h_step_47932 using aux_sym_8976
  have h_step_30432 := fun j => finrank_exp_le_of_intermediate_field_lem h_step_23956 aux_sym_5952 hB' h_step_47210 (hL' _ h_step_14893) (D.aux_sym_296 t y (Sum.inr j))
    (fun φ => ((h_step_29387 φ).2 (Sum.inr j)).trans h_step_38478) (hL' _ (aux_sym_2202 (Sum.inr j)))
  choose high h_step_3389 h_step_44100 h_step_31548 using h_step_30432
  obtain ⟨scale, h_step_2894, h_step_30537, h_step_4831⟩ :=
    finrank_exp_le_of_intermediate_field_lem h_step_23956 aux_sym_5952 hB' h_step_47210 (hL' _ h_step_14893) D.G h_step_4260 (hL' _ hG)
  have h_step_20222 := fun f => finrank_exp_le_of_intermediate_field_lem h_step_23956 aux_sym_5952 hB' h_step_47210 (hL' _ h_step_14893) (D.A f)
    (fun φ => (aux_sym_5053 φ f).trans h_step_38478) (hL' _ (hA f))
  choose aux_sym_4609 h_step_36936 h_step_18613 h_step_44213 using h_step_20222
  obtain ⟨r, hr⟩ : ∃ r : auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ, r =
      (Sum.elim (fun _ => (1 : ℚ)) (Sum.elim (fun k => (minpoly ℚ D.aux_sym_5344).coeff k)
        (Sum.elim (fun k => (minpoly ℚ D.aux_sym_6362).coeff k) (Sum.elim prim
          (Sum.elim (fun p : 𝒞.θ × Fin (finrank ℚ L) => low p.1 p.2)
            (Sum.elim (fun p : 𝒞.η × Fin (finrank ℚ L') => high p.1 p.2)
            (Sum.elim scale fun p : 𝒞.Φ × Fin (finrank ℚ L') => aux_sym_4609 p.1 p.2)))))) :
        auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ) := ⟨_, rfl⟩
  have h_step_50020 : ∀ l, |(r l : ℝ)| ≤ Real.exp Cb ∧ logHeight₁ (r l) ≤ Hc * (numberFieldFinrankDef_40 t + 1) := by
    subst h_step_8670 h_step_3871
    intro l
    rcases l with u | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩ <;>
      simp only [hr, Sum.elim_inl, Sum.elim_inr] <;> rw [← aux_eq_lem_11716]
    · refine ⟨?_, ?_⟩
      · simpa using Real.one_le_exp (by linarith [le_max_right C₂ 0] : 0 ≤ aux_sym_1872 + max C₂ 0)
      · rw [aux_eq_lem_11716, logHeight₁_one]
        exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (by linarith)
    · exact hm k
    · exact hm' k
    · exact ⟨h_step_37814 k, h_step_1334 k⟩
    · exact ⟨h_step_50715 a k, h_step_47932 a k⟩
    · exact ⟨h_step_44100 j k, h_step_31548 j k⟩
    · exact ⟨h_step_30537 k, h_step_4831 k⟩
    · exact ⟨h_step_18613 f k, h_step_44213 f k⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ l, ((r l).den : ℤ) := ⟨_, rfl⟩
  have aux_sym_1930 : 0 < n := hn ▸ Finset.prod_pos fun l _ => by exact_mod_cast (r l).den_pos
  have hint : ∀ l, ∃ z : ℤ, (z : ℚ) = r l * n := by
    intro l
    obtain ⟨m, hm⟩ : ((r l).den : ℤ) ∣ n := hn ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    refine ⟨(r l).num * m, ?_⟩
    rw [hm]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ,
      ∀ l, (ζ (Sum.inl (true, l)) : ℚ) = r l * n := by
    choose z hz using hint
    exact ⟨Sum.elim (fun p => z p.2) 0, fun l => hz l⟩
  have hden : ζ (den true) = n := by
    have h := hζ (Sum.inl ())
    rw [hr] at h
    simp only [Sum.elim_inl, one_mul] at h
    exact_mod_cast h
  have hK : ∀ (K : Type) [Field K] [CharZero K] (l : auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L')),
      (ζ (Sum.inl (true, l)) : K) / n = (r l : K) := fun K _ _ l => aux_eq_lem_5721 aux_sym_1930.ne' (hζ l)
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hden]; exact aux_sym_1930
  · rw [hden]
    exact finrank_eq_of_intermediate_field_number_field_lem h_step_23956 n _ fun k => (hK ℚ _).trans (by simp [hr])
  · rw [hden]
    exact finrank_eq_of_intermediate_field_number_field_lem hθ n _ fun k => (hK ℚ _).trans (by simp [hr])
  · rw [hden]; exact aux_sym_6732 hprim fun k => (hK L' _).trans (by simp [hr])
  · intro a; rw [hden]; exact aux_sym_6732 (h_step_46416 a) fun k => (hK L _).trans (by simp [hr])
  · intro j; rw [hden]; exact aux_sym_6732 (h_step_3389 j) fun k => (hK L' _).trans (by simp [hr])
  · rw [hden]; exact aux_sym_6732 h_step_2894 fun k => (hK L' _).trans (by simp [hr])
  · intro f; rw [hden]; exact aux_sym_6732 (h_step_36936 f) fun k => (hK L' _).trans (by simp [hr])
  · rw [hden, hn]
    push_cast
    rw [Real.log_prod fun l _ => by exact_mod_cast (r l).den_pos.ne']
    have hcard : (Fintype.card (auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
      rw [hM]; exact_mod_cast card_le_lem_260 𝒞 h_step_40507 hd'
    have h_step_55315 : 0 ≤ Hc * (numberFieldFinrankDef_40 t + 1) := mul_nonneg h_step_30118 (by linarith)
    calc ∑ l, Real.log ((r l).den : ℝ) ≤ ∑ _l : auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L'),
          Hc * (numberFieldFinrankDef_40 t + 1) := Finset.sum_le_sum fun l _ => by
            refine le_trans ?_ (h_step_50020 l).2
            rw [Rat.logHeight₁_eq_log_max]
            exact Real.log_le_log (by exact_mod_cast (r l).den_pos)
              (by exact_mod_cast le_max_right _ _)
      _ = Fintype.card (auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L')) *
          (Hc * (numberFieldFinrankDef_40 t + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ M * (Hc * (numberFieldFinrankDef_40 t + 1)) := mul_le_mul_of_nonneg_right hcard h_step_55315
      _ ≤ (M * Hc + Cb) * (numberFieldFinrankDef_40 t + 1) := by nlinarith
      _ ≤ auxDef_1197 aux_sym_7528 h_step_34927 N * (numberFieldFinrankDef_40 t + 1) :=
          mul_le_mul_of_nonneg_right key (by linarith)
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · have hc : c = true := hl
      subst hc
      have h1 : (ζ (Sum.inl (true, l)) : ℝ) = (r l : ℝ) * n := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hζ l)
        push_cast at this
        exact this
      have hnR : (0 : ℝ) < n := by exact_mod_cast aux_sym_1930
      have h_step_36310 : 0 ≤ (M : ℝ) * Hc := mul_nonneg (Nat.cast_nonneg _) h_step_30118
      rw [h1, hden, abs_mul, abs_of_pos hnR, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((h_step_50020 l).1.trans (Real.exp_le_exp.mpr (by linarith))) hnR.le
    · exact (hl : False).elim

end aux_sym_5167.aux_sym_6953
