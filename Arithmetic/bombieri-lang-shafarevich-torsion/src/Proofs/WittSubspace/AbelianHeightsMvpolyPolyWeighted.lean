module
public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

private def IsMvpolyPolyWeightedHomogEqZeroPred6 (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (polynomialRingsDef_156 g M) k →
    (∀ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      IsMatrixHasSumSumExistsPred g L (ρ * k) (fun τ => aeval (matrixDef_870 σ ζ τ) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → aeval (matrixDef_196 M τ) G = 0

private abbrev MatrixStruct94 (g M : ℕ) : Type :=
  {p : (CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) × (CoreArithmeticNs3768 g M → ℂ) //
    ∀ c, p.2 c ^ (8 * M ^ 2) = 1}

private theorem witt_subspace_eq_of_matrix_lem_32 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixDef_870 (Equiv.refl (CoreArithmeticNs3768 g M)) (fun _ => 1) τ = matrixDef_196 M τ := by
  funext x
  cases x <;> simp [matrixDef_870, matrixDef_196]

private theorem witt_subspace_prop_of_matrix_lem {g L : ℕ} {t t' : ℝ}
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : t' ≤ t) (hF : IsMatrixHasSumSumExistsPred g L t F) :
    IsMatrixHasSumSumExistsPred g L t' F := by
  obtain ⟨a, ha, hs⟩ := hF
  exact ⟨a, fun T hT => ⟨(ha T hT).1, h.trans (ha T hT).2⟩, hs⟩

private theorem weighted_homog_prop_of_mvpoly_poly_lem {g M k : ℕ}
    {G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g M ⊕ Frame g M) G).IsWeightedHomogeneous
      (polynomialRingsDef_156 g M) k := by
  rw [← G.support_sum_monomial_coeff, map_sum]
  simp_rw [rename_monomial]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
  simp [polynomialRingsDef_156]

private theorem witt_subspace_prop_lem_404 {g M L : ℕ} {ρ : ℝ} (h : IsMvpolyPolyWeightedHomogEqZeroPred6 g M L ρ) :
    IsMvpolyPolyMatrixEqZeroPred g M L ρ := by
  intro k G hk hG matrix_linear_eq_lem_5150 τ hτ
  have e : ∀ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (fun τ => aeval (matrixDef_870 σ ζ τ)
        (rename (Sum.inl : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g M ⊕ Frame g M) G)) =
        fun τ => eval (fun c => ζ c * matrixDef_668 M τ (σ c)) G := by
    intro σ ζ
    funext τ
    rw [aeval_rename]
    rfl
  have core_arithmetic_eq_lem_15176 := h k _ hk (weighted_homog_prop_of_mvpoly_poly_lem hG)
    (fun σ ζ hζ => by rw [e σ ζ]; exact matrix_linear_eq_lem_5150 σ ζ hζ) τ hτ
  rw [aeval_rename] at core_arithmetic_eq_lem_15176
  exact core_arithmetic_eq_lem_15176

private theorem witt_subspace_eq_lem_3222 {M L : ℕ} : IsMvpolyPolyWeightedHomogEqZeroPred6 0 M L 1 := by
  intro k G hk _ matrix_linear_eq_lem_5150 τ hτ
  obtain ⟨a, ha, hsum⟩ := matrix_linear_eq_lem_5150 (Equiv.refl _) (fun _ => 1) (fun _ => one_pow _)
  have hz : ∀ T, a T = 0 := by
    intro T
    by_contra hT
    have ht := (ha T hT).2
    simp only [sumDef_70, Finset.univ_eq_empty, Finset.sum_empty, Int.cast_zero,
      one_mul] at ht
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 : HasSum (fun T : matrixDef_580 0 → ℤ => a T *
      exp (2 * Real.pi * I * (∑ p : matrixDef_580 0, (T p : ℂ) * τ p.1.1 p.1.2) / L)) 0 := by
    simp [hz]
  have core_arithmetic_eq_lem_15176 : aeval (matrixDef_870 (Equiv.refl _) (fun _ => 1) τ) G = 0 := (hsum τ hτ).unique h0
  rwa [witt_subspace_eq_of_matrix_lem_32] at core_arithmetic_eq_lem_15176

private theorem witt_subspace_lt_lem_82 {g M : ℕ} (hM : 0 < M) : Finite (MatrixStruct94 g M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  let e : MatrixStruct94 g M → (CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) ×
      (CoreArithmeticNs3768 g M → (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset) :=
    fun p => (p.1.1, fun c => ⟨p.1.2 c, by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]; exact p.2 c⟩)
  refine Finite.of_injective e ?_
  rintro ⟨⟨σ, ζ⟩, hζ⟩ ⟨⟨σ', ζ'⟩, hζ'⟩ h_zmod_eq_hyp_14
  simp only [e, Prod.mk.injEq] at h_zmod_eq_hyp_14
  obtain ⟨h1, h2⟩ := h_zmod_eq_hyp_14
  subst h1
  have : ζ = ζ' := funext fun c => congrArg Subtype.val (congrFun h2 c)
  subst this
  rfl

private theorem det_norm_eq_of_matrix_lem_8 (h_step_hyp_19088 : IsMatrixDetMemPred8) (hI : IsMatrixDetNormMemPred) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {h : ℂ}
    (hh : h ^ 2 = (matrixMatrixDef_46 γ τ).det) {k : ℕ} {x y : ℂ} (hxy : x = h ^ k * y) :
    ‖x‖ * ((matrixMatrixDef_50 γ τ).map Complex.im).det ^ ((k : ℝ) / 4) =
      ‖y‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4) := by
  have hd : (matrixMatrixDef_46 γ τ).det ≠ 0 :=
    (h_step_hyp_19088 g γ hγ τ hτ).1.ne_zero
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    rintro rfl
    exact hd (by rw [← hh]; ring)
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr infPlaceFinPlaceDiscrDef
  have hnd : ‖(matrixMatrixDef_46 γ τ).det‖ = ‖h‖ ^ 2 := by rw [← hh, norm_pow]
  have hY : 0 ≤ (τ.map Complex.im).det := hτ.2.det_pos.le
  have deriv_coeff_nat_deg_le_lem_6 : ((‖h‖ ^ 2) ^ 2) ^ ((k : ℝ) / 4) = ‖h‖ ^ k := by
    rw [← pow_mul, ← Real.rpow_natCast (‖h‖) (2 * 2), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (‖h‖) k]
    congr 1
    push_cast
    ring
  rw [hI g γ hγ τ hτ, hnd, hxy, norm_mul, norm_pow, Real.div_rpow hY (by positivity), deriv_coeff_nat_deg_le_lem_6]
  field_simp

private theorem witt_subspace_exists_lem_148 (h_step_hyp_10942 : IsMvpolyPolyMatrixExistsPred120) (h_lt_hyp_1882 : IsMvpolyPolyContEqPred)
    (h_step_hyp_19088 : IsMatrixDetMemPred8) (hI : IsMatrixDetNormMemPred) (hR : IsMatrixExistsPred182)
    (hMax : IsContMatrixNormExistsPred)
    (h_eq_hyp_8652 : IsMatrixExistsPred42) (h_step_hyp_38564 : IsMvpolyPolyWeightedHomogExistsPred10) {g M L : ℕ} (hM2 : 2 ∣ M)
    (prop_fld_1538 : 0 < M) (h_le_hyp_4022 : 0 < L) {ρ' : ℝ} (h_step_hyp_34084 : IsMvpolyPolyMatrixEqZeroPred g M L ρ') :
    ∃ ρ, IsMvpolyPolyWeightedHomogEqZeroPred6 (g + 1) M L ρ := by
  obtain ⟨mvpoly_poly_fld_6, hs⟩ := h_step_hyp_38564 g M L hM2 prop_fld_1538 h_le_hyp_4022 ρ' h_step_hyp_34084
  obtain ⟨c, hc, h_step_hyp_26672⟩ := hR (g + 1)
  obtain ⟨ρ₀, h₀⟩ := h_eq_hyp_8652 (g + 1) L c h_le_hyp_4022 hc
  refine ⟨max mvpoly_poly_fld_6 ρ₀, fun k G hk hG matrix_linear_eq_lem_5150 τ hτ => ?_⟩
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_hyp_39018 : ∀ (σ : CoreArithmeticNs3768 (g + 1) M ≃ CoreArithmeticNs3768 (g + 1) M)
      (ζ : CoreArithmeticNs3768 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      IsMatrixHasSumSumExistsPred (g + 1) L (mvpoly_poly_fld_6 * k) (fun τ => aeval (matrixDef_870 σ ζ τ) G) :=
    fun σ ζ hζ => witt_subspace_prop_of_matrix_lem
      (mul_le_mul_of_nonneg_right (le_max_left _ _) core_arithmetic_exists_lem_758) (matrix_linear_eq_lem_5150 σ ζ hζ)
  have := witt_subspace_lt_lem_82 (g := g + 1) prop_fld_1538
  let j₀ : MatrixStruct94 (g + 1) M := ⟨(Equiv.refl _, fun _ => 1), fun _ => one_pow _⟩
  have : Nonempty (MatrixStruct94 (g + 1) M) := ⟨j₀⟩
  let F : MatrixStruct94 (g + 1) M → Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ :=
    fun i τ => aeval (matrixDef_870 i.1.1 i.1.2 τ) G
  obtain ⟨i, τ₀, h_step_hyp_15398, h_step_hyp_18764, hmax⟩ := hMax (g + 1) c ((k : ℝ) / 4) (MatrixStruct94 (g + 1) M) F hc
    (by positivity) h_step_hyp_26672 (fun i => h_lt_hyp_1882 _ _ _ _ _)
    (fun γ hγ i => by
      obtain ⟨σ', ζ', hζ', hT⟩ := h_step_hyp_10942 (g + 1) M hM2 prop_fld_1538 γ hγ i.1.1 i.1.2 i.2
      refine ⟨⟨(σ', ζ'), hζ'⟩, fun τ hτ => ?_⟩
      obtain ⟨h, hh, hG'⟩ := hT τ hτ
      exact det_norm_eq_of_matrix_lem_8 h_step_hyp_19088 hI hγ hτ hh (hG' k G hG))
    (fun ε hε => by
      obtain ⟨R, hR'⟩ := hs c hc k G hk hG h_step_hyp_39018 ε hε
      exact ⟨R, fun i τ hτ h_step_hyp_57574 h_step_hyp_34356 => hR' i.1.1 i.1.2 i.2 τ hτ h_step_hyp_57574 h_step_hyp_34356⟩)
  have witt_subspace_eq_zero_lem_174 : F i τ₀ = 0 :=
    h₀ k (F i) τ₀ hk (witt_subspace_prop_of_matrix_lem
      (mul_le_mul_of_nonneg_right (le_max_right _ _) core_arithmetic_exists_lem_758) (matrix_linear_eq_lem_5150 i.1.1 i.1.2 i.2)) h_step_hyp_15398 h_step_hyp_18764
      (fun τ hτ => hmax i τ hτ)
  have hle := hmax j₀ τ hτ
  rw [witt_subspace_eq_zero_lem_174, norm_zero, zero_mul] at hle
  have hpos : 0 < (τ.map Complex.im).det ^ ((k : ℝ) / 4) :=
    Real.rpow_pos_of_pos hτ.2.det_pos _
  have hn : ‖F j₀ τ‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (F j₀ τ)]) (norm_nonneg _)
  have core_arithmetic_eq_lem_15176 := norm_eq_zero.mp hn
  simpa [F, j₀, witt_subspace_eq_of_matrix_lem_32] using core_arithmetic_eq_lem_15176

theorem witt_subspace_exists_lem_92 : IsWittSubspaceEqPred486 := by
  intro h_step_hyp_10942 h_lt_hyp_1882 h_step_hyp_19088 hI hR hMax h_eq_hyp_8652 h_step_hyp_38564 g M hM2 prop_fld_1538 L h_le_hyp_4022
  have key : ∀ g : ℕ, ∃ ρ, IsMvpolyPolyWeightedHomogEqZeroPred6 g M L ρ := by
    intro g
    induction g with
    | zero => exact ⟨1, witt_subspace_eq_lem_3222⟩
    | succ g ih =>
      obtain ⟨ρ', h'⟩ := ih
      exact witt_subspace_exists_lem_148 h_step_hyp_10942 h_lt_hyp_1882 h_step_hyp_19088 hI hR hMax h_eq_hyp_8652 h_step_hyp_38564 hM2 prop_fld_1538 h_le_hyp_4022
        (witt_subspace_prop_lem_404 h')
  obtain ⟨ρ, hρ⟩ := key g
  exact ⟨ρ, fun k G hk hG matrix_linear_eq_lem_5150 => hρ k G hk hG matrix_linear_eq_lem_5150⟩

end Arithmetic2.AbelianHeights
