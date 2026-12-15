import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs2206.T
open Matrix Complex MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem matrix_eq_lem_460 (A B : AbelianHeightsNs14 G ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem core_arithmetic_lt_lem_194 : toC (1 : AbelianHeightsNs14 G ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 G ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_eq_lem_1702 : combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 G ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem core_arithmetic_eq_lem_248 (T : ArtinGaloisNs1088 G) : artinGaloisDef_1512 1 T = T := by
  rw [artinGaloisDef_1512, show (1 : AbelianHeightsNs14 G ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 from core_arithmetic_lt_lem_194.trans fromBlocks_one.symm,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem abs_le_of_sum_lem {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A : M) : b * (a * A * b) * a = A := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
theorem matrix_det_eq_zero_lem_2 {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A B : M) : a * A * b * (a * B * b) = a * (A * B) * b := by
  rw [mul_assoc (a * A), ← mul_assoc b, ← mul_assoc b, h, one_mul, ← mul_assoc, mul_assoc a]

theorem matrix_linear_mem_of_submodule_lem_222 {K : Type} [Field K] {s : Set (AbelianHeightsNs14 G K)} {U : Submodule K (AbelianHeightsNs14 G K)} (a b : AbelianHeightsNs14 G K)
    (h : ∀ A ∈ s, a * A * b ∈ U) {X : AbelianHeightsNs14 G K} (hX : X ∈ Submodule.span K s) : a * X * b ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeftRight K (a, b)))).2 h hX

theorem matrix_linear_mem_lem_1360 {𝔩 h_step_hyp_27536 : Lie G} {a b : AbelianHeightsNs14 G ℚ} (h : ∀ A ∈ 𝔩, a * A * b ∈ h_step_hyp_27536) {X : AbelianHeightsNs14 G ℂ} (hX : X ∈ core_arithmetic_le_lem 𝔩) :
    toC a * X * toC b ∈ core_arithmetic_le_lem h_step_hyp_27536 := matrix_linear_mem_of_submodule_lem_222 _ _ (by
  rintro _ ⟨A, hA, rfl⟩
  exact Submodule.subset_span ⟨_, h A hA, by rw [matrix_eq_lem_460, matrix_eq_lem_460]⟩) hX

theorem det_eq_lem_210 {α : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) : IsMatrixLinearMemPred2 α⁻¹ ∧ α * α⁻¹ = 1 ∧ α⁻¹ * α = 1 := by
  have h1 := SymplecticGroup.symplectic_det h.1
  refine ⟨⟨?_, fun j => ?_⟩, mul_nonsing_inv _ h1, nonsing_inv_mul _ h1⟩
  · exact SymplecticGroup.coe_inv' (⟨α, h.1⟩ : symplecticGroup (Fin (g + r)) ℚ) ▸ Subtype.property _
  · conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ h1, one_mulVec]

theorem matrix_linear_prop_lem_692 {α A : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) (hA : IsTensorLiouvilleExistsPred10 A) : IsTensorLiouvilleExistsPred10 (α * A * α⁻¹) := by
  obtain ⟨h1, h2, -⟩ := det_eq_lem_210 h
  obtain ⟨h3, c, h4⟩ := hA
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h1.2, h4, mulVec_smul, h.2]⟩
  have h5 := SymplecticGroup.mem_iff'.1 h.1
  have core_arithmetic_eq_lem_23628 : αᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * α⁻¹ := by
    conv_rhs => rw [← h5, mul_assoc, h2, mul_one]
  have h7 : J (Fin (g + r)) ℚ * α = α⁻¹ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← h5, mul_assoc, ← mul_assoc, ← transpose_mul, h2, transpose_one, one_mul]
  have h_dvd_hyp_98 := congrArg (fun X => α⁻¹ᵀ * X * α⁻¹) h3
  simp only [mul_add, add_mul, mul_zero, zero_mul] at h_dvd_hyp_98
  rw [PolynomialRingsNs660, transpose_mul, transpose_mul, mul_assoc, mul_assoc, core_arithmetic_eq_lem_23628, ← mul_assoc (J _ _), ← mul_assoc (J _ _), h7, ← h_dvd_hyp_98]
  simp only [mul_assoc]

theorem matrix_linear_eq_of_ideal_lem {A : AbelianHeightsNs14 G ℂ} (h : A.det ≠ 0) (B : Matrix (artinGaloisDef_1040 G) (Fin G) ℂ) : A⁻¹ * (A * B) = B ∧ A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit, mul_nonsing_inv _ h.isUnit, Matrix.one_mul]
  exact ⟨rfl, rfl⟩

theorem matrix_linear_eq_of_det_lem_30 {T T' : ArtinGaloisNs1088 (g + r)} (h : (matrixLinearDef_1116 T).det ≠ 0) (h' : (matrixLinearDef_1116 T').det ≠ 0) {a : AbelianHeightsNs14 (g + r) ℂ}
    (H : matrixLinearDef_1292 T' * a = a * matrixLinearDef_1292 T) : ∃ Y : ArtinGaloisNs1088 (g + r), a * matrixDef_106 T = matrixDef_106 T' * Y := by
  have h1 : ∀ T : ArtinGaloisNs1088 (g + r), matrixDef_106 T = matrixLinearDef_1116 T * fromRows (1 : ArtinGaloisNs1088 (g + r)) (0 : ArtinGaloisNs1088 (g + r)) := fun T => by
    rw [matrixLinearDef_1116, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have h2 : matrixLinearDef_1292 T * matrixDef_106 T = I • matrixDef_106 T := by
    rw [matrixLinearDef_1292, h1, Matrix.mul_assoc, (matrix_linear_eq_of_ideal_lem h _).1, Matrix.mul_assoc, ← Matrix.mul_smul]
    congr 1
    ext (i | i) j <;> simp [fromBlocks_mul_fromRows]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (artinGaloisDef_1040 (g + r)) (Fin (g + r)) ℂ, a * matrixDef_106 T = matrixLinearDef_1116 T' * Y := ⟨_, (matrix_linear_eq_of_ideal_lem h' _).2.symm⟩
  have h3 : (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) * Y = I • Y := by
    have := congrArg (· * matrixDef_106 T) H
    simp only [Matrix.mul_assoc] at this
    rw [h2, Matrix.mul_smul, hY, matrixLinearDef_1292, Matrix.mul_assoc, (matrix_linear_eq_of_ideal_lem h' _).1, Matrix.mul_assoc,
      ← Matrix.mul_smul] at this
    rw [← (matrix_linear_eq_of_ideal_lem h' (I • Y)).1, ← this, (matrix_linear_eq_of_ideal_lem h' _).1]
  refine ⟨Y.toRows₁, ?_⟩
  have h4 : Y.toRows₂ = 0 := by
    rw [← fromRows_toRows Y, fromBlocks_mul_fromRows] at h3
    ext i j
    have := congrFun (congrFun h3 (.inr i)) j
    simpa [neg_eq_iff_add_eq_zero, ← two_mul] using this
  rw [hY, h1, Matrix.mul_assoc, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, ← h4, fromRows_toRows]

theorem finrank_submodule_le_lem_26 {T T' : ArtinGaloisNs1088 (g + r)} (h : (matrixLinearDef_1116 T).det ≠ 0) (h' : (matrixLinearDef_1116 T').det ≠ 0) {a b : AbelianHeightsNs14 (g + r) ℚ} (matrixLinearDef_184 : a * b = 1)
    (H : matrixLinearDef_1292 T' * toC a = toC a * matrixLinearDef_1292 T) (H' : matrixLinearDef_1292 T * toC b = toC b * matrixLinearDef_1292 T') {𝔩 h_step_hyp_27536 : Lie (g + r)}
    (hl : ∀ A ∈ h_step_hyp_27536, b * A * a ∈ 𝔩) : finrankDef_12 h_step_hyp_27536 T' ≤ finrankDef_12 𝔩 T := by
  obtain ⟨Y, hY⟩ := matrix_linear_eq_of_det_lem_30 h h' H
  obtain ⟨Y', hY'⟩ := matrix_linear_eq_of_det_lem_30 h' h H'
  obtain ⟨k, hk⟩ : ∃ k : ArtinGaloisNs1088 (g + r), matrixDef_792 T' * toC a = k * matrixDef_792 T := by
    have h1 : matrixDef_792 T' * toC a * matrixDef_106 T = 0 := by
      rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, matrixDef_792, matrixDef_106, fromCols_mul_fromRows]; simp
    generalize matrixDef_792 T' * toC a = M at h1
    refine ⟨M.toCols₁, ?_⟩
    rw [← fromCols_toCols M, matrixDef_106, fromCols_mul_fromRows, Matrix.mul_one] at h1
    rw [matrixDef_792, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h1, fromCols_toCols]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    (Submodule.finrank_map_le (LinearMap.mulLeftRight ℂ (k, Y')) _)
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨_, hl A hA, rfl⟩, ?_⟩
  show k * (matrixDef_792 T * toC (b * A * a) * matrixDef_106 T) * Y' = matrixDef_792 T' * toC A * matrixDef_106 T'
  conv_rhs => rw [← abs_le_of_sum_lem matrixLinearDef_184 A, matrix_eq_lem_460, matrix_eq_lem_460, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_assoc _ (toC b), hY']
  simp only [Matrix.mul_assoc]

theorem matrix_linear_mem_lem_704 (h5 : IsMatrixLinearIffPred6) {T T' : ArtinGaloisNs1088 (g + r)} (hT : T' ∈ absDef_574 g r) {a b : AbelianHeightsNs14 (g + r) ℚ} (matrixLinearDef_184 : a * b = 1)
    (poly_prop_of_coeff_lem_4 : b * a = 1) (H : matrixLinearDef_1292 T = toC b * matrixLinearDef_1292 T' * toC a) {𝔲 : Sub r} (hu : ∀ A ∈ subsetEqualIndicator g 𝔲, a * A * b = A) :
    ∀ A ∈ tensorLiouvilleDef_70 𝔲 T, a * A * b ∈ tensorLiouvilleDef_70 𝔲 T' := by
  let 𝔨 : Lie (g + r) :=
    { (tensorLiouvilleDef_70 𝔲 T').toSubmodule.comap (LinearMap.mulLeftRight ℚ (a, b)) with
      lie_mem' := fun {A B} (hA : a * A * b ∈ tensorLiouvilleDef_70 𝔲 T') (hB : a * B * b ∈ tensorLiouvilleDef_70 𝔲 T') => by
        have := (tensorLiouvilleDef_70 𝔲 T').lie_mem hA hB
        rw [Ring.lie_def, matrix_det_eq_zero_lem_2 poly_prop_of_coeff_lem_4, matrix_det_eq_zero_lem_2 poly_prop_of_coeff_lem_4, ← sub_mul, ← mul_sub] at this
        exact this }
  refine (sup_le (sInf_le ?_) fun A hA => ?_ : tensorLiouvilleDef_70 𝔲 T ≤ 𝔨)
  · show matrixLinearDef_1292 T ∈ core_arithmetic_le_lem 𝔨
    rw [H]
    refine matrix_linear_mem_lem_1360 (fun A hA => ?_) ((h5 g r).2.2 T' hT).1.2.2
    show a * (b * A * a) * b ∈ tensorLiouvilleDef_70 𝔲 T'
    rw [abs_le_of_sum_lem matrixLinearDef_184]
    exact (le_sup_left : submoduleDef_14 T' ≤ _) hA
  · show a * A * b ∈ tensorLiouvilleDef_70 𝔲 T'
    rw [hu A hA]
    exact (le_sup_right : subsetEqualIndicator g 𝔲 ≤ _) hA

theorem matrix_linear_eq_lem_3842 (h1 : IsMatrixLinearIffPred110) (h2 : IsMatrixLinearIffPred122) (h4 : IsDetIffPred6) (h5 : IsMatrixLinearIffPred6) : IsMatrixLinearMemPred62 := by
  intro g r α hα
  obtain ⟨hβ, matrixLinearDef_184, poly_prop_of_coeff_lem_4⟩ := det_eq_lem_210 hα
  have sum_ne_zero_lem_32 : toC α * toC α⁻¹ = 1 := by rw [← matrix_eq_lem_460, matrixLinearDef_184, core_arithmetic_lt_lem_194]
  have prop_fld_164 : toC α⁻¹ * toC α = 1 := by rw [← matrix_eq_lem_460, poly_prop_of_coeff_lem_4, core_arithmetic_lt_lem_194]
  have hg : ∀ T ∈ absDef_574 g r, artinGaloisDef_1512 α T ∈ absDef_574 g r ∧ matrixLinearDef_1292 (artinGaloisDef_1512 α T) = toC α * matrixLinearDef_1292 T * toC α⁻¹ := fun T hT =>
    ⟨((h4 g r T hT).2.2.2 α hα).1, by rw [((h4 g r T hT).2.2.2 α hα).2.1, inv_eq_right_inv sum_ne_zero_lem_32]⟩
  obtain ⟨γ, hγ, b, c, -, he⟩ := (((h2 g r).1 ℚ).1 α).1 hα
  have h_le_hyp_4608 := (((h2 g r).1 ℚ).2.2 γ hγ b c).2.2
  rw [← he] at h_le_hyp_4608
  have hu : ∀ 𝔲 : Sub r, ∀ A ∈ subsetEqualIndicator g 𝔲, α * A * α⁻¹ = A := fun 𝔲 A hA => by
    obtain ⟨S, -, rfl⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    rw [h_le_hyp_4608 0 0 0 S (by simp [PolynomialRingsNs660]), mul_assoc, matrixLinearDef_184, mul_one]
    simp [matrixLinearDef_962]
  have hu' : ∀ 𝔲 : Sub r, ∀ A ∈ subsetEqualIndicator g 𝔲, α⁻¹ * A * α = A := fun 𝔲 A hA => by
    conv_lhs => rw [← hu 𝔲 A hA, abs_le_of_sum_lem poly_prop_of_coeff_lem_4]
  have hp : ∀ A, IsTensorLiouvilleExistsPred10 A → artin_galois_mem_lem_1100 (α * A * α⁻¹) = γ * artin_galois_mem_lem_1100 A * γ⁻¹ := by
    rintro A ⟨a1, t, a2⟩
    obtain ⟨a, v, S, a3, -, rfl⟩ := ((h1 g r).2.1 ℚ A (-t)).1 ⟨a1, by simpa using a2⟩
    rw [h_le_hyp_4608 _ a v S a3, mul_assoc, matrixLinearDef_184, mul_one, ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1,
      ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1]
  have val_lt_lem_128 : ∀ 𝔩 h_step_hyp_27536 : Lie (g + r), CoreArithmeticNs3204 α 𝔩 h_step_hyp_27536 ↔ (∀ A ∈ 𝔩, α * A * α⁻¹ ∈ h_step_hyp_27536) ∧ ∀ A ∈ h_step_hyp_27536, α⁻¹ * A * α ∈ 𝔩 :=
    fun 𝔩 h_step_hyp_27536 => ⟨fun h => ⟨fun A hA => (h A).1 hA, fun A hA => (h _).2 ((abs_le_of_sum_lem matrixLinearDef_184 A).symm ▸ hA)⟩,
      fun h A => ⟨h.1 A, fun hA => abs_le_of_sum_lem poly_prop_of_coeff_lem_4 A ▸ h.2 _ hA⟩⟩
  refine ⟨hβ, fun 𝔲 => (val_lt_lem_128 _ _).2 ⟨fun A hA => (hu 𝔲 A hA).symm ▸ hA, fun A hA => (hu' 𝔲 A hA).symm ▸ hA⟩,
    fun 𝔲 T hT => (val_lt_lem_128 _ _).2 ⟨matrix_linear_mem_lem_704 h5 (hg T hT).1 matrixLinearDef_184 poly_prop_of_coeff_lem_4 (by rw [(hg T hT).2, abs_le_of_sum_lem prop_fld_164]) (hu 𝔲),
      matrix_linear_mem_lem_704 h5 hT poly_prop_of_coeff_lem_4 matrixLinearDef_184 (hg T hT).2 (hu' 𝔲)⟩, fun 𝔩 h_step_hyp_27536 hc => ?_⟩
  obtain ⟨c1, c2⟩ := (val_lt_lem_128 _ _).1 hc
  have par : (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) → ∀ A ∈ h_step_hyp_27536, IsTensorLiouvilleExistsPred10 A := fun h A hA => abs_le_of_sum_lem matrixLinearDef_184 A ▸ matrix_linear_prop_lem_692 hα (h _ (c2 A hA))
  refine ⟨?_, fun A hA hP => ⟨c1 A hA.1, ?_⟩, fun T hT => ⟨fun h => ⟨(hg T hT).1, par h.2.1, fun A hA => ?_⟩,
    fun h => ⟨(hg T hT).1, par h.2.1, (hg T hT).2 ▸ matrix_linear_mem_lem_1360 c1 h.2.2⟩, Set.Subset.antisymm ?_ fun T' hT' => ?_, ?_⟩⟩
  · rintro δ rfl N ⟨δ', d1, d2⟩
    obtain ⟨P, hP⟩ := (h2 g r).2.1
    have d3 : MatrixLinearNs1276 δ := fun j => funext fun i => by
      have := congrFun (hα.2 j) i
      simp only [low, mulVec_single_one, col_apply, combinatoricsGraphDef_32, map_apply, Pi.single_apply] at this ⊢
      exact_mod_cast this
    have core_arithmetic_le_lem_3474 : combinatoricsGraphDef_32 δ⁻¹.1 = (combinatoricsGraphDef_32 δ.1)⁻¹ := (inv_eq_right_inv (by
      rw [← matrix_eq_lem_772, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, matrix_eq_lem_1702])).symm
    refine ⟨δ' * δ⁻¹, (hP _).1 (mul_mem ((hP _).2 d1) (inv_mem ((hP _).2 d3))), fun A hA => ?_⟩
    rw [← abs_le_of_sum_lem matrixLinearDef_184 A]
    refine matrix_linear_mem_of_submodule_lem_222 _ _ ?_ (d2 (c2 A hA))
    rintro A ⟨a1, B, a2, a3⟩
    refine Submodule.subset_span ⟨c1 A a1, B, a2, ?_⟩
    rw [_root_.mul_inv_rev, inv_inv, Submonoid.coe_mul, Submonoid.coe_mul, matrix_eq_lem_772, matrix_eq_lem_772, core_arithmetic_le_lem_3474, a3, ← mul_assoc,
      mul_assoc (combinatoricsGraphDef_32 δ'.1) _ (_ * _), mul_assoc (combinatoricsGraphDef_32 δ'.1) (_ * _), abs_le_of_sum_lem poly_prop_of_coeff_lem_4]
  · rw [hp A (hP A hA.1)]
    refine matrix_linear_mem_of_submodule_lem_222 _ _ ?_ hA.2
    rintro _ ⟨A, hA, B, hB, rfl⟩
    refine Submodule.subset_span ⟨_, c1 A hA, _, c1 B hB, ?_⟩
    rw [matrix_det_eq_zero_lem_2 poly_prop_of_coeff_lem_4, matrix_det_eq_zero_lem_2 poly_prop_of_coeff_lem_4, ← sub_mul, ← mul_sub, hp _ (hP (A * B - B * A) (𝔩.lie_mem hA hB))]
  · have := matrix_linear_mem_lem_1360 c1 (h.2.2 _ (c2 A hA))
    rwa [mul_sub, sub_mul, ← matrix_det_eq_zero_lem_2 prop_fld_164, ← matrix_det_eq_zero_lem_2 prop_fld_164, ← (hg T hT).2, ← matrix_eq_lem_460, ← matrix_eq_lem_460, abs_le_of_sum_lem matrixLinearDef_184] at this
  · rintro _ ⟨T', hT', rfl⟩
    refine ⟨(hg T' hT'.1).1, ?_⟩
    rw [(hg T' hT'.1).2, (hg T hT).2, ← sub_mul, ← mul_sub]
    exact matrix_linear_mem_lem_1360 c1 hT'.2
  · obtain ⟨a1, a2, a3⟩ := (h4 g r T' hT'.1).2.2.2 _ hβ
    refine ⟨_, ⟨a1, ?_⟩, by rw [← a3 α hα, matrixLinearDef_184, core_arithmetic_eq_lem_248]⟩
    have := matrix_linear_mem_lem_1360 c2 hT'.2
    rwa [mul_sub, sub_mul, (hg T hT).2, abs_le_of_sum_lem prop_fld_164, ← inv_eq_right_inv prop_fld_164, ← a2] at this
  · have a1 := (h4 g r T hT).1
    have a2 := (h4 g r _ (hg T hT).1).1
    have a3 : matrixLinearDef_1292 (artinGaloisDef_1512 α T) * toC α = toC α * matrixLinearDef_1292 T := by rw [(hg T hT).2, mul_assoc, prop_fld_164, mul_one]
    have polynomial_rings_le_lem_1128 : matrixLinearDef_1292 T * toC α⁻¹ = toC α⁻¹ * matrixLinearDef_1292 (artinGaloisDef_1512 α T) := by
      rw [(hg T hT).2, ← mul_assoc, ← mul_assoc, prop_fld_164, one_mul]
    exact le_antisymm (finrank_submodule_le_lem_26 a1 a2 matrixLinearDef_184 a3 polynomial_rings_le_lem_1128 c2) (finrank_submodule_le_lem_26 a2 a1 poly_prop_of_coeff_lem_4 polynomial_rings_le_lem_1128 a3 c1)

end OptimalSubvarieties.PolynomialRingsNs2206.T
