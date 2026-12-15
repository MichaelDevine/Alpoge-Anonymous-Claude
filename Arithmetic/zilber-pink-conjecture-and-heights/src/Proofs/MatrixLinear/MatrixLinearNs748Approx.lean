import Proofs.MatrixLinear.MatrixLinearNs748SubmoduleEq260
import Proofs.MatrixLinear.MatrixLinearNs748MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open OptimalSubvarieties.MatrixLinearNs1842 (combinatorics_graph_mem_lem_360 PolynomialRingsNs2078)
open MatrixLinearNs790 (InjTypeclass matrixMatrixDef_106)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem approx {ι : Type} [Fintype ι] [DecidableEq ι] (X : ℕ → Matrix ι ι ℤ) (U : Set (Matrix ι ι ℚ))
    (h : ∀ x, (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : Matrix ι ι ℚ →ₗ[ℚ] Matrix κ κ ℚ) (W : Submodule ℚ _) (e : ℕ), 0 < e →
      (∀ L : ℕ, 0 < L → ∃ w ∈ W, ∃ z, (e : ℚ) • φ (matrixMatrixDef_106 (X L)) = w + matrixMatrixDef_106 ((L : ℤ) • z)) → φ x ∈ W) → x ∈ U) :
    ∃ e : ℕ, 0 < e ∧ ∀ L : ℕ, 0 < L → ∃ y, matrixMatrixDef_106 y ∈ U ∧ MatrixLinearNs790.TensorLiouvilleNs68 L (X (e * L)) y := by
  obtain ⟨S, hS, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    {B : Matrix ι ι ℤ | ∀ L : ℕ, 0 < L → (L : ℤ) ∣ (B * X L).trace}).1 (IsNoetherian.noetherian _)
  obtain ⟨n, n0, k⟩ := (MatrixLinearNs790.linear_recurrence_eq_lem_476 ι).1 S
  refine ⟨n, n0, fun L h_eq_hyp_7516 => ?_⟩
  obtain ⟨y, h1, h2⟩ := k L (X (n * L)) fun B hB => by exact_mod_cast hS hB (n * L) (by positivity)
  refine ⟨y, h _ fun κ _ _ φ W m m0 H => (MatrixLinearNs790.matrix_eq_of_submodule_lem_20 W).le fun b hb => ?_, h2⟩
  obtain ⟨d, c, d0, hc⟩ := MatrixLinearNs790.core_arithmetic_exists_lem_770 b
  let f := traceLinearMap κ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (matrixMatrixDef_106 c) ∘ₗ ((m : ℚ) • φ)
  obtain ⟨a, B, a0, hB⟩ := MatrixLinearNs790.core_arithmetic_exists_lem_770 (of fun j i => f (single i j 1))
  have t : ∀ x, ((B * x).trace : ℚ) = a * (matrixMatrixDef_106 c * (m : ℚ) • φ (matrixMatrixDef_106 x)).trace := fun x => by
    rw [← MatrixLinearNs790.matrix_eq_lem_2728, MatrixLinearNs790.matrix_eq_lem_1324, ← hB, Matrix.smul_mul, trace_smul]
    exact congrArg _ ((MatrixLinearNs790.zmod_eq_lem_400 (RingHom.id ℚ) _ _).trans (MatrixLinearNs790.card_norm_abs_eq_zero_lem f _).symm)
  have := t y
  rw [show (B * y).trace = 0 from (Submodule.span_le (p := LinearMap.ker (traceLinearMap ι ℤ ℤ ∘ₗ
    LinearMap.mulRight ℤ y))).2 h1 (e ▸ Submodule.subset_span fun L h_eq_hyp_7516 => by
      obtain ⟨w, hw, z, hz⟩ := H L h_eq_hyp_7516
      refine ⟨a * (c * z).trace, Int.cast_injective (α := ℚ) ?_⟩
      rw [t, hz, mul_add, trace_add, ← MatrixLinearNs790.matrix_eq_lem_1324, MatrixLinearNs790.matrix_eq_lem_2728, ← hc, Matrix.smul_mul, trace_smul, hb w hw,
        Matrix.mul_smul, trace_smul]
      simp [mul_left_comm]), ← hc, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_mul_comm] at this
  simpa [a0.ne', d0.ne', m0.ne'] using this

abbrev matrix_linear_eq_of_matrix_lem_4 (g r : ℕ) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | IsTensorLiouvilleExistsPred10 A}

theorem matrix_linear_iff_lem_310 (val_fld_5106 : IsMatrixLinearIffPred6) (A : AbelianHeightsNs14 (g + r) ℚ) : A ∈ matrix_linear_eq_of_matrix_lem_4 g r ↔ IsTensorLiouvilleExistsPred10 A := by
  obtain ⟨𝔭, h, -⟩ := (val_fld_5106 g r).2.1
  rw [matrix_linear_eq_of_matrix_lem_4, show {A : AbelianHeightsNs14 (g + r) ℚ | IsTensorLiouvilleExistsPred10 A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]

theorem matrix_linear_eq_lem_7910 {α A : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) (hA : IsTensorLiouvilleExistsPred10 A) : IsTensorLiouvilleExistsPred10 (α * A * α⁻¹) := by
  have u := SymplecticGroup.symplectic_det h.1
  obtain ⟨sp, c, hc⟩ := hA
  refine ⟨?_, c, fun j => ?_⟩
  · have s := SymplecticGroup.mem_iff'.1 h.1
    have e1 : αᵀ * J _ ℚ = J _ ℚ * α⁻¹ := by rw [← mul_nonsing_inv_cancel_right α (αᵀ * _) u, s]
    have e2 : J _ ℚ * α = α⁻¹ᵀ * J _ ℚ := by
      conv_rhs => rw [← s, mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ u, transpose_one, one_mul]
    rw [PolynomialRingsNs660, transpose_mul, transpose_mul, mul_assoc, mul_assoc, e1, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), e2,
      mul_assoc α⁻¹ᵀ, mul_assoc α⁻¹ᵀ, ← mul_assoc Aᵀ, ← mul_add, ← add_mul, show Aᵀ * J _ ℚ + J _ ℚ * A = 0 from sp, zero_mul, mul_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, show α⁻¹ *ᵥ low ℚ g j = low ℚ g j by
      conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec], hc, mulVec_smul, h.2]

theorem matrix_linear_prop_lem_706 (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) {α : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) {𝔪 h_submodule_hyp_14 : Lie (g + r)} (c : CoreArithmeticNs3204 α 𝔪 h_submodule_hyp_14) :
    CoreArithmeticNs3204 α (𝔪.normalizer ⊓ matrix_linear_eq_of_matrix_lem_4 g r) (h_submodule_hyp_14.normalizer ⊓ matrix_linear_eq_of_matrix_lem_4 g r) := fun A => by
  have u := SymplecticGroup.symplectic_det h.1
  have e : ∀ B, α * A * α⁻¹ * (α * B * α⁻¹) - α * B * α⁻¹ * (α * A * α⁻¹) = α * (A * B - B * A) * α⁻¹ := fun B => by
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul]
  simp only [LieSubalgebra.mem_inf, submodule_iff_lem_76, matrix_linear_iff_lem_310 val_fld_5106]
  refine and_congr ⟨fun H B hB => ?_, fun H B hB => (c _).2 (e B ▸ H _ ((c B).1 hB))⟩ ⟨matrix_linear_eq_lem_7910 h, fun H => ?_⟩
  · obtain ⟨B, rfl⟩ : ∃ B', α * B' * α⁻¹ = B := ⟨α⁻¹ * B * α, by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]⟩
    exact e B ▸ (c _).1 (H B ((c B).2 hB))
  · simpa only [mul_assoc, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_left _ _ u, nonsing_inv_mul _ u, mul_one]
      using matrix_linear_eq_lem_7910 (val_fld_2816 g r α h).1 H

theorem sum_eq_of_mvpoly_poly_lem (x : Ext) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {𝔲 : Sub r} (IsMatrixSumEqPred2 : PolynomialRingsNs2078 𝔲) : ∃ v s U L, s.IsSymm ∧
    CoreArithmeticNs1322 (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) U L ∧ CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 v s) (tensorLiouvilleDef_70 𝔲 T) (mk true (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) U L) := by
  obtain ⟨f, -, -, ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, val_fld_4138⟩, -⟩ := x
  obtain ⟨v, s, hs, hw⟩ := (val_fld_4138 g r T hT).1
  have h1 := ((val_fld_1812 g r T hT).2.2.2 _ (matrix_linear_eq_lem_2082 log_sum_prod_exists_lem v hs)).1
  have c := (val_fld_2816 g r _ (matrix_linear_eq_lem_2082 log_sum_prod_exists_lem v hs)).2.2.1 𝔲 T hT
  rw [← (matrix_linear_mem_lem_1438 abelian_heights_eq_lem_2914 f.hL2 hT v hs h1).1]
  generalize artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v s) T = T₁ at h1 c hw
  obtain ⟨t, -, q, -⟩ := (val_fld_4138 g r T₁ h1).2.2.1 _ ((val_fld_5106 g r).2.2 T₁ h1).1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace q := q hw
  rw [(val_fld_4138 g r T₁ h1).2.2.2 hw] at t q
  generalize submoduleAbsDef_2 (OptimalSubvarieties.submoduleDef_14 T₁) = U at t q
  generalize core_arithmetic_eq_lem_192 (OptimalSubvarieties.submoduleDef_14 T₁) = L at t q
  have t' : CoreArithmeticNs1322 (MatrixLinearNs2372.submoduleDef_14 (tau_2 T₁)) U (L ⊔ 𝔲) := ⟨t.1, fun S hS => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
    exact (t.2.1 a ha).add (IsMatrixSumEqPred2 b hb), t.2.2.1, fun v core_arithmetic_eq_lem_15176 w hw => Submodule.mem_sup_left (t.2.2.2 v core_arithmetic_eq_lem_15176 w hw)⟩
  have a := ((m1 g r).2.2.2 true _ _ _ t).1
  have b := ((m1 g r).2.2.2 true _ _ _ t').1
  suffices e : tensorLiouvilleDef_70 𝔲 T₁ = mk true (MatrixLinearNs2372.submoduleDef_14 (tau_2 T₁)) U (L ⊔ 𝔲) from ⟨v, s, U, _, hs, t', e ▸ c⟩
  refine le_antisymm (sup_le (q.trans_le fun A hA => ?_) fun A hA => ?_) fun A hA => ?_
  · obtain ⟨c, h, m, hm, w, hw, S, hS, e⟩ := (a A).1 hA
    exact (b A).2 ⟨c, h, m, hm, w, hw, S, Submodule.mem_sup_left hS, e⟩
  · obtain ⟨S, hS, e⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (b A).2 ⟨0, by simp, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_right hS, e⟩
  · obtain ⟨c, h, m, hm, w, hw, S, hS, rfl⟩ := (b A).1 hA
    obtain ⟨R, hR, S', hS', rfl⟩ := Submodule.mem_sup.1 hS
    have := ((m1 g r).1 ℚ c 0 1 m 0 w 0 R S').1
    simp only [one_smul, add_zero, mul_zero] at this
    exact this ▸ add_mem (le_sup_left (a := OptimalSubvarieties.submoduleDef_14 T₁) (q.ge ((a _).2 ⟨c, h, m, hm, w, hw, R, hR, rfl⟩)))
      (le_sup_right (b := subsetEqualIndicator g 𝔲) (((m1 g r).2.2.1 𝔲 _).2 ⟨S', hS', rfl⟩))

theorem matrix_linear_iff_lem_1000 (x : Ext) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {𝔲 : Sub r} (IsMatrixSumEqPred2 : PolynomialRingsNs2078 𝔲) {𝔩} (hl : WittSubspaceNs20 𝔩 (tau_2 T)) (A) :
    (A ∈ combinatorics_graph_mem_lem_360 𝔲 T → IsTensorLiouvilleExistsPred10 A ∧ (∀ Y ∈ matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 T), A * Y - Y * A ∈ matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 T)) ∧ ∃ b ∈ 𝔩, artin_galois_mem_lem_1100 A - b ∈ InjTypeclass (-artinGaloisDef_132 (tau_2 T))) ∧
    (IsTensorLiouvilleExistsPred10 A → (∀ Y ∈ matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 T), A * Y - Y * A ∈ tensorLiouvilleDef_70 𝔲 T) → (∃ b ∈ 𝔩, artin_galois_mem_lem_1100 A - b ∈ InjTypeclass (-artinGaloisDef_132 (tau_2 T))) → A ∈ combinatorics_graph_mem_lem_360 𝔲 T) := by
  obtain ⟨v, s, U, L, hs, t, c⟩ := sum_eq_of_mvpoly_poly_lem x hT IsMatrixSumEqPred2
  have sqrtNormIntegralDef := matrix_linear_eq_lem_1078 x g r _ 𝔩 U L hl t
  obtain ⟨f, -, -, ⟨m1, log_sum_prod_exists_lem, -, -, val_fld_5106, val_fld_2816, -⟩, -⟩ := x
  have polynomialRingsDef_1072 := matrix_linear_eq_lem_2082 log_sum_prod_exists_lem v hs
  have u := SymplecticGroup.symplectic_det polynomialRingsDef_1072.1
  have combinatorics_graph_eq_lem_5482 := fun c a v S => ((m1 g r).1 ℚ c 0 0 a 0 v 0 S 0).2.2.1
  have matrix_linear_le_of_matrix_lem_2 := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  have mem := ((m1 g r).2.2.2 true _ _ _ t).1
  have dec : ∀ A, IsTensorLiouvilleExistsPred10 A → ∃ c w S, PolynomialRingsNs660 (artin_galois_mem_lem_1100 A) ∧ combinatorics_graph_eq_lem_20 1 v s * A * (combinatorics_graph_eq_lem_20 1 v s)⁻¹ = linearRecurrenceDef c (artin_galois_mem_lem_1100 A) w S := fun A h => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (polynomial_rings_ne_zero_lem_164 m1 val_fld_5106 A).1 ((matrix_linear_iff_lem_310 val_fld_5106 A).2 h)
    rw [combinatorics_graph_eq_lem_5482]
    exact ⟨_, _, _, sp, matrix_linear_eq_lem_12416 log_sum_prod_exists_lem v hs c w S sp⟩
  have pm := (((val_fld_5106 g r).2.2 T hT).2.2.2.2.2 𝔲 IsMatrixSumEqPred2).1.2.1
  have pb : ∀ A B : AbelianHeightsNs14 (g + r) ℚ, IsTensorLiouvilleExistsPred10 A → IsTensorLiouvilleExistsPred10 B → artin_galois_mem_lem_1100 (A * B - B * A) = artin_galois_mem_lem_1100 A * artin_galois_mem_lem_1100 B - artin_galois_mem_lem_1100 B * artin_galois_mem_lem_1100 A := fun A B a b => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (polynomial_rings_ne_zero_lem_164 m1 val_fld_5106 A).1 ((matrix_linear_iff_lem_310 val_fld_5106 A).2 a)
    obtain ⟨c, a, w, S, h_exists_hyp_290, -, rfl⟩ := (polynomial_rings_ne_zero_lem_164 m1 val_fld_5106 B).1 ((matrix_linear_iff_lem_310 val_fld_5106 B).2 b)
    rw [matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ _ sp h_exists_hyp_290, combinatorics_graph_eq_lem_5482, combinatorics_graph_eq_lem_5482, combinatorics_graph_eq_lem_5482]
  have lift : ∀ c, ∀ a ∈ MatrixLinearNs2372.submoduleDef_14 (tau_2 T), ∀ w ∈ U, ∃ B ∈ tensorLiouvilleDef_70 𝔲 T, artin_galois_mem_lem_1100 B = a ∧ combinatorics_graph_eq_lem_20 1 v s * B * (combinatorics_graph_eq_lem_20 1 v s)⁻¹ = linearRecurrenceDef c a w 0 := by
    intro d a ha w hw
    have e : combinatorics_graph_eq_lem_20 1 v s * ((combinatorics_graph_eq_lem_20 1 v s)⁻¹ * linearRecurrenceDef d a w 0 * combinatorics_graph_eq_lem_20 1 v s) * (combinatorics_graph_eq_lem_20 1 v s)⁻¹ = linearRecurrenceDef d a w 0 := by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    have h := (c _).2 (e.symm ▸ (mem _).2 ⟨d, by simp, a, ha, w, hw, 0, zero_mem _, rfl⟩)
    obtain ⟨_, _, _, -, e'⟩ := dec _ (pm _ h)
    exact ⟨_, h, (combinatorics_graph_eq_lem_5482 _ _ _ _).symm.trans ((congrArg artin_galois_mem_lem_1100 (e'.symm.trans e)).trans (combinatorics_graph_eq_lem_5482 _ _ _ _)), e⟩
  refine ⟨fun h => ?_, fun p H no => (matrix_linear_prop_lem_706 val_fld_5106 val_fld_2816 polynomialRingsDef_1072 c A).2 ((sqrtNormIntegralDef _).2 ?_)⟩
  · have p := (matrix_linear_iff_lem_310 val_fld_5106 A).1 h.2
    obtain ⟨_, a, _, -, _, -, e, -, ⟨b, hb, no⟩, -⟩ := (sqrtNormIntegralDef _).1 ((matrix_linear_prop_lem_706 val_fld_5106 val_fld_2816 polynomialRingsDef_1072 c A).1 h)
    obtain ⟨_, _, _, -, e'⟩ := dec A p
    obtain rfl : artin_galois_mem_lem_1100 A = a := (combinatorics_graph_eq_lem_5482 _ _ _ _).symm.trans ((congrArg artin_galois_mem_lem_1100 (e'.symm.trans e)).trans (combinatorics_graph_eq_lem_5482 _ _ _ _))
    refine ⟨p, fun Y hY => ⟨(submodule_iff_lem_76 _ _).1 h.1 Y hY.1, Submodule.subset_span ?_⟩, b, hb, no⟩
    obtain ⟨B, hB, rfl, -⟩ := lift 0 b (hl.2.1 hb) 0 (zero_mem _)
    refine ⟨B, hB, Y, hY.1, ?_⟩
    obtain ⟨_, _, _, -, e⟩ := dec Y (pm Y hY.1)
    obtain ⟨_, -, y, hy, _, -, _, -, e'⟩ := (mem _).1 ((c Y).1 hY.1)
    obtain rfl : artin_galois_mem_lem_1100 Y = y := (combinatorics_graph_eq_lem_5482 _ _ _ _).symm.trans ((congrArg artin_galois_mem_lem_1100 (e.symm.trans e')).trans (combinatorics_graph_eq_lem_5482 _ _ _ _))
    rw [pb _ _ p (pm Y hY.1), pb _ _ (pm B hB) (pm Y hY.1)]
    linear_combination (norm := noncomm_ring) -(matrix_linear_iff_lem_1004 f (τ := tau_2 T) hT.2 _).1 no _ hy
  · obtain ⟨d, w, S, sp, e⟩ := dec A p
    replace H : ∀ c' : ℚ, ∀ w' ∈ U, artin_galois_mem_lem_1100 A * w' - (0 : AbelianHeightsNs14 g ℚ) * w + c' • w - d • w' ∈ U ∧ matrixLinearDef_962 w w' + (2 * c') • S - (2 * d) • 0 ∈ L := by
      intro c' w' hw'
      obtain ⟨Y, hY, p0, e'⟩ := lift c' 0 (zero_mem _) w' hw'
      have := (c _).1 (H Y ⟨hY, p0 ▸ zero_mem _⟩)
      rw [show combinatorics_graph_eq_lem_20 1 v s * (A * Y - Y * A) * (combinatorics_graph_eq_lem_20 1 v s)⁻¹ = linearRecurrenceDef d (artin_galois_mem_lem_1100 A) w S * linearRecurrenceDef c' 0 w' 0 - linearRecurrenceDef c' 0 w' 0 * linearRecurrenceDef d (artin_galois_mem_lem_1100 A) w S by
        simp only [← e, ← e', mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul],
        matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ _ sp (t.1 0 (zero_mem _))] at this
      obtain ⟨_, -, _, -, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, -, e2, matrix_linear_eq_lem_9940⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨e2 ▸ h2, matrix_linear_eq_lem_9940 ▸ h3⟩
    obtain ⟨h1, h2⟩ := H 1 0 (zero_mem _)
    refine ⟨d, _, w, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [matrixLinearDef_962] using h2), e, sp, no, fun w' hw => ?_⟩
    simpa using add_mem (H 0 w' hw).1 (U.smul_mem d hw)

end OptimalSubvarieties.MatrixLinearNs748
