import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField4
import Proofs.Matrix.MatrixDetSubmodule5
import Proofs.Weierstrass.WeierstrassMatrixSubmoduleNeZero
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly73

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs2443

noncomputable section

theorem eq_of_complex_lem_521 (l : ℂ) :
    (aux_sym_8266.aux_sym_7379 l).c₄ = 16 * (l ^ 2 - l + 1) ∧ (aux_sym_8266.aux_sym_7379 l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  constructor
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, aux_sym_8266.aux_sym_7379, aux_sym_8266.aux_decl_67]
    ring
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, aux_sym_8266.aux_sym_7379, aux_sym_8266.aux_decl_67]
    ring

open Polynomial in
theorem aux_lem_5054 : aux_sym_1422.G.intermediateFieldFinrankComplexDef_6 := by
  intro F hF x hx
  set aux_sym_10451 : F := ⟨x, hx⟩ with hxF
  set P : F[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C aux_sym_10451 * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hP
  set Q : ℂ[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C x * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hQ
  have hPQ : P.map (algebraMap F ℂ) = Q := by
    simp [hP, hQ, hxF]
    left
    rfl
  have aux_sym_8921 : Q.natDegree = 6 := by rw [hQ]; compute_degree!
  have h_step_17208 : Q ≠ 0 := by
    intro h; rw [h] at aux_sym_8921; simp at aux_sym_8921
  have h_step_17269 : Q.degree ≠ 0 := by
    rw [degree_eq_natDegree h_step_17208, aux_sym_8921]; decide
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root Q h_step_17269
  have hl' : 256 * (l ^ 2 - l + 1) ^ 3 - x * (l ^ 4 - 2 * l ^ 3 + l ^ 2) = 0 := by
    simpa [hQ, IsRoot] using hl
  have h_step_17229 : l ≠ 0 := by
    rintro rfl; norm_num at hl'
  have aux_sym_2961 : l ≠ 1 := by
    rintro rfl; norm_num at hl'
  have hP0 : P ≠ 0 := by
    intro h; apply h_step_17208; rw [← hPQ, h, Polynomial.map_zero]
  have h_step_20985 : aeval l P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hPQ]; exact hl
  have hint : IsIntegral F l := (IsAlgebraic.isIntegral ⟨P, hP0, h_step_20985⟩)
  have hPdeg : P.natDegree ≤ 6 := by rw [hP]; compute_degree
  have hfr : Module.finrank F (IntermediateField.adjoin F {l}) ≤ 6 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F l hP0 h_step_20985)).trans hPdeg
  have h_step_34814 : 0 < Module.finrank F (IntermediateField.adjoin F {l}) := by
    have : FiniteDimensional F (IntermediateField.adjoin F {l}) :=
      IntermediateField.adjoin.finiteDimensional hint
    exact Module.finrank_pos
  have hF0 : 0 < Module.finrank ℚ F := Module.finrank_pos
  have h_step_5677 : Module.finrank ℚ ((IntermediateField.adjoin F {l}).restrictScalars ℚ) =
      Module.finrank ℚ F * Module.finrank F (IntermediateField.adjoin F {l}) := by
    rw [Module.finrank_mul_finrank ℚ F (IntermediateField.adjoin F {l})]
    rfl
  refine ⟨l, h_step_17229, aux_sym_2961, ?_, (IntermediateField.adjoin F {l}).restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, hD⟩ := eq_of_complex_lem_521 l
    rw [h4, hD]
    have aux_sym_8036 : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
      have : l - 1 ≠ 0 := sub_ne_zero.2 aux_sym_2961
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h_step_17229)) (pow_ne_zero _ this)
    rw [div_eq_iff aux_sym_8036]
    linear_combination 16 * hl'
  · intro y hy
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {l}) (⟨y, hy⟩ : F)
  · rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self F l
  · exact Module.finite_of_finrank_pos (by rw [h_step_5677]; positivity)
  · rw [h_step_5677, mul_comm]
    exact Nat.mul_le_mul_right _ hfr


theorem aux_lem_1843 {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (aux_sym_8266.aux_sym_7379 l).map φ = aux_sym_8266.aux_sym_7379 (φ l) := by
  simp only [aux_sym_8266.aux_sym_7379, aux_sym_8266.aux_decl_67, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem eq_of_ring_hom_lem_411 {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (aux_sym_8266.aux_sym_7379 (φ l)).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 (φ l)).Δ = φ ((aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ) := by
  rw [← aux_lem_1843, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem alg_hom_of_weierstrass_lem_3 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (l' : AlgebraicClosure K) (h_step_3829 : aux_sym_8266.aux_sym_6392.weierstrassDef_63 W l') :
    (aux_sym_8266.aux_sym_7379 l').c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l').Δ =
      algebraMap K (AlgebraicClosure K) (W.c₄ ^ 3 / W.Δ) := by
  obtain ⟨aux_sym_8690, h_step_31245⟩ := h_step_3829
  have hu : (↑aux_sym_8690.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  rw [← h_step_31245, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀,
    map_pow]
  rcases eq_or_ne (algebraMap K (AlgebraicClosure K) W.Δ) 0 with h | h
  · rw [h]; simp
  · field_simp

theorem aux_lem_17929 (h_step_17952 : aux_sym_1422.G.auxDef_12186) : aux_sym_1422.G.intermediateFieldComplexDef_7 := by
  intro F hF l h_step_36138 l' h_step_3829 ι L h_step_6521 β hβ
  by_contra aux_sym_8036
  have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
    rintro ⟨n, rfl⟩; exact aux_sym_8036 ⟨n, rfl⟩
  have aux_sym_7610 : aux_sym_1422.complexDef_637 (aux_sym_1422.P.aux_sym_3518 L) := (aux_sym_1422.J.aux_lem_12044 _).2 ⟨L, rfl, β, hβ', hβ⟩
  have hj : aux_sym_1422.P.aux_sym_3518 L = (ι.comp (algebraMap F (AlgebraicClosure F)))
      ((aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ) := by
    rw [aux_sym_1422.J.aux_lem_24236.2.1 L (ι l') h_step_6521, eq_of_ring_hom_lem_411, alg_hom_of_weierstrass_lem_3 _ l' h_step_3829]
    rfl
  have hx : ((aux_sym_8266.aux_sym_7379 (l : ℂ)).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 (l : ℂ)).Δ) =
      algebraMap F ℂ ((aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ) := eq_of_ring_hom_lem_411 (algebraMap F ℂ) l
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  obtain ⟨σ, hσ⟩ := aux_sym_1422.C.aux_lem_13256 ℚ F ((ι.comp (algebraMap F (AlgebraicClosure F))).toRatAlgHom)
    (IsScalarTower.toAlgHom ℚ F ℂ)
  have h_step_28580 : σ (aux_sym_1422.P.aux_sym_3518 L) = (aux_sym_8266.aux_sym_7379 (l : ℂ)).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 (l : ℂ)).Δ := by
    rw [hj, hx]
    exact congrArg (fun φ : F →ₐ[ℚ] ℂ => φ ((aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ)) hσ
  obtain ⟨N, hN2, hN⟩ := (aux_sym_1422.J.aux_lem_4817 _).1 aux_sym_7610
  have h2 := h_step_17952 σ.toRingHom N _ _ hN
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2
  rw [h_step_28580] at h2
  exact h_step_36138 ((aux_sym_1422.J.aux_lem_4817 _).2 ⟨N, hN2, h2⟩)

end

end aux_sym_1422.G.AuxNs2443

namespace aux_sym_1422.G

theorem aux_lem_10538 : intermediateFieldFinrankComplexDef_6 := AuxNs2443.aux_lem_5054

theorem aux_lem_4603 (h : auxDef_12186) : intermediateFieldComplexDef_7 := AuxNs2443.aux_lem_17929 h

end aux_sym_1422.G
