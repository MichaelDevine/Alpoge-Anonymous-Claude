module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq11
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField15
import Proofs.Weierstrass.WeierstrassComplex
import Proofs.Matrix.MatrixLinIndepLinearMapEq
import Proofs.Weierstrass.WeierstrassComplexAnalytic2
import Proofs.Weierstrass.WeierstrassComplexNeZero

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section Torsion

open WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def aux_sym_10431 {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some x _ _ => x

private noncomputable def aux_sym_2797 {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some _ y _ => y

private def weierstrassDef_2 {F : Type} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -(a / 4), -(b / 4)⟩

private lemma eq_of_ring_hom_complex_lem_55 {F : Type} [Field F] (σ : F →+* ℂ) (a b : F) :
    (weierstrassDef_2 a b).map σ = weierstrassDef_2 (σ a) (σ b) := by
  ext <;> simp [weierstrassDef_2, map_div₀, map_ofNat]

private lemma aux_lem_13996 (M : PeriodPair) :
    weierstrassComplexDef_10 (weierstrassDef_2 M.g₂ M.g₃) M := by
  refine ⟨?_, ?_⟩ <;> simp only [weierstrassDef_2, c₄, c₆, b₂, b₄, b₆] <;> ring

end Torsion

open WeierstrassCurve WeierstrassCurve.Affine in
theorem weierstrass_valuation_mem_of_number_field_lem {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (M : PeriodPair) (hg₂ : IsAlgebraic ℚ M.g₂)
    (hg₃ : IsAlgebraic ℚ M.g₃) {m : ℕ} (hm : 0 < m) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v : Valuation K ℝ≥0), numberFieldValuationRingHomDef ι w K hK v ∧
      M.g₂ ∈ K ∧ M.g₃ ∈ K ∧ ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
        M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K := by
  have hF := aux_sym_6140
  set E := IntermediateField.adjoin ℚ ({M.g₂, M.g₃} : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro s (rfl | rfl)
    exacts [hg₂.isIntegral, hg₃.isIntegral])
  have : NumberField E := ⟨⟩
  let a : E := ⟨M.g₂, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let b : E := ⟨M.g₃, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let σ : E →+* ℂ := E.val.toRingHom
  set C := (weierstrassDef_2 a b).map σ with h_step_29206
  have h_step_44749 : C = weierstrassDef_2 M.g₂ M.g₃ := eq_of_ring_hom_complex_lem_55 σ a b
  have hL : weierstrassComplexDef_10 C M := h_step_44749 ▸ aux_lem_13996 M
  have hΔ : (weierstrassDef_2 a b).Δ ≠ 0 := by
    intro h
    apply ((aux_lem_25180 hF) M).1
    have hC : C.Δ = 0 := by rw [h_step_29206, WeierstrassCurve.map_Δ, h, map_zero]
    rw [complexDef_31, hL.1, hL.2, ← hC]
    linear_combination -C.c_relation / 1728
  set T := {P : C.toAffine.Point | m • P = 0}
  have hT : T.Finite := eq_zero_of_weierstrass_complex_lem_2 hF hL hm
  have h_step_31216 : ∀ P ∈ T, IsAlgebraic ℚ (aux_sym_10431 P) ∧ IsAlgebraic ℚ (aux_sym_2797 P) := by
    rintro (_ | ⟨x, y, h⟩) hP
    · exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
    · exact aux_lem_7691 aux_lem_12242 hF (weierstrassDef_2 a b) σ hΔ hm h hP
  set S := aux_sym_10431 '' T ∪ aux_sym_2797 '' T ∪ {M.g₂, M.g₃}
  have hS : S.Finite := ((hT.image _).union (hT.image _)).union (by simp)
  have h_step_49188 : ∀ s ∈ S, IsAlgebraic ℚ s := by
    rintro s ((⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩) | (rfl | rfl))
    exacts [(h_step_31216 P hP).1, (h_step_31216 P hP).2, hg₂, hg₃]
  obtain ⟨K, hK, v, hSK, aux_sym_9549⟩ := valuation_subfield_mem_of_number_field_lem ι w S hS h_step_49188
  refine ⟨K, hK, v, aux_sym_9549, hSK (by simp [S]), hSK (by simp [S]), fun z h_step_51707 hz => ?_⟩
  obtain ⟨h, hP⟩ := eq_of_complex_lem_283 hF hL hz
  have h_step_44540 : aux_sym_8733 C M z ∈ T := by
    change m • aux_sym_8733 C M z = 0
    rw [← show complexDef_458 hF hL z = aux_sym_8733 C M z from rfl, ← map_nsmul, nsmul_eq_mul]
    exact (iff_of_complex_lem_109 hF hL _).2 h_step_51707
  have hx : aux_sym_10431 (aux_sym_8733 C M z) = M.weierstrassP z := by
    rw [hP]
    change aux_sym_2585 C M z = _
    rw [aux_sym_2585, h_step_44749]
    simp [weierstrassDef_2, b₂]
  have hy : 2 * aux_sym_2797 (aux_sym_8733 C M z) = M.derivWeierstrassP z := by
    rw [hP]
    change 2 * weierstrassComplexDef_13 C M z = _
    rw [weierstrassComplexDef_13, h_step_44749]
    simp [weierstrassDef_2]
    ring
  refine ⟨hx ▸ hSK (Or.inl (Or.inl ⟨_, h_step_44540, rfl⟩)), hy ▸ K.mul_mem (ofNat_mem K 2) ?_⟩
  exact hSK (Or.inl (Or.inr ⟨_, h_step_44540, rfl⟩))

end AuxNs3019.AuxNs273
