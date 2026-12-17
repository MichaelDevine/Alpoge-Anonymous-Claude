module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.Field
open Matrix MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def aux_sym_343 (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) :
    Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun i l => if i ∈ T then if i = l then 1 else 0 else pderiv l (ρ i)

private lemma mvpoly_aeval_iff_of_finset_lem {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x v : ι → F) :
    (aeval x).mapMatrix (aux_sym_343 T ρ) *ᵥ v = 0 ↔
      (∀ l ∈ T, v l = 0) ∧ ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [_root_.funext_iff, Matrix.mulVec, dotProduct, aux_sym_343, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  refine ⟨fun h => ⟨fun l hl => by simpa [hl] using h l, fun i hi => by
    simpa [hi, mul_comm] using h i⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [hi] using h₁ i hi
  · simpa [hi, mul_comm] using h₂ i hi

private lemma mvpoly_det_iff_of_finset_lem {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) →
      (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (aux_sym_343 T ρ).det ≠ 0 := by
  rw [AlgHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [not_exists, not_and]
  have key := mvpoly_aeval_iff_of_finset_lem T ρ x
  exact ⟨fun h v aux_sym_6589 hM => aux_sym_6589 (h v ((key v).1 hM).1 ((key v).1 hM).2),
    fun h v h₁ h₂ => by_contra fun aux_sym_6589 => h v aux_sym_6589 ((key v).2 ⟨h₁, h₂⟩)⟩

theorem aux_lem_20980 : AuxNs6622 := by
  classical
  intro ι K F _ _ _ T ρ w x hwx hw hx
  refine ⟨hw, (mvpoly_det_iff_of_finset_lem T ρ w).2 fun h => ?_⟩
  exact (mvpoly_det_iff_of_finset_lem T ρ x).1 hx.2 (hwx _ h)

end aux_sym_5167.V.aux_sym_7037.Field
