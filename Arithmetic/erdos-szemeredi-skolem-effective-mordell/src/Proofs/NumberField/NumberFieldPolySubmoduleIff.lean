module
public import Proofs.NumberField.NumberFieldPolyMatrixIff
public import Proofs.NumberField.NumberFieldMatrixSubmoduleIff3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {E : F[X][Y]}
  (hE : AuxNs2547 x y E) (h_step_47734 : (auxDef_6454 F J).aux_sym_3472.size E ≤ G^[i] b)
include hG hE h_step_47734

theorem AuxNs2547.submodule_sum_iff_of_card_lem {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, AuxNs4991 F J x y (G^[i] b) (u a)) :
    ∃ z : ι → ι → F, (∀ a l, (auxDef_6454 F J).size (z a l) ≤ G^[i + 22] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  obtain ⟨N, M, hMs, hM⟩ := AuxNs2547.matrix_lem_108 hG hE h_step_47734 hι hu
  obtain ⟨z, hzs, hz⟩ := submodule_iff_of_matrix_card_lem hG (hG.up hι (by omega)) hMs
  exact ⟨z, fun a l => hG.up (hzs a l) (by omega), fun c => (hM c).trans (hz c)⟩

end aux_sym_5167.aux_sym_3096
