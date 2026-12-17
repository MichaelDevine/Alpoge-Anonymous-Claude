module
public import Proofs.Polynomial.PolyMatrixSubmoduleDefs
public import Proofs.NumberField.NumberFieldPolyMatrixEq8

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

theorem alg_hom_of_number_field_lem {Ω : Type} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)
    (k : Ω → Type) [∀ o, Field (k o)] [∀ o, Algebra (F o) (k o)] :
    AuxNs52 fun o => (algebraMap (F o) (k o)).comp (AuxNs2579.aux_sym_42 (F := F) (H := H) o) := by
  refine ⟨fun b hb => ?_, fun m n _ _ M b h => ?_, fun m n _ _ M c γ _ l hγ hl => ?_⟩
  · apply Subtype.ext
    funext o
    have := hb o
    rw [RingHom.comp_apply, map_eq_zero] at this
    exact this.trans (map_zero (AuxNs2579.aux_sym_42 (F := F) (H := H) o)).symm
  · exact AuxNs2579.matrix_eq_of_alg_hom_lem_2 M b k h
  · exact AuxNs2579.matrix_alg_hom_ne_zero_lem M k c γ hγ l hl

end aux_sym_5167.aux_sym_3096
