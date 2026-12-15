module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def linearRecurrenceDef (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}
theorem matrix_linear_iff_lem_936 {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.linearRecurrenceDef := Iff.rfl
theorem matrix_linear_le_lem_818 (h : U ≤ V) : U.linearRecurrenceDef ≤ V.linearRecurrenceDef := fun _ hw => h hw
theorem matrix_linear_iff_lem_1138 (h : ∀ w ∈ U.linearRecurrenceDef, w ∈ V.linearRecurrenceDef) : U ≤ V := fun x hx => h (x ()) hx
theorem matrix_linear_iff_lem_482 : w ∈ (U ⊓ V).linearRecurrenceDef ↔ w ∈ U.linearRecurrenceDef ∧ w ∈ V.linearRecurrenceDef := Iff.rfl
theorem matrix_linear_iff_lem_72 : w ∈ (U ⊔ V).linearRecurrenceDef ↔ ∃ a ∈ U.linearRecurrenceDef, ∃ b ∈ V.linearRecurrenceDef, a + b = w :=
  submodule_matrix_iff_lem.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a (), ha, b (), hb, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => e⟩⟩
theorem matrix_linear_iff_lem_932 : w ∈ (U ⊔ V).linearRecurrenceDef ↔ ∃ a ∈ U.linearRecurrenceDef, w - a ∈ V.linearRecurrenceDef :=
  matrix_linear_iff_lem_72.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, _, hb, add_sub_cancel a w⟩⟩
theorem matrix_linear_iff_lem_564 (w : M.W) : w ∈ (⊤ : M.Sub Unit).linearRecurrenceDef := trivial
theorem matrix_iff_lem_126 : w ∈ (⊥ : M.Sub Unit).linearRecurrenceDef ↔ w = 0 :=
  submodule_iff_lem_2.trans ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
theorem matrix_linear_iff_of_matrix_lem_50 {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).linearRecurrenceDef ↔ ∃ x ∈ A.1, arithmeticAction M.W t x () = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, funext fun _ => e⟩⟩
theorem matrix_linear_iff_lem_1132 {f : M.matrixLinearDef_1282} : w ∈ (U.matrixLinearDef_58 f).linearRecurrenceDef ↔ ∃ v ∈ U.linearRecurrenceDef, f.1 v = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨v, core_arithmetic_eq_lem_15176, e⟩ => ⟨fun _ => v, core_arithmetic_eq_lem_15176, funext fun _ => e⟩⟩
theorem matrix_linear_iff_lem_640 {f : M.matrixLinearDef_1282} : w ∈ (U.IsMatrixLinearIffPred130 f).linearRecurrenceDef ↔ f.1 w ∈ U.linearRecurrenceDef := Iff.rfl
end Sub
end CoreArithmeticNs170

end PlacedTensorLiouville
