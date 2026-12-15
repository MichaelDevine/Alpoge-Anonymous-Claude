module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2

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

private theorem matrix_linear_iff_lem_182 : w ∈ U.linearRecurrenceDef ↔ (fun _ : Unit => w) ∈ U.1 := Iff.rfl

theorem matrix_linear_iff_lem_936 {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.linearRecurrenceDef := Iff.rfl

theorem matrix_linear_le_lem_818 (h : U ≤ V) : U.linearRecurrenceDef ≤ V.linearRecurrenceDef := fun _ hw => Sub.convex_measure_iff_lem.mp h hw

theorem matrix_linear_iff_lem_1138 (h : ∀ w ∈ U.linearRecurrenceDef, w ∈ V.linearRecurrenceDef) : U ≤ V :=
  Sub.convex_measure_iff_lem.mpr fun _ hx => matrix_linear_iff_lem_936.mpr (h _ (matrix_linear_iff_lem_936.mp hx))

theorem matrix_linear_iff_lem_482 : w ∈ (U ⊓ V).linearRecurrenceDef ↔ w ∈ U.linearRecurrenceDef ∧ w ∈ V.linearRecurrenceDef := by
  rw [matrix_linear_iff_lem_182, Sub.matrix_linear_eq_lem_22, Submodule.mem_inf]; rfl

theorem matrix_linear_iff_lem_72 : w ∈ (U ⊔ V).linearRecurrenceDef ↔ ∃ a ∈ U.linearRecurrenceDef, ∃ b ∈ V.linearRecurrenceDef, a + b = w := by
  rw [matrix_linear_iff_lem_182, Sub.matrix_linear_eq_lem_200, Submodule.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨_, hy, _, hz, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨_, ha, _, hb, funext fun _ => e⟩⟩

theorem matrix_linear_iff_lem_932 : w ∈ (U ⊔ V).linearRecurrenceDef ↔ ∃ a ∈ U.linearRecurrenceDef, w - a ∈ V.linearRecurrenceDef := by
  simp [matrix_linear_iff_lem_72, ← eq_sub_iff_add_eq']

theorem matrix_linear_iff_lem_564 (w : M.W) : w ∈ (⊤ : M.Sub Unit).linearRecurrenceDef := by
  simp [matrix_linear_iff_lem_182]

theorem matrix_iff_lem_126 : w ∈ (⊥ : M.Sub Unit).linearRecurrenceDef ↔ w = 0 := by
  simp [matrix_linear_iff_lem_182, funext_iff]

theorem matrix_linear_iff_of_matrix_lem_50 {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).linearRecurrenceDef ↔ ∃ x ∈ A.1, arithmeticAction M.W t x () = w := by
  simp [matrix_linear_iff_lem_182, funext_iff, Unique.forall_iff]

theorem matrix_linear_iff_lem_1132 {f : M.matrixLinearDef_1282} : w ∈ (U.matrixLinearDef_58 f).linearRecurrenceDef ↔ ∃ v ∈ U.linearRecurrenceDef, f.1 v = w := by
  rw [matrix_linear_iff_lem_182, Sub.matrix_linear_iff_lem_84]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, hx, congrFun e ()⟩, fun ⟨v, core_arithmetic_eq_lem_15176, e⟩ => ⟨_, core_arithmetic_eq_lem_15176, funext fun _ => e⟩⟩

theorem matrix_linear_iff_lem_640 {f : M.matrixLinearDef_1282} : w ∈ (U.IsMatrixLinearIffPred130 f).linearRecurrenceDef ↔ f.1 w ∈ U.linearRecurrenceDef := Iff.rfl
end Sub
end CoreArithmeticNs170

end PlacedTensorLiouville
