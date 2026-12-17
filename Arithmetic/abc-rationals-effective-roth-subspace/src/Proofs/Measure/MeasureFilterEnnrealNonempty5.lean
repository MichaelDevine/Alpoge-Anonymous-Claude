module

public import Proofs.Measure.MeasureMatrixEventuallyLe2
import Proofs.Matrix.MatrixEventuallyFilterEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace AuxNs5589
variable {T : Type} [Preorder T] (τ : AuxNs5589 T)

theorem AuxNs1614.aux_nonempty_lem_19 {τ : AuxNs5589 T} (R : τ.AuxNs1614) : Nonempty τ.AuxNs1572 := by
  have hO : ∀ φ, R.aux_decl_13.auxDef_5020.auxDef_3261 φ Unit = R.AuxStruct4 φ := fun φ => (R.aux_eq_lem_9248 φ Unit).trans (AuxStruct26.Sub.aux_eq_lem_16223 _)
  have hU : (fun p : T × ℝ => R.U p.1 ⊔ R.aux_decl_13.auxDef_5020.auxDef_3261 p.2 Unit) = R.aux_decl_13.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.aux_decl_13.auxDef_5020, R.aux_sym_939, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.aux_decl_13.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.aux_decl_13.aux_eq_lem_10305 ϑ (l, φ) _
  · rw [R.aux_eq_lem_9248]
    exact R.card_of_matrix_lem_4 φ v l
theorem aux_nonempty_lem_19 : Nonempty τ.AuxNs1572 := τ.aux_nonempty_lem_110.elim AuxNs1614.aux_nonempty_lem_19
end AuxNs5589

end aux_sym_4249
