module
public import Proofs.Measure.MeasureMatrixEventuallyLe4
import Proofs.Matrix.MatrixEventuallyFilterEq3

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
  have hO (φ : ℝ) : R.aux_decl_13.auxDef_5020.auxDef_3261 φ Unit = R.AuxStruct4 φ := by rw [R.aux_eq_lem_9248, AuxStruct26.Sub.aux_eq_lem_16223]
  have hatom : (fun p : T × ℝ => R.U p.1 ⊔ R.aux_decl_13.auxDef_5020.auxDef_3261 p.2 Unit) = R.aux_decl_13.U :=
    funext fun p => by rw [hO]; rfl
  have hgen : R.aux_decl_13.auxDef_5020.AuxStruct27 fun p : T × ℝ => R.U p.1 ⊔ R.aux_decl_13.auxDef_5020.auxDef_3261 p.2 Unit :=
    (congrArg (R.aux_decl_13.auxDef_5020.AuxStruct27 (A := T × ℝ)) hatom).mpr R.aux_decl_13.gen
  exact ⟨{
    N := R.aux_decl_13.auxDef_5020
    aux_sym_939 := R.aux_sym_939
    U := R.U
    mono := R.mono
    fld_718 := fun φ => (hO φ).symm
    gen := hgen
    shift := fun ϑ φ l => by
      have e : (⟨_, hgen.1 (l, φ)⟩ : R.aux_decl_13.auxDef_5020.L Unit) = ⟨_, R.aux_decl_13.gen.1 (l, φ)⟩ :=
        Subtype.ext (congrFun hatom (l, φ))
      rw [e, hO]
      exact (R.aux_decl_13.aux_eq_lem_10305 ϑ (l, φ) _).trans (R.aux_lem_1393 ϑ (l, φ))
    value := fun φ ρ κ _ _ v l => by rw [R.aux_eq_lem_9248]; exact R.card_of_matrix_lem_4 φ v l }⟩

theorem aux_nonempty_lem_19 : Nonempty τ.AuxNs1572 :=
  τ.aux_nonempty_lem_110.elim fun R => R.aux_nonempty_lem_19
end AuxNs5589

end aux_sym_4249
