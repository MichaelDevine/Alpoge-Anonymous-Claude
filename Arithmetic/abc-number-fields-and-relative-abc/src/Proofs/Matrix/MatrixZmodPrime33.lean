import Proofs.WittVector.WittSubmoduleZmod
import Proofs.WittVector.WittMatrixDetLe2
import Proofs.WittVector.WittSubmoduleLinearMap4
import Proofs.Submodule.SubmoduleLinearMapZmod11
import Proofs.WittVector.WittMatrixSubmodule2
import Proofs.Matrix.MatrixSubmoduleZmodEq3
import Proofs.WittVector.WittSubmoduleLinearMapEq2
import Proofs.WittVector.WittMatrixLinearMap3
import Proofs.WittVector.MeasureWittMatrix3
import Proofs.WittVector.WittMatrixLinearMap4
import Proofs.Submodule.SubmoduleLinearMapZmod10
import Proofs.WittVector.WittMatrixLinIndepEq3
import Proofs.WittVector.WittMatrixDet19
import Proofs.WittVector.WittMatrixDet14
import Proofs.WittVector.WittMatrixDet20
import Proofs.Measure.MeasureMatrixPrime4
import Proofs.WittVector.WittMatrixDetEq3
import Proofs.WittVector.WittMatrixDet16
import Proofs.WittVector.WittMatrixZmod18
import Proofs.WittVector.WittMatrixLinIndep6
import Proofs.WittVector.WittMatrixZmodEq5
import Proofs.WittVector.WittMatrixDet18

namespace aux_sym_5167.aux_sym_10058
open AuxNs4129 AuxNs4129.AuxNs36

theorem aux_lem_12447 : auxDef_1103 :=
  aux_lem_13882 aux_lem_11227 aux_lem_11715 aux_lem_10283 aux_lem_24734 aux_lem_26814 aux_lem_23565 aux_lem_11390 aux_lem_23251
      aux_lem_26317
    aux_lem_10333 aux_lem_16045 aux_lem_16565 aux_lem_30908

end aux_sym_5167.aux_sym_10058

namespace aux_sym_5167.aux_sym_10058
open AuxNs4129 AuxNs4129.AuxNs36

theorem aux_lem_10742 : auxDef_7597 :=
  aux_lem_20357 aux_lem_12129 aux_lem_8153 aux_lem_14954 aux_lem_8157 aux_lem_31062 aux_lem_26962
      (aux_lem_12085 aux_lem_11227)
    aux_lem_15003 aux_lem_25780 aux_sym_948 aux_lem_1036 aux_lem_3560 aux_lem_4005

end aux_sym_5167.aux_sym_10058

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058

theorem aux_lem_657 : auxDef_3979 :=
  aux_lem_7157 aux_lem_16517 aux_sym_1164 aux_lem_19132 aux_lem_868 aux_lem_18114 aux_lem_28766 aux_lem_16926
      aux_lem_23428 aux_lem_1867
    aux_lem_31688 aux_lem_8217 aux_lem_24222 aux_lem_10907 aux_sym_948 aux_lem_6489

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

namespace aux_sym_5167.aux_sym_10058

theorem aux_lem_6627 : auxDef_13376 :=
  AuxNs4129.AuxNs100.aux_lem_1002 AuxNs4129.AuxNs100.aux_lem_28623 AuxNs4129.AuxNs100.aux_lem_8515
    AuxNs4129.AuxNs100.aux_lem_12581 AuxNs4129.AuxNs100.aux_lem_33027
        AuxNs4129.AuxNs100.aux_lem_29034

end aux_sym_5167.aux_sym_10058

namespace aux_sym_5167.aux_sym_10058
open AuxNs4129.AuxNs100

theorem aux_lem_17150 : auxDef_7281 :=
  aux_lem_16474 aux_lem_20813 aux_lem_5533 AuxNs2251 aux_lem_26300 aux_lem_15183 aux_lem_13902 aux_lem_32700
      aux_lem_22104 aux_sym_5723
    aux_lem_33285 aux_lem_21084

end aux_sym_5167.aux_sym_10058

namespace aux_sym_5167.aux_sym_10058
open AuxNs4129 AuxNs4129.AuxNs100

theorem aux_lem_1496 : auxDef_541 :=
  aux_lem_11965 aux_lem_11227 aux_lem_16529 aux_lem_3366 aux_lem_27275 aux_lem_1041

end aux_sym_5167.aux_sym_10058

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2131
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}

theorem of_zmod_lem_203 {A : Type} [Fintype A] [DecidableEq A] {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    AuxNs2909 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact aux_sym_5944.comp (aux_sym_1256.aux_lem_30302 f hf)

theorem matrix_lem_148 : AuxNs564 (1 : Matrix Unit Unit (AuxNs265 p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

section Rule
variable [NeZero p] {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}

theorem matrix_zmod_of_nnreal_lem_3 (F : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : AuxNs265 p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d aux_sym_5944 (of_zmod_lem_203 aux_sym_5944 L ha) matrix_lem_148
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (of_zmod_lem_203 aux_sym_5944 L ha)] at h
  rw [h]
  rfl

end Rule

theorem aux_eq_lem_11285 (lim : AuxNs3848) {M : aux_sym_3844.{0} (aux_sym_7932 p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : eventuallyFilterDef_6 p x y) (hx' : eventuallyFilterDef_6 p x' y')
    (aux_sym_3679 : ∃ C : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := aux_sym_3679
  obtain ⟨c', hc'⟩ := hx'
  have hy' : eventuallyFilterDef_6 p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

end AuxNs2131

end aux_sym_5167.aux_sym_10058

end

end
