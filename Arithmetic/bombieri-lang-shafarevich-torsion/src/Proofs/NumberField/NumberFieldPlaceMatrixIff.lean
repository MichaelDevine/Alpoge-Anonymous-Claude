import Proofs.General.AuxLemmas352
import Proofs.NumberField.NumberFieldMatrixLogEq6
import Proofs.Matrix.MatrixSubmoduleLinIndepEq2
import Proofs.NumberField.NumberFieldPlaceMatrixLe8
import Proofs.NumberField.NumberFieldPlaceMatrixLe2
import Proofs.NumberField.NumberFieldPlaceMatrixLe5
import Proofs.NumberField.NumberFieldPlaceMatrix4
import Proofs.Matrix.MatrixDetFinsetEq4
import Proofs.NumberField.NumberFieldPlaceMatrix12
import Proofs.Measure.MeasureNumberFieldPlace2
import Proofs.NumberField.NumberFieldPlaceMatrixLe14
import Proofs.NumberField.NumberFieldFinrankLogLe12
import Proofs.NumberField.NumberFieldPlaceMatrixLe11
import Proofs.NumberField.NumberFieldPlaceMatrixLe4
import Proofs.Convex.ConvexMeasureNumberFieldEq
import Proofs.NumberField.NumberFieldPlaceMatrixLe17
import Proofs.NumberField.NumberFieldPlaceSubmoduleLe
import Proofs.NumberField.NumberFieldPlaceMatrixIff2
import Proofs.NumberField.NumberFieldPlaceMatrix3
import Proofs.NumberField.NumberFieldPlaceMatrixEq2
import Proofs.NumberField.NumberFieldPlaceMatrixLe9
import Proofs.NumberField.NumberFieldPlaceMatrixEq3
import Proofs.NumberField.NumberFieldPlaceMatrixLe18
import Proofs.NumberField.NumberFieldPlaceMatrix10

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open scoped Classical

namespace AuxNs4773
open AuxNs2021
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem iff_of_place_matrix_lem (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ placeMatrixComapDef w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem le_of_place_matrix_lem_4 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le_lem_184 w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem aux_lem_29989 : auxDef_13511 := by
  intro hA h_step_15425 F _ _ n B w G hG aux_sym_6395 hB
  have h_step_23595 : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ placeDef_7 n w = auxDef_8717 F n := by
    ext a
    simp only [AddSubgroup.mem_inf, h_step_23595]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine of_place_lem_7 fun v => ?_
      by_cases aux_sym_6589 : v = w
      · subst aux_sym_6589; exact h2 k
      · exact h1 v aux_sym_6589 k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => aux_le_lem_8623 v (ha k)
      exact ⟨⟨le_of_place_matrix_lem_4 w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ placeDef_7 n w = placeMatrixComapDef w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((h_step_23595 a).mp ha).1
      · exact le_of_place_matrix_lem_4 w B hB a ha
    · intro x hx
      choose a aux_sym_4153 aux_sym_2090 using fun k => hA F w (x k)
      have hxa : x - a ∈ placeDef_7 n w := fun k => aux_sym_4153 k
      have haG : a ∈ G := by
        refine (h_step_23595 a).mpr ⟨fun r => ?_, fun v aux_sym_6589 k => aux_sym_2090 k v aux_sym_6589⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((iff_of_place_matrix_lem w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact le_of_place_matrix_lem_4 w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := h_step_15425 F n w B aux_sym_6395 hB
  rw [← hcard, placeDef_12]
  apply le_of_eq
  change ((placeDef_7 n w).relIndex (placeMatrixComapDef w B) : ℝ) = ((auxDef_8717 F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end AuxNs4773

theorem aux_lem_12090 : AuxNs4773 :=
  aux_lem_7418 aux_lem_25997
    (aux_lem_5008 aux_lem_12372 aux_lem_3656 aux_lem_24620 (aux_lem_14867 aux_lem_26236)
      (aux_lem_18300 aux_lem_904 aux_lem_23608 aux_lem_8467
        (aux_lem_21816 aux_lem_8440 aux_lem_8283 aux_lem_32006 aux_lem_4749
          aux_lem_11195 aux_lem_9436 AuxNs4773.aux_lem_29989 aux_lem_3656
          aux_lem_24620 aux_lem_8839 aux_lem_2393)
        aux_lem_15908 aux_lem_28688) aux_lem_20838)

end aux_sym_5167.AuxNs1036
