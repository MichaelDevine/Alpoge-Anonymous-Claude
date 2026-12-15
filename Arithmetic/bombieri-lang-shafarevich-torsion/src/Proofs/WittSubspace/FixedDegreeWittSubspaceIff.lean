import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2568
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart14
import Proofs.MatrixLinear.FixedDegreeSubmoduleEqMatrix
import Proofs.WittSubspace.FixedDegreeWittSubspaceLePart6
import Proofs.WittSubspace.FixedDegreeMatrixLinearLe
import Proofs.WittSubspace.FixedDegreeZeroLeOne
import Proofs.WittSubspace.FixedDegreeWittSubspaceLt
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart9
import Proofs.WittSubspace.FixedDegreeInfPlaceAbs
import Proofs.WittSubspace.FixedDegreeFinrank14
import Proofs.WittSubspace.FixedDegreeWittSubspaceLePart12
import Proofs.CoreArithmetic.FixedDegreeDiscrAbsLePart2
import Proofs.WittSubspace.FixedDegreeWittSubspaceLePart9
import Proofs.MatrixLinear.FixedDegreeFinrankLe40
import Proofs.MatrixLinear.FixedDegreeBoxMatrixEqDet
import Proofs.WittSubspace.FixedDegreeSumLeFin
import Proofs.WittSubspace.FixedDegreeWittSubspaceLe
import Proofs.WittSubspace.FixedDegreeIdealIffFin
import Proofs.WittSubspace.FixedDegreeFinPlace16
import Proofs.WittSubspace.FixedDegreeWittSubspaceEq
import Proofs.WittSubspace.FixedDegreeWittSubspaceLePart7
import Proofs.WittSubspace.FixedDegreeDetEqMatrix
import Proofs.WittSubspace.FixedDegreeSumLeFinPart2
import Proofs.WittSubspace.FixedDegreeWittSubspaceEqPart5

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace WittSubspaceNs832
open WittSubspaceNs328
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem witt_subspace_iff_of_fin_place_matrix_lem (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ finPlaceMatrixFinPlaceDef w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem witt_subspace_le_of_fin_place_matrix_lem_2 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le_of_fin_place_lem_10 w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem witt_subspace_iff_lem_120 : IsWittSubspaceEqPred1522 := by
  intro hA h_ne_zero_hyp_538 F _ _ n B w G hG diff_det_eq_of_matrix_lem_6 hB
  have h_iff_hyp_46 : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ finPlaceDef_6 n w = wittSubspaceDef_674 F n := by
    ext a
    simp only [AddSubgroup.mem_inf, h_iff_hyp_46]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine witt_subspace_prop_of_fin_place_lem_8 fun v => ?_
      by_cases core_arithmetic_eq_lem_15176 : v = w
      · subst core_arithmetic_eq_lem_15176; exact h2 k
      · exact h1 v core_arithmetic_eq_lem_15176 k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => matrix_linear_le_of_fin_place_lem_2 v (ha k)
      exact ⟨⟨witt_subspace_le_of_fin_place_matrix_lem_2 w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ finPlaceDef_6 n w = finPlaceMatrixFinPlaceDef w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((h_iff_hyp_46 a).mp ha).1
      · exact witt_subspace_le_of_fin_place_matrix_lem_2 w B hB a ha
    · intro x hx
      choose a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 using fun k => hA F w (x k)
      have hxa : x - a ∈ finPlaceDef_6 n w := fun k => polynomial_rings_lt_lem_106 k
      have haG : a ∈ G := by
        refine (h_iff_hyp_46 a).mpr ⟨fun r => ?_, fun v core_arithmetic_eq_lem_15176 k => matrix_linear_eq_lem_2406 k v core_arithmetic_eq_lem_15176⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((witt_subspace_iff_of_fin_place_matrix_lem w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact witt_subspace_le_of_fin_place_matrix_lem_2 w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := h_ne_zero_hyp_538 F n w B diff_det_eq_of_matrix_lem_6 hB
  rw [← hcard, infPlaceInfPlaceDef]
  apply le_of_eq
  change ((finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w B) : ℝ) = ((wittSubspaceDef_674 F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end WittSubspaceNs832

theorem witt_subspace_eq_lem_1252 : WittSubspaceNs832 :=
  core_arithmetic_eq_lem_5742 inj_eq_lem_432
    (abs_eq_lem_254 witt_subspace_eq_lem_1282 matrix_linear_eq_lem_1516 core_arithmetic_eq_lem_18948 (matrix_linear_exists_lem_676 witt_subspace_eq_lem_2778)
      (witt_subspace_eq_lem_1964 witt_subspace_eq_lem_70 witt_subspace_eq_lem_2536 witt_subspace_eq_lem_920
        (core_arithmetic_prop_lem_2568 witt_subspace_eq_lem_914 witt_subspace_eq_lem_892 det_eq_lem_370 witt_subspace_eq_lem_468
          witt_subspace_eq_lem_1156 matrix_det_abs_eq_lem WittSubspaceNs832.witt_subspace_iff_lem_120 matrix_linear_eq_lem_1516
          core_arithmetic_eq_lem_18948 inj_eq_lem_160 witt_subspace_eq_lem_232)
        witt_subspace_iff_lem_74 witt_subspace_eq_lem_3068) core_arithmetic_eq_lem_16090)

end Arithmetic2.FixedDegree
