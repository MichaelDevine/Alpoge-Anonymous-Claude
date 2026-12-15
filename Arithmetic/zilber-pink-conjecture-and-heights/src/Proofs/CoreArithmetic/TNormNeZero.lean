import Proofs.CoreArithmetic.TComplexAnalyticNs18

set_option autoImplicit false
set_option synthInstance.maxSize 4000
namespace PureShimura.MatrixLinearNs1342.T
open Matrix Finset PureShimura.LT.R CartanMatrix

def norm_ne_zero_of_deriv_inj_lem (n : ℕ) (L : List (List ℤ)) (h : (L.map (matrix_linear_eq_zero_of_norm_lem_2 n)).Nodup := by decide +kernel) : Finset (IsMvpolyPolyEqPred104 n) := ⟨L.map (matrix_linear_eq_zero_of_norm_lem_2 n), h⟩
def core_arithmetic_eq_lem_5898 := norm_ne_zero_of_deriv_inj_lem 6
  [[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,1],[0,0,0,1,1,1],[0,1,0,1,1,1],[0,0,1,1,1,1],[0,1,1,1,1,1],[1,0,1,1,1,1],
   [1,1,1,1,1,1],[0,1,1,2,1,1],[1,1,1,2,1,1],[0,1,1,2,2,1],[1,1,2,2,1,1],[1,1,1,2,2,1],[0,1,1,2,2,2],[1,1,2,2,2,1],
   [1,1,1,2,2,2],[1,1,2,3,2,1],[1,1,2,2,2,2],[1,2,2,3,2,1],[1,1,2,3,2,2],[1,2,2,3,2,2],[1,1,2,3,3,2],[1,2,2,3,3,2],
   [1,2,2,4,3,2],[1,2,3,4,3,2],[2,2,3,4,3,2]]
def val_mem_lem_44 := norm_ne_zero_of_deriv_inj_lem 7
  [[0,0,0,0,0,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,1],[0,0,0,0,1,1,1],[0,0,0,1,1,1,1],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],
   [0,1,1,1,1,1,1],[1,0,1,1,1,1,1],[1,1,1,1,1,1,1],[0,1,1,2,1,1,1],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,1,1,1],
   [1,1,1,2,2,1,1],[0,1,1,2,2,2,1],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[0,1,1,2,2,2,2],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],
   [1,1,1,2,2,2,2],[1,2,2,3,2,1,1],[1,1,2,3,2,2,1],[1,1,2,2,2,2,2],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,1,2,3,2,2,2],
   [1,2,2,3,3,2,1],[1,2,2,3,2,2,2],[1,1,2,3,3,2,2],[1,2,2,4,3,2,1],[1,2,2,3,3,2,2],[1,1,2,3,3,3,2],[1,2,3,4,3,2,1],
   [1,2,2,4,3,2,2],[1,2,2,3,3,3,2],[2,2,3,4,3,2,1],[1,2,3,4,3,2,2],[1,2,2,4,3,3,2],[2,2,3,4,3,2,2],[1,2,3,4,3,3,2],
   [1,2,2,4,4,3,2],[2,2,3,4,3,3,2],[1,2,3,4,4,3,2],[2,2,3,4,4,3,2],[1,2,3,5,4,3,2],[2,2,3,5,4,3,2],[1,3,3,5,4,3,2],
   [2,3,3,5,4,3,2],[2,2,4,5,4,3,2],[2,3,4,5,4,3,2],[2,3,4,6,4,3,2],[2,3,4,6,5,3,2],[2,3,4,6,5,4,2],[2,3,4,6,5,4,3]]
theorem core_arithmetic_eq_lem_18460 {𝓜 : Set (IsMvpolyPolyEqPred104 6)} (h : ComplexAnalyticNs18 E₆) (m : ∀ μ ∈ 𝓜, MatrixLinearNs36 E₆ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : IsValExistsPred50 E₆ 𝓜 := by
  have a : E₆ *ᵥ ![2, 0, 4, 3, 2, 1] = (3 : ℤ) • ![0, -1, 1, 0, 0, 0] := by decide +kernel
  refine artin_galois_eq_lem_8102 _ (fun x _ => IsSubmoduleIffPred (.inr rfl) a (b := ![-1, 0, 1, 0, -1, 1])
    (V := !![2, 1, 1, 2, 2, 0; 1, 2, 2, 3, 2, 1; 3, 2, 2, 4, 4, 0; 3, 3, 3, 6, 5, 1; 2, 2, 2, 4, 4, 1; 1, 1, 1, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![5, 4, 3, 2, 0] = univ.erase (1 : Fin 6) := by decide +kernel
  exact h.core_arithmetic_prop_lem_402 (j := 1) (ϖ := Pi.single 5 1) (θ := ![1, 2, 2, 3, 2, 1]) (s := core_arithmetic_eq_lem_5898) (col := {0, 3, 5}) (g := ![5, 4, 3, 2, 0]) (k := 0)
    (β := norm_ne_zero_of_deriv_inj_lem 6 [[1,1,1,1,0,0],[0,1,1,1,1,0],[0,1,1,2,1,1],[1,1,1,2,2,1]]) (by unfold ConvexMeasureReductionNs2 Std; decide +kernel)
    (by unfold MatrixLinearNs746 ArtinGaloisNs2632; decide +kernel) (h.polynomial_rings_eq_lem three_pos a (by decide +kernel)) l (h.matrix_linear_ne_zero_of_matrix_lem_2 m z c)
    (by rw [← e]; exact h.triv (log_card_sum_le_lem (by decide +kernel) (by decide)) (abs_exists_lem_472 (j := 2) l (h.matrix_linear_ne_zero_of_matrix_lem_2 m z c) (by decide +kernel)))
theorem core_arithmetic_eq_lem_14878 {𝓜 : Set (IsMvpolyPolyEqPred104 7)} (h : ComplexAnalyticNs18 E₇) (m : ∀ μ ∈ 𝓜, MatrixLinearNs36 E₇ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : IsValExistsPred50 E₇ 𝓜 := by
  have a : E₇ *ᵥ ![0, 1, 0, 2, 3, 2, 1] = (2 : ℤ) • ![0, 0, -1, 0, 1, 0, 0] := by decide +kernel
  refine artin_galois_eq_lem_8102 _ (fun x _ => IsSubmoduleIffPred (.inl rfl) a (b := ![0, 1, 0, 0, 1, 0, 1])
    (V := !![2, 2, 3, 4, 3, 2, 1; 2, 3, 4, 6, 4, 3, 1; 3, 4, 6, 8, 6, 4, 2; 4, 5, 8, 12, 8, 6, 2;
      3, 3, 6, 9, 6, 5, 1; 2, 2, 4, 6, 4, 4, 1; 1, 1, 2, 3, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![6, 5, 4, 3, 1] = (univ.erase (0 : Fin 7)).erase 2 := by decide +kernel
  exact h.core_arithmetic_prop_lem_402 (j := 0) (ϖ := Pi.single 6 1) (θ := ![2, 2, 3, 4, 3, 2, 1]) (s := val_mem_lem_44) (col := {0, 3, 5}) (g := ![6, 5, 4, 3, 1]) (k := 0)
    (β := norm_ne_zero_of_deriv_inj_lem 7 [[1,0,0,0,0,0,0],[1,1,2,2,2,1,0],[1,1,2,3,2,1,1],[1,2,2,3,2,2,1]]) (by unfold ConvexMeasureReductionNs2 Std; decide +kernel)
    (by unfold MatrixLinearNs746 ArtinGaloisNs2632; decide +kernel) (h.polynomial_rings_eq_lem two_pos a (by decide +kernel)) l (h.matrix_linear_ne_zero_of_matrix_lem_2 m z c)
    (by rw [e]; exact h.convex_measure_le_lem_18 (θ := 0) (β := norm_ne_zero_of_deriv_inj_lem 7 [[0,0,1,1,1,0,0],[0,1,1,1,1,1,0],[0,1,1,2,1,1,1]]) (by unfold MatrixLinearNs746 ArtinGaloisNs2632; decide +kernel) l (h.matrix_linear_ne_zero_of_matrix_lem_2 m z c))
theorem polynomial_rings_subset_lem_10 {x y : IsMvpolyPolyEqPred104 4} : ConvexMeasureGenNs (D 4) x y ↔ (x 0 + x 2) % 2 = (y 0 + y 2) % 2 ∧ (x 0 + x 3) % 2 = (y 0 + y 3) % 2 := by
  have : D 4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by decide
  simp only [ConvexMeasureGenNs, this, funext_iff, Fin.forall_fin_succ, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨fun ⟨v, e⟩ => ?_, fun e => let d := x - y; ⟨![d 0 + d 1 + (d 2 + d 3) / 2, d 0 + 2 * d 1 + d 2 + d 3,
    d 1 + d 2 + (d 0 + d 3) / 2, d 1 + d 3 + (d 0 + d 2) / 2], ?_⟩⟩
  · simp at e; omega
  simp [d]; omega
theorem core_arithmetic_prop_lem_448 {𝓜 : Set (IsMvpolyPolyEqPred104 4)} (h : ComplexAnalyticNs18 (D 4)) (m : ∀ μ ∈ 𝓜, MatrixLinearNs36 (D 4) μ) (z : ∃ x ∈ 𝓜, x ≠ 0) (o : ∀ x ∈ 𝓜, (x 0 + x 2) % 2 = 0) :
    IsValExistsPred50 (D 4) 𝓜 := by
  refine artin_galois_eq_lem_8102 {0, ![1, -1, 1, 0], -![1, -1, 1, 0]} (fun x a => ?_) fun 𝓝 l c => ?_
  · have := o x a
    simp [polynomial_rings_subset_lem_10]; omega
  have e : univ.image ![0, 1, 2] = univ.erase (3 : Fin 4) := by decide +kernel
  exact h.core_arithmetic_prop_lem_402 (j := 3) (ϖ := Pi.single 0 1) (θ := 0) (s := norm_ne_zero_of_deriv_inj_lem 4 [[0,0,0,0],[1,0,0,0],[1,1,0,0],[1,1,1,0],[1,1,0,1],[1,1,1,1],[1,2,1,1],[2,2,1,1]])
    (col := {1}) (g := ![0, 1, 2]) (k := 0) (β := norm_ne_zero_of_deriv_inj_lem 4 [[0,0,0,1],[1,2,1,1]]) (by unfold ConvexMeasureReductionNs2 Std; decide +kernel)
    (by unfold MatrixLinearNs746 ArtinGaloisNs2632; decide +kernel) (h.polynomial_rings_eq_lem (v := ![1, 0, 1, 0]) two_pos (by decide +kernel) (by decide +kernel)) l (h.matrix_linear_ne_zero_of_matrix_lem_2 m z c)
    (by rw [← e]; exact h.triv (log_card_sum_le_lem (by decide +kernel) (by decide)) (abs_exists_lem_472 (j := 0) l (h.matrix_linear_ne_zero_of_matrix_lem_2 m z c) (by decide +kernel)))

end PureShimura.MatrixLinearNs1342.T
