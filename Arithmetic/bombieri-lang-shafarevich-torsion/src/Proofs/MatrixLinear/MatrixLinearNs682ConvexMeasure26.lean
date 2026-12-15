import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.MatrixLinear.MatrixLinearNs682ProdLe6

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs682
open GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set

theorem convexMeasureDef_26 (artin_galois_mem_lem_1100 : UniformBounds.IsMatrixLinearEqPred1546) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) : UniformBounds.IsMatrixLinearExistsPred516 := by
  classical
  intro Ω R _ _ _ _ fg κ _ _ y D polynomial_rings_iff_lem_218 gt
  obtain ⟨Z₀, IsConvexMeasureExistsPred82⟩ := id fg
  obtain ⟨m, m0, g, matrixLinearDef_936, hg⟩ := (matrix_linear_mem_of_mvpoly_poly_lem_134 Ω R fg κ y D polynomial_rings_iff_lem_218 Z₀ Subtype.val).1 gt
  have reg : ∀ j : Option Z₀, ArtinGaloisNs636 D m (fun _ => 1) (g * j.elim 1 Subtype.val) := by
    intro j O d
    obtain ⟨u, k, l⟩ := hg O d
    refine ⟨u, k, ?_⟩
    have a : O.valuation (j.elim 1 Subtype.val) ≤ ht (Subtype.val : Z₀ → R) O := by
      rcases j with _ | j
      · exact (map_one O.valuation).trans_le (le_max_left _ _)
      · exact (Finset.le_sup (f := fun i : Z₀ => O.valuation i.1) (Finset.mem_univ j)).trans (le_max_right _ _)
    have b : ht (Subtype.val : Z₀ → R) O ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    rw [map_mul]
    exact (mul_le_mul' l a).trans_eq ((mul_right_comm _ _ _).trans (congrArg (· * O.valuation (IsDerivExistsPred14 D u) ^ m) (inv_mul_cancel₀ b)))
  obtain ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩ := matrix_linear_prop_of_matrix_lem (IsDerivExistsPred14 D) (q := Fintype.card κ + 1) m0 (fun _ x => ArtinGaloisNs2734 Ω (D ·) x) (fun M x t u t0 r => by
    choose J matrix_eq_zero_lem_168 using r
    exact subset_span ⟨J, (congrArg (deriv_dvd_lem (D ·)) (funext matrix_eq_zero_lem_168)).trans (matrix_det_card_eq_lem_2 D t0 u)⟩) y IsConvexMeasureExistsPred82 matrixLinearDef_936 fun j O o => artin_galois_mem_lem_1100 Ω R fg κ y D polynomial_rings_iff_lem_218 m m0 _ (reg j) O o
  exact ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩
end UniformBounds.MatrixLinearNs682
