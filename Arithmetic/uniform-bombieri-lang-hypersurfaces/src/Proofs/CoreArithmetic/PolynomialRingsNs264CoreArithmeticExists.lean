module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_exists_of_log_surj_lem : ArtinGaloisNs760 := by
  intro combinatorics_graph_eq_lem_5172 transfer sections h_step_hyp_59794 regular combinatorics_graph_eq_lem_5220 core_arithmetic_eq_of_log_lem_2 lang h_step_hyp_30478 count coreArithmeticDef_1668
  refine ⟨fun ⟨h₀, hc, core_arithmetic_eq_lem_14920⟩ => ?_, fun ⟨h₀, hc, core_arithmetic_eq_lem_14920⟩ => ?_⟩
  · have IsMatrixLinearExistsPred212 := core_arithmetic_eq_lem_1850 core_arithmetic_eq_lem_14920
    have ce := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => combinatorics_graph_eq_lem_5172 _ _ h
    have witt_subspace_prop_lem_328 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h =>
      transfer _ _ h (IsMatrixLinearExistsPred212.at h₀ 0).core_arithmetic_eq_lem_13418.1 (IsMatrixLinearExistsPred212.at h₀ 0).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.1
    have matrixMatrixDef_114 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h =>
      combinatorics_graph_eq_lem_5220 _ _ h (IsMatrixLinearExistsPred212.at h₀ 1).core_arithmetic_eq_lem_13418.1 (ce.at h₀ 1) (witt_subspace_prop_lem_328.at h₀ 1)
    have polynomial_rings_exists_lem_180 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h =>
      (core_arithmetic_eq_of_log_lem_2 _ _ h (IsMatrixLinearExistsPred212.at h₀ 2).core_arithmetic_eq_lem_13418.1 (IsMatrixLinearExistsPred212.at h₀ 2).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.2.1 (matrixMatrixDef_114.at h₀ 2)).1
        (IsMatrixLinearExistsPred212.at h₀ 2).core_arithmetic_eq_lem_18852
    have hs := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => sections _ _ h (IsMatrixLinearExistsPred212.at h₀ 0).core_arithmetic_eq_lem_13418.1
      (IsMatrixLinearExistsPred212.at h₀ 0).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.2.1 (IsMatrixLinearExistsPred212.at h₀ 0).sumDef_416
    have la := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => (lang _ _ h (hs.at h₀ 3)).1 (polynomial_rings_exists_lem_180.at h₀ 3)
    have matrixLinearDef_486 := h₀.core_arithmetic_eq_lem_22326 4 fun _ h => h_step_hyp_30478 regular _ _ h (la.at h₀ 4)
    have pc := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => count _ _ h
    have lc := h₀.core_arithmetic_eq_lem_22326 5 fun _ h =>
      coreArithmeticDef_1668 _ _ h (pc.at h₀ 5) (la.at h₀ 5) (matrixLinearDef_486.at h₀ 5)
    have top : ∀ b, (jump coreArithmeticDef_2840)^[99 ^ 0] b ≤ coreArithmeticDef_2072 b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨h_step_hyp_59794 _ hc, (polynomial_rings_exists_lem_180.next h₀) _ top, (la.next h₀) _ top, (matrixLinearDef_486.next h₀) _ top,
      (lc.next h₀) _ top⟩
  · have IsMatrixLinearExistsPred212 := core_arithmetic_eq_lem_1850 core_arithmetic_eq_lem_14920
    have matrixMatrixDef_114 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h =>
      combinatorics_graph_eq_lem_5220 _ _ h (IsMatrixLinearExistsPred212.at h₀ 0).weak.core_arithmetic_eq_lem_13418.1 (IsMatrixLinearExistsPred212.at h₀ 0).combinatorics_graph_eq_lem_5172 (IsMatrixLinearExistsPred212.at h₀ 0).transfer
    have polynomial_rings_exists_lem_180 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => (core_arithmetic_eq_of_log_lem_2 _ _ h (IsMatrixLinearExistsPred212.at h₀ 1).weak.core_arithmetic_eq_lem_13418.1
      (IsMatrixLinearExistsPred212.at h₀ 1).weak.core_arithmetic_eq_lem_13418.2.2.2.2.2.2.2.1 (matrixMatrixDef_114.at h₀ 1)).2 (IsMatrixLinearExistsPred212.at h₀ 1).core_arithmetic_eq_lem_18852
    have hs := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => sections _ _ h (IsMatrixLinearExistsPred212.at h₀ 0).weak.core_arithmetic_eq_lem_13418.1
      (IsMatrixLinearExistsPred212.at h₀ 0).weak.core_arithmetic_eq_lem_13418.2.2.2.2.2.2.2.1 (IsMatrixLinearExistsPred212.at h₀ 0).weak.sumDef_416
    have la := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => (lang _ _ h (hs.at h₀ 2)).2 (polynomial_rings_exists_lem_180.at h₀ 2)
    have top : ∀ b, (jump coreArithmeticDef_2614)^[99 ^ 0] b ≤ mvpolyPolyDef_176 b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨h_step_hyp_59794 _ hc, (polynomial_rings_exists_lem_180.next h₀) _ top, (la.next h₀) _ top⟩

end Arithmetic2.PolynomialRingsNs264
