import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix194
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs438CombinatoricsGraphNs668

namespace Arithmetic2.FixedDegree
open Fintype (card)

namespace CoreArithmeticNs3280

private def coreArithmeticDef_992 {s r W : ℕ} (c : CombinatoricsGraphNs438.CombinatoricsGraphNs668 s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem matrix_linear_eq_lem_11928 {s r W : ℕ} (κ : WittSubspaceNs8 (Fin s ⊕ Fin r)) (hκ : κ.IsLinearRecurrenceEqZeroPred W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : CombinatoricsGraphNs438.CombinatoricsGraphNs668 s r W, c.combinatoricsGraphDef = κ ∧ coreArithmeticDef_992 c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have matrix_linear_eq_lem_5150 : CombinatoricsGraphNs438.CombinatoricsGraphNs668.combinatoricsGraphDef_18
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : CombinatoricsGraphNs438.CombinatoricsGraphNs668 s r W) = κ.e := by
      funext l
      simp only [CombinatoricsGraphNs438.CombinatoricsGraphNs668.combinatoricsGraphDef_18]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [CombinatoricsGraphNs438.CombinatoricsGraphNs668.combinatoricsGraphDef, CombinatoricsGraphNs438.CombinatoricsGraphNs668.kind, matrix_linear_eq_lem_5150]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [coreArithmeticDef_992]

end CoreArithmeticNs3280

theorem core_arithmetic_eq_lem_11416 : CoreArithmeticNs3280 := by
  intro s r K W hs hK hW
  refine ⟨CombinatoricsGraphNs438.CombinatoricsGraphNs668 s r W, inferInstance, CombinatoricsGraphNs438.CombinatoricsGraphNs668.combinatoricsGraphDef,
    CoreArithmeticNs3280.coreArithmeticDef_992, CombinatoricsGraphNs438.combinatorics_graph_le_lem_1238 hs hK hW,
    CombinatoricsGraphNs438.CombinatoricsGraphNs668.combinatorics_graph_eq_lem_6282, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := CoreArithmeticNs3280.matrix_linear_eq_lem_11928 κ hκ τ
  exact ⟨c, hc, hτ⟩

end Arithmetic2.FixedDegree
