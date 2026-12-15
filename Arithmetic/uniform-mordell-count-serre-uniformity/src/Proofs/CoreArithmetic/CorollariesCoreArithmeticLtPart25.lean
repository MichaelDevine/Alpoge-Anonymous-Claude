module
public import Proofs.AbelianHeights.CorollariesMatrixPrimeZmod
public import Proofs.CoreArithmetic.MatrixLinearNs12AbelianHeightsLe
public import Proofs.ArtinGalois.MatrixLinearNs12SumMemMatrix
public import Proofs.AbelianHeights.MatrixLinearNs12TransportAbelianHeightsEqPart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs12CardLeMatrix
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticEqPart8
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticLePart2
public import Proofs.CoreArithmetic.MatrixLinearNs12ExpNormEqPart2
public import Proofs.CoreArithmetic.MatrixLinearNs12NormSum
public import Proofs.PolynomialRings.MatrixLinearNs12PolynomialRingsEq
public import Proofs.CombinatoricsGraph.MatrixLinearNs12SumMemMatrix

@[expose] public section

namespace Corollaries

open AbcStatement Arithmetic2.Variants.MatrixLinearNs12
open scoped MatrixGroups

private lemma core_arithmetic_lt_of_zmod_lem_2 {p : ℕ} (a : Fin 2 → ZMod p) : ![a 0, 1 * a 1] = a := by
  ext i
  fin_cases i <;> simp

theorem core_arithmetic_eq_lem_428 : IsAbelianHeightsEqPred320 := by
  intro h_step_hyp_10942 h_eq_hyp_6096 h_step_hyp_17296 h_le_hyp_9524 F _ _ W p n s k _ κ ρ ι τ μ e f ζ H x hΔ hp hT hS hW absDef_164 he hf hζ hσ hH
    hx
  classical
  have h_step_hyp_17684 : IsMatrixPrimeZmodNeZeroPred4 :=
    core_arithmetic_le_lem_3980 artin_galois_eq_lem_4012 combinatorics_graph_eq_lem_2744 abelian_heights_eq_lem_2792
      combinatorics_graph_eq_lem_2282 core_arithmetic_eq_lem_8120 polynomial_rings_le_lem_172 core_arithmetic_eq_lem_3056
      core_arithmetic_eq_lem_12502 core_arithmetic_eq_lem_10192
  have hprim : IsPrimitiveRoot ζ p := ArtinGaloisNs1398.artin_galois_prop_of_zmod_lem_10 ι ζ hζ
  refine h_step_hyp_17684 h_step_hyp_10942 h_eq_hyp_6096 h_step_hyp_17296 h_le_hyp_9524 F W p n s k κ ρ H ι τ μ f ζ hΔ hp hT hS hW absDef_164 hf hζ ?_ ?_
  · intro σ h_step_hyp_28446
    obtain ⟨t, g, ht, hact, zmodDef_48⟩ := hσ σ
    obtain rfl : t = 1 := ArtinGaloisNs1398.artin_galois_eq_of_zmod_lem hprim (by rw [← ht, h_step_hyp_28446])
    refine ⟨g, hH σ g fun a => ?_, zmodDef_48⟩
    rw [hact a, core_arithmetic_lt_of_zmod_lem_2]
  · intro h0
    apply hx
    have h1 : zmodMatrixZmodDef_12 ρ H (matrixDef_484 κ τ) =
        zmodMatrixPrimeDef ρ (Finset.univ.filter (· ∈ H)) (matrixDef_484 κ τ) := rfl
    rw [h1, h0]
    rfl

end Corollaries
