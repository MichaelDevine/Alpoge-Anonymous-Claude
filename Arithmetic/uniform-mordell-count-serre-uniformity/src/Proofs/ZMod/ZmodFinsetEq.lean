module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix31
public import Proofs.NumberField.NumberFieldMatrixZmod2
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq18
public import Proofs.NumberField.NumberFieldValuationMatrixEq9
public import Proofs.NumberField.NumberFieldMatrixRingHomLe2
public import Proofs.Matrix.MatrixRingHomZmodEq11
public import Proofs.Matrix.MatrixZmodPrimeLe4
public import Proofs.Norm.ComplexNormExpEq
public import Proofs.Matrix.MatrixSubgroupZmod3
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq35
public import Proofs.Matrix.MatrixSubringSubgroupEq2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 aux_sym_5167.AuxNs105.aux_sym_66
open scoped MatrixGroups

private lemma eq_of_zmod_lem_317 {p : ℕ} (a : Fin 2 → ZMod p) : ![a 0, 1 * a 1] = a := by
  ext i
  fin_cases i <;> simp

theorem aux_lem_758 : auxDef_3875 := by
  intro h_step_9608 h_step_35080 h_step_15261 h_step_33883 F _ _ W p n s k _ κ ρ ι τ μ e f ζ H x hΔ hp hT hS hW aux_sym_3024 he hf hζ hσ hH
    hx
  classical
  have h_step_15592 : weierstrassNumberFieldMatrixDef_8 :=
    aux_lem_19182 aux_lem_12921 aux_lem_15001 aux_lem_28816
      aux_lem_12531 aux_lem_10491 aux_lem_2743 aux_lem_4030
      aux_lem_16217 aux_lem_13174
  have hprim : IsPrimitiveRoot ζ p := AuxNs3184.of_ring_hom_zmod_lem_6 ι ζ hζ
  refine h_step_15592 h_step_9608 h_step_35080 h_step_15261 h_step_33883 F W p n s k κ ρ H ι τ μ f ζ hΔ hp hT hS hW aux_sym_3024 hf hζ ?_ ?_
  · intro σ h_step_25150
    obtain ⟨t, g, ht, hact, aux_sym_1515⟩ := hσ σ
    obtain rfl : t = 1 := AuxNs3184.eq_of_zmod_lem hprim (by rw [← ht, h_step_25150])
    refine ⟨g, hH σ g fun a => ?_, aux_sym_1515⟩
    rw [hact a, eq_of_zmod_lem_317]
  · intro h0
    apply hx
    have h1 : matrixSubgroupZmodDef_5 ρ H (aux_sym_5297 κ τ) =
        matrixZmodPrimeDef_4 ρ (Finset.univ.filter (· ∈ H)) (aux_sym_5297 κ τ) := rfl
    rw [h1, h0]
    rfl

end AuxNs3019
