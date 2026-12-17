module
public import Proofs.Matrix.MatrixDetRingHomEq24
public import Proofs.Measure.MeasurePolyPrime4
public import Proofs.Measure.MeasurePolyZmod4
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Polynomial.PolyMatrixFinset9

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10020

section AuxNs5246

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def polyMatrixCoeffDef_5 (F G : K[X]) (δ n : ℕ) : Matrix (Fin (δ * (n - 1) + 1)) (Fin n) K :=
  fun k i => (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k

def polyISupDef_2 (F G : K[X]) (δ : ℕ) (a : AuxStruct302 M) : AuxStruct302 M := fun e =>
  ⨆ (n : ℕ) (u : K[X]) (_ : u.natDegree + (δ * (n - 1) + 1) ≤ e),
    ((a n).map (polyMatrixCoeffDef_5 F G δ n)).map (polyMatrixCoeffDef_3 u (δ * (n - 1) + 1) e)

theorem of_poly_lem_220 (F G : K[X]) (δ : ℕ) (a : AuxStruct302 M) : (polyISupDef_2 F G δ a).AuxNs387 := by
  intro α β e
  simp only [polyISupDef_2, aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
  have hu' : ((C α * X + C β) * u).natDegree + (δ * (n - 1) + 1) ≤ e + 1 := by
    have h1 : ((C α * X + C β) * u).natDegree ≤ (C α * X + C β).natDegree + u.natDegree :=
      natDegree_mul_le
    have h2 : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
    omega
  refine le_iSup_of_le n (le_iSup_of_le ((C α * X + C β) * u) (le_iSup_of_le hu' ?_))
  rw [AuxStruct26.Sub.aux_eq_lem_195, aux_sym_10033.aux_sym_1805, aux_sym_10033.AuxNs777.eq_of_poly_lem_68 _ hu]

def polyDef_86 (F G : K[X]) (δ : ℕ) (𝔟 : AuxNs4727 M) : AuxNs4727 M := AuxNs4727.gen _ (of_poly_lem_220 F G δ 𝔟.b)

end AuxNs5246

end aux_sym_10207.AuxNs1905
