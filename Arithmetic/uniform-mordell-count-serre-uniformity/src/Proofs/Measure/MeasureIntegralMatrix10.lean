module

public import Proofs.Measure.MeasureIntegralMatrix4
public import Proofs.Measure.MeasureMatrixTendsto8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def matrixDef_298 [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

def matrixCardDef_6 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (y i).step (b - β i)) - if b < 0 then (Fintype.card ρ : ℝ) else 0
def aux_sym_1282 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ := ∫ b, matrixCardDef_6 v y β b

theorem eq_of_matrix_lem_784 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : matrixISupDef_2 v U = AuxStruct26.Sub.aux_decl_369 (aux_sym_9362 K v) U :=
  (aux_sym_3844.i_sup_eq_of_matrix_lem_4 (aux_sym_9362 K v) U).symm

def auxDef_3573 (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

def auxDef_2234 {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit := (y p.1).step p.2

end aux_sym_4249
