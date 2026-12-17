module
public import Proofs.Measure.MeasurePrimeNnrealEq2
public import Proofs.Measure.MeasureMatrixSubmoduleEq9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem aux_lem_13658 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) {u v : AuxNs269} (huv : AuxNs269.aux_sym_205 p u ≠ AuxNs269.aux_sym_205 p v) {a : aux_decl_584 r}
    (ha : auxDef_3059 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : AuxNs269) :
    aux_sym_6440.AuxNs5301 (aux_sym_283 S U lam ι r u) (aux_sym_283 S U lam ι r v) (zmodDef_159 S 1 a (aux_sym_225 ι r) w) := by
  have aux_sym_9255 := aux_lem_28620 S (ι := ι) (r := r) hW hUo hUI h_step_6258 huv
  rw [aux_sym_9255.aux_sym_6701]
  have h1 := MeasureMatrixNs8.aux_le_lem_559 S (ι := ι) hW hUo hUI h_step_6258 ha haU w u
  have h2 := MeasureMatrixNs8.aux_le_lem_559 S (ι := ι) hW hUo hUI h_step_6258 ha haU w v
  have h3 := aux_sym_9255.aux_le_lem_6218 (zmodDef_159 S 1 a (aux_sym_225 ι r) w)
  linarith

end aux_sym_10207.AuxNs829.AuxNs1876
