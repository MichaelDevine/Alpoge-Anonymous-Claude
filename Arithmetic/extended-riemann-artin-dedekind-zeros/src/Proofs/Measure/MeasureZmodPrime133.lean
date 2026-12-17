module
public import Proofs.Measure.MeasureIntegralZmod5
public import Proofs.Measure.MeasureZmodPrime55
public import Proofs.Measure.MeasureMatrixSubmoduleEq4
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureSubmoduleZmodEq8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1062
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → AuxNs269}
theorem aux_lem_19206 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    {a : aux_decl_584 r} (ha : auxDef_3059 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : AuxNs269) :
    aux_sym_6440.AuxNs5301 (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) (zmodDef_159 S 1 a (zmodDef_278 ι r) w) := by
  have aux_sym_9255 := (S.aux_lem_12406 (ι := ι) h_step_6258 0 (r + 1)).1
  have h1 := aux_sym_10207.MeasureMatrixNs10.aux_le_lem_6731 S (ι := ι) h_step_6258 ha haU w
  have h2 := aux_sym_10207.MeasureMatrixNs10.aux_le_lem_1890 S (ι := ι) h_step_6258 ha haU w
  have h3 := aux_sym_9255.aux_le_lem_6218 (zmodDef_159 S 1 a (zmodDef_278 ι r) w)
  refine aux_sym_6440.AuxNs5301.symm ?_
  rw [aux_sym_9255.aux_sym_6701]
  change 0 ≤ aux_sym_6129 (zmodDef_159 S 1 a (zmodDef_278 ι r) w) _ at h1 h2
  linarith

theorem aux_lem_1709 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    {y : W.M.F} (hy : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_10349 W y) :
    aux_sym_6440.AuxNs5301 (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) y := by
  obtain ⟨h_step_19063, hN, hL⟩ := S.aux_lem_12406 (ι := ι) h_step_6258 0 (r + 1)
  have h_step_45742 : AuxNs6681 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1)) (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) :=
    MeasureSubmoduleNs3.aux_lem_9831 S h_step_6258.pf le_rfl
  have h_step_46842 : AuxNs3846 (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) := by
    rw [MeasureSubmoduleNs3.finset_lem_34 S h_step_6258.pf]
    exact (MeasureSubmoduleNs3.finset_lem_12 (fun l => MeasureSubmoduleNs3.aux_lem_6546 S h_step_6258.pf (MeasureSubmoduleNs3.aux_lem_19671 l)) (r + 1)).1
  exact (aux_eq_zero_lem_1848 (AuxNs2796.aux_lem_10851 h_step_19063) ⟨hN, AuxNs2796.iff_of_finset_lem_6.2 hL⟩ ⟨h_step_46842, AuxNs2796.iff_of_finset_lem_6.2 h_step_45742⟩ hy).1

end aux_sym_10207.AuxNs829.AuxNs1062
