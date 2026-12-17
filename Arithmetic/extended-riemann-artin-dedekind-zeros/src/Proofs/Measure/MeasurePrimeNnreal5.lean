module
public import Proofs.Measure.MeasureZmodPrime76
public import Proofs.Measure.MeasurableMeasureZmodLe2
public import Proofs.Measure.MeasureSubmoduleLinIndepLe5
public import Proofs.Measure.MeasurableMeasureZmodEq6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem aux_lem_29704 : AuxNs2909 (aux_sym_225 (p := p) ι r) := by
  have h := aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p 0) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p 0) l) ω) = aux_sym_225 (p := p) ι r := by
    funext ω l
    simp only [aux_sym_225]
    rw [AuxNs1518.aux_lem_32901]
  rwa [e] at h

omit [W.IsDense] in
theorem aux_lem_3949 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) : auxDef_3059 1 (auxDef_280 r 1 (aux_sym_9676 U)) := by
  intro i
  have h := aux_sym_9833.Cone.AuxNs6610.of_measurable_lem_11 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have e : auxDef_280 r 1 (aux_sym_9676 U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U) := by
    funext k μ
    simp only [auxDef_280, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [e]
  exact aux_sym_9833.AuxNs2231.of_nnreal_lem_350 _ h

theorem aux_eq_zero_lem_2017 : ∀ i j, ∀ μ ∉ U, auxDef_280 r 1 (aux_sym_9676 U) i j μ = 0 := by
  intro i j μ hμ
  simp only [auxDef_280, Pi.smul_apply]
  unfold aux_sym_9833.Cone.auxDef_5939
  split_ifs
  · simp [aux_sym_9676, Set.indicator_of_notMem hμ]
  · simp

theorem aux_lem_26106 : auxDef_13596 p (auxDef_280 r 1 (aux_sym_9676 U)) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [auxDef_280, Pi.smul_apply]
    exact nsmul_le_nsmul_left zero_le (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega)
  · simp only [auxDef_280, Pi.smul_apply]
    unfold aux_sym_9833.Cone.auxDef_5939
    rw [if_neg (by omega)]
    simp

theorem aux_lem_24261 : nnrealDef_23 p (fun μ => μ.toNNReal) (auxDef_280 r 1 (aux_sym_9676 U)) := by
  intro i j μ _
  have hir := i.isLt
  have hi : r - (i.castSucc : ℕ) = (r - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_succ, Fin.coe_castSucc]; omega
  have hb : aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U) j μ ≤ μ.toNNReal := by
    unfold aux_sym_9833.Cone.auxDef_5939
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [aux_sym_9676, Set.indicator_of_mem hμ]
      · simp [aux_sym_9676, Set.indicator_of_notMem hμ]
    · exact zero_le
  simp only [auxDef_280, Pi.smul_apply, hi, succ_nsmul]
  exact add_le_add le_rfl hb

end aux_sym_10207.AuxNs829.AuxNs1876
