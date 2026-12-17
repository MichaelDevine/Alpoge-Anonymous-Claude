module
public import Proofs.Measure.MeasureZmodPrime76
public import Proofs.Measure.MeasurePrimeNnreal5
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureSubmoduleZmodEq8
public import Proofs.Measure.MeasureIntegralZmod12
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterNnreal14
public import Proofs.Measure.MeasurableMeasureIntegrable85
public import Proofs.Measure.MeasurableMeasureZmodLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876.MeasureZmodNs82
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem eq_of_nnreal_lem_542 (t : ℝ≥0) :
    integralPrimeNnrealDef p (t • aux_sym_9676 U) (aux_sym_9676 U) = (t : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem eq_of_zmod_lem_373 (hUI : U ⊆ aux_decl_165 p) (E : aux_sym_1797 → ZMod (p ^ 1)) :
    aux_sym_9833.zmodPrimeNnrealDef_6 S 1 (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) E = S.G (aux_sym_9676 U) 1 1 E := by
  have hd := aux_sym_9833.Cone.eq_of_nnreal_lem_502 (p := p) (aux_sym_9676 U) 0 0
  have hc : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by
    simpa using aux_sym_9833.Cone.AuxNs6610.eq_of_nnreal_lem_553 hUI (1 : ℝ≥0)
  simp only [if_pos rfl, hc] at hd
  rw [aux_sym_9833.Cone.finset_eq_lem_57, Finset.range_one, aux_sym_7945.aux_eq_lem_1467, hd]
  simp

theorem aux_eq_lem_6954 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    (v : AuxNs269) :
    S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) = zmodDef_159 S 1 (fun _ => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v := by
  classical
  have hst : aux_sym_9833.AuxNs5949 1 (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) :=
    aux_sym_9833.Cone.AuxNs6610.of_measurable_lem_11 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [aux_eq_lem_16253 S (fun _ => hst) (fun _ => rfl) (aux_lem_29704 (ι := ι)) v, MeasureSubmoduleNs3.finset_lem_34 S h_step_6258.pf (r + 1)]
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (n := 1) (E := fun α ω => aux_sym_225 ι r ω α) (aux_lem_29704 (ι := ι))
  have hu : ∀ i < r + 1, (fun l : ℕ => S.G (aux_sym_9676 U) (0 + 1) (0 + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p 0))) i ∈ ℒ := by
    intro i hi
    have h := hmem ⟨i, hi⟩ _ (aux_sym_9833.Cone.aux_lem_22933 S hst (E := fun ω => aux_sym_225 ι r ω ⟨i, hi⟩))
    rw [eq_of_zmod_lem_373 S hUI] at h
    exact h
  refine (aux_sym_4366.finset_eq_lem_106 h_step_50765 hu).trans ?_
  unfold aux_sym_9833.Cone.aux_decl_413
  refine aux_sym_4366.aux_eq_lem_11186 fun α _ => ?_
  rw [eq_of_zmod_lem_373 S hUI]
  rfl

theorem sum_lem_251 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (v : AuxNs269) :
    aux_sym_6129 (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v) (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) =
      (∑ i : Fin (r + 1), ((r : ℝ) - i)) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have hst : aux_sym_9833.AuxNs5949 1 (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) :=
    aux_sym_9833.Cone.AuxNs6610.of_measurable_lem_11 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hb := aux_lem_3949 (p := p) (r := r) hW hUo hUI
  have hc : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by
    simpa using aux_sym_9833.Cone.AuxNs6610.eq_of_nnreal_lem_553 hUI (1 : ℝ≥0)
  rw [aux_eq_lem_6954 S hW hUo hUI h_step_6258 v, aux_eq_lem_2989 S hb (fun _ => hst) (aux_lem_29704 (ι := ι)) v, primeSumDef,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 : auxDef_280 r 1 (aux_sym_9676 U) i 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • aux_sym_9676 U := by
    funext μ
    simp [auxDef_280, aux_sym_9833.Cone.auxDef_5939, nsmul_eq_mul]
  have e1 : aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U) 0 = aux_sym_9676 U := by
    simp [aux_sym_9833.Cone.auxDef_5939]
  rw [aux_sym_9833.Cone.aux_decl_156, Finset.sum_range_one, e0, e1, aux_sym_9833.Cone.AuxNs6610.eq_of_nnreal_lem_553 hUI, hc,
    eq_of_nnreal_lem_542]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

end aux_sym_10207.AuxNs829.AuxNs1876.MeasureZmodNs82
