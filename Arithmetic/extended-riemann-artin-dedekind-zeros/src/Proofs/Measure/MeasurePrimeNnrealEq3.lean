module
public import Proofs.Measure.MeasureZmodPrime76
public import Proofs.Measure.MeasurePrimeNnreal5
public import Proofs.Measure.MeasurePrimeNnreal3
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasureZmodLe2
public import Proofs.Measure.MeasurableMeasureZmod29
public import Proofs.Measure.MeasurableMeasureZmodEq6
public import Proofs.Measure.MeasureSubmoduleZmodEq8
public import Proofs.Submodule.SubmodulePrimeNnreal4
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureSubmoduleLinIndepLe5
public import Proofs.Measure.MeasureFilterDistLe16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem nnreal_eq_lem_56 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) :
    zmodDef_34 S 1 (aux_sym_10817 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) 0 = (r : ℝ≥0) • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
  have hst : aux_sym_9833.AuxNs5949 1 (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) :=
    aux_sym_9833.Cone.AuxNs6610.of_measurable_lem_11 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have h_step_43910 : aux_sym_10817 r 1 (aux_sym_9676 U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U) := by
    funext i k μ
    simp only [aux_sym_10817, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have hT : auxDef_3059 1 (aux_sym_10817 r 1 (aux_sym_9676 U)) := by
    rw [h_step_43910]
    intro i
    exact aux_sym_9833.AuxNs2231.of_nnreal_lem_350 _ hst
  have hcg : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by
    simpa using aux_sym_9833.Cone.AuxNs6610.eq_of_nnreal_lem_553 (p := p) hUI (1 : ℝ≥0)
  have e1 : zmodDef_34 S 1 (aux_sym_10817 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) 0 = aux_sym_9833.Cone.aux_decl_413 S 1 (aux_sym_10817 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) :=
    aux_eq_lem_16253 S hT (fun _ => rfl) aux_lem_29704 (some 0)
  rw [e1, h_step_43910, aux_sym_9833.Cone.eq_of_nnreal_lem_142 S (fun _ => hst) _ aux_lem_29704]
  congr 1
  rw [MeasureSubmoduleNs3.aux_eq_lem_11951, S.aux_eq_lem_9565 h_step_6258.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold aux_sym_9833.Cone.aux_decl_413 aux_sym_4249.AuxNs4096.aux_sym_10109.aux_sym_6809
  refine congrArg (aux_sym_4518 Finset.univ) (funext fun l => ?_)
  rw [AuxNs1518.aux_lem_32901]
  exact (aux_sym_9833.Cone.eq_of_measurable_nnreal_lem_4 S (aux_sym_9833.MeasurableMeasureNs77.measurable_lem_83 hUo.measurableSet)
    ⟨p, aux_sym_9833.Cone.AuxNs6610.aux_sym_2097 hW hUI⟩ le_rfl
    (MeasureSubmoduleNs3.aux_lem_19671 (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0))) hcg)

theorem aux_eq_lem_8339 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (v : AuxNs269) :
    (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v ⊞₂ zmodDef_34 S 1 (aux_sym_10817 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) 0) ⊞₂
        (3 * ((r : ℝ≥0) / 2)) • S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1) = aux_sym_283 S U lam ι r v := by
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) :=
    (S.aux_lem_12406 h_step_6258 0 (r + 1)).1
  have h_step_47421 := AuxNs2796.aux_lem_2137 h_step_19063.symm (aux_lem_14290 S hW hUo hUI h_step_6258 (r := r) (ι := ι) v)
  rw [nnreal_eq_lem_56 S hW hUo hUI h_step_6258]
  unfold aux_sym_283
  set Z := S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) with aux_sym_5944
  set N := S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1) with hN
  set A := zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v with hA
  set c : ℝ≥0 := 3 * ((r : ℝ≥0) / 2) with h_step_47321
  have h_step_45072 : Z ⊞₂ N = 0 := h_step_19063
  have h_step_25364 : N ⊞₂ Z = 0 := h_step_19063.symm
  have h_step_50881 : aux_sym_5591 N Z Z := (aux_lem_7677 h_step_45072).symm
  have e1 : A ⊞₂ (r : ℝ≥0) • Z ⊞₂ c • N = A ⊞₂ ((r : ℝ≥0) • Z ⊞₂ c • N) :=
    aux_sym_5591.aux_lem_58 (aux_lem_20007 h_step_25364 c) (h_step_47421.aux_lem_238 c) ((h_step_50881.smul _).aux_lem_238 c)
  have hc : (r : ℝ≥0) / 2 + r = c := by
    rw [h_step_47321]
    exact NNReal.eq (by push_cast; ring)
  have e2 : (r : ℝ≥0) • Z ⊞₂ c • N = ((r : ℝ≥0) / 2) • N := by
    have h := (aux_sym_5591.eq_of_nnreal_lem_505 h_step_25364 (aux_lem_28813 N Z) ((r : ℝ≥0) / 2) (r : ℝ≥0)).2
    simp only [aux_sym_3680] at h
    rw [hc] at h
    rw [aux_sym_7494]
    exact h
  rw [e1, e2]

end aux_sym_10207.AuxNs829.AuxNs1876
