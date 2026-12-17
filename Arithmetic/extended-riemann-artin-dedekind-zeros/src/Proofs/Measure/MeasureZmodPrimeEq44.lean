module
public import Proofs.Measure.MeasureIntegralZmod5
public import Proofs.Measure.MeasureZmodPrime55
public import Proofs.Measure.MeasurePrimeNnreal5
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasureZmodLe2
public import Proofs.Measure.MeasurableMeasureZmodEq6
public import Proofs.Measure.MeasureZmodPrimeEqZero2
public import Proofs.Measure.MeasureSubmoduleZmodEq8
public import Proofs.Submodule.SubmodulePrimeNnreal4
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureSubmoduleLinIndepLe5
public import Proofs.Measure.MeasureIntegralLinIndepEq2
public import Proofs.Measure.MeasureFilterDistLe16
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1062
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → AuxNs269}

private theorem eq_of_nnreal_lem_376 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    aux_sym_9833.Cone.auxDef_5939 1 (t • γ) = t • aux_sym_9833.Cone.auxDef_5939 1 γ := by
  funext j μ
  simp only [aux_sym_9833.Cone.auxDef_5939, Pi.smul_apply]
  split_ifs <;> simp

private theorem aux_lem_27491 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) :
    aux_sym_9833.Cone.aux_decl_413 S 1 (fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) (zmodDef_278 ι r) =
      S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
  have hcg : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by
    simpa using aux_sym_9833.Cone.AuxNs6610.eq_of_nnreal_lem_553 (p := p) hUI (1 : ℝ≥0)
  rw [MeasureSubmoduleNs3.aux_eq_lem_11951, S.aux_eq_lem_9565 h_step_6258.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold aux_sym_9833.Cone.aux_decl_413 aux_sym_4249.AuxNs4096.aux_sym_10109.aux_sym_6809
  refine congrArg (aux_sym_4518 Finset.univ) (funext fun l => ?_)
  rw [AuxNs1518.aux_lem_32901]
  exact (aux_sym_9833.Cone.eq_of_measurable_nnreal_lem_4 S (aux_sym_9833.MeasurableMeasureNs77.measurable_lem_83 hUo.measurableSet)
    ⟨p, aux_sym_9833.Cone.AuxNs6610.aux_sym_2097 hW hUI⟩ le_rfl
    (MeasureSubmoduleNs3.aux_lem_19671 (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0))) hcg)

theorem le_of_nnreal_lem_5 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    (δ σ : ℝ≥0) (w : AuxNs269) {aux_sym_852 : W.M.F} (hWp : AuxNs3134 aux_sym_852)
    (hneg : 0 ≤ aux_sym_6129 (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) aux_sym_852) :
    aux_sym_6129 (zmodDef_159 S 1 (nnrealDef_10 r U δ σ) (zmodDef_278 ι r) w) aux_sym_852 ≤ 0 := by
  set t : Fin (r + 1) → ℝ≥0 := fun i => δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) with h_step_40009
  set K : ℝ≥0 := ∑ i, t i with h_step_23840
  have aux_sym_9582 : ∀ i, t i ≤ K := fun i => Finset.single_le_sum (fun j _ => (zero_le : (0 : ℝ≥0) ≤ t j)) (Finset.mem_univ i)
  have hst : aux_sym_9833.AuxNs5949 1 (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) :=
    aux_sym_9833.Cone.AuxNs6610.of_measurable_lem_11 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have aux_sym_5944 : AuxNs2909 (zmodDef_278 (p := p) ι r) := AuxNs1876.aux_lem_29704
  have hT : nnrealDef_10 r U δ σ = fun i => t i • aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U) := by
    funext i
    show aux_sym_9833.Cone.auxDef_5939 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • aux_sym_9676 U) = _
    rw [eq_of_nnreal_lem_376]
  have hC : auxDef_3059 1 (fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) := fun _ => hst
  have hA : auxDef_3059 1 (nnrealDef_10 r U δ σ) := by
    rw [hT]
    exact fun i => aux_sym_9833.AuxNs2231.of_nnreal_lem_350 (t i) hst
  have hB : auxDef_3059 1 (fun i : Fin (r + 1) => (K - t i) • aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) :=
    fun i => aux_sym_9833.AuxNs2231.of_nnreal_lem_350 (K - t i) hst
  have hsum : nnrealDef_10 r U δ σ + (fun i : Fin (r + 1) => (K - t i) • aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) =
      K • fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U) := by
    rw [hT]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← add_smul, add_tsub_cancel_of_le (aux_sym_9582 i)]
  have aux_sym_903 : zmodDef_159 S 1 (nnrealDef_10 r U δ σ) (zmodDef_278 ι r) w ⊞₂
      zmodDef_159 S 1 (fun i : Fin (r + 1) => (K - t i) • aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) (zmodDef_278 ι r) w =
      K • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
    rw [← aux_eq_lem_12746 S hA hB aux_sym_5944, hsum, eq_of_nnreal_lem_439 S hC K aux_sym_5944, aux_eq_lem_16253 S hC (fun _ => rfl) aux_sym_5944,
      aux_lem_27491 S hW hUo hUI h_step_6258]
  have h_step_45072 : S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) ⊞₂ S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1) = 0 :=
    (S.aux_lem_12406 h_step_6258 0 (r + 1)).1
  have h1 := aux_lem_27896 aux_sym_852 (zmodDef_159 S 1 (nnrealDef_10 r U δ σ) (zmodDef_278 ι r) w)
    (zmodDef_159 S 1 (fun i : Fin (r + 1) => (K - t i) • aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) (zmodDef_278 ι r) w)
  rw [aux_sym_903, eq_of_nnreal_lem_359] at h1
  have h2 := aux_lem_27896 aux_sym_852 (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1))
  rw [h_step_45072, aux_eq_zero_lem_235] at h2
  have h3 := aux_le_lem_1898 S hB aux_sym_5944 w hWp
  rw [aux_sym_876] at h3 hneg
  rw [aux_sym_876]
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have h4 : (K : ℝ) * aux_sym_6129 aux_sym_852 (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hK0 (by linarith)
  linarith

end aux_sym_10207.AuxNs829.AuxNs1062
