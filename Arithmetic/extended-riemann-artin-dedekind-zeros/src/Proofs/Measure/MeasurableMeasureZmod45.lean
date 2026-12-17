module

public import Proofs.Measure.MeasurableMeasureIntegral92
public import Proofs.Measure.MeasurableMeasureMatrixEq4
public import Proofs.Measure.MeasurableMeasureIntegrable85
public import Proofs.Measure.MeasurableMeasureZmod25
public import Proofs.Measure.MeasureFilterDist21
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodPrime96
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4717

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}

private theorem nnreal_indicator_of_measurable_lem_4 {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    auxDef_3059 n (t • auxDef_280 r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [aux_sym_10207.AuxNs4908.nnreal_eq_lem_80]
  refine aux_sym_9833.MeasurableMeasureNs101.of_nnreal_lem_244 (aux_sym_9833.Cone.aux_lem_15404 (measurable_const.indicator h_step_6528) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem of_zmod_nnreal_lem_59 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {aux_sym_5807 : ℝ≥0} (h_step_21305 : 1 ≤ aux_sym_5807)
    {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥) (h_step_41930 : 𝒥 ⊆ aux_decl_165 p) :
    aux_sym_34 Z (aux_sym_4249.aux_sym_1256.aux_sym_23 W (aux_sym_5807 * r) (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z)) ∧
    ∀ t : aux_decl_584 r, auxDef_3059 n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : AuxNs269,
      aux_sym_6129 (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z) (aux_sym_4518 Finset.univ fun k : Fin κ => zmodDef_159 S n t (fun ω => Z ω k) u) -
               aux_sym_5807 * r * κ * aux_sym_8858 p n t ≤
        aux_sym_6129 (aux_sym_4249.aux_sym_1256.aux_sym_23 W (aux_sym_5807 * r) (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z))
          (aux_sym_4518 Finset.univ fun k : Fin κ => zmodDef_159 S n t (fun ω => Z ω k) u) := by
  have h_step_45489 : ∀ k, AuxNs2909 fun ω => Z ω k := fun k =>
    aux_sym_5944.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have h_step_55675 : ∀ k : Fin κ, auxDef_10189 (fun ω => Z ω k) Z := fun k ω ω' h => by simp only [h]
  have h_step_34098 : ∀ t : aux_decl_584 r, auxDef_3059 n t → ∀ u : AuxNs269,
      aux_sym_34 Z (aux_sym_4518 Finset.univ fun k : Fin κ => zmodDef_159 S n t (fun ω => Z ω k) u) := fun t ht u =>
    (aux_lem_5172 (X := W.M.F) Z).1.aux_sym_4518 fun k _ => (aux_lem_4526 S ht (h_step_45489 k) u).mono (h_step_55675 k)
  have h_step_44527 : aux_sym_34 Z (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z) :=
    (aux_lem_10354 (W := W) Z).fib _ _ _ fun x _ => h_step_34098 _ (nnreal_indicator_of_measurable_lem_4 h_step_6528 hrn _) _
  refine ⟨of_nnreal_lem_120 aux_sym_5944.1 h_step_44527 _, fun t ht _ u => ?_⟩
  obtain ⟨J, aux_sym_5952⟩ := aux_sym_5944.1
  have h_step_44086 : auxDef_10189 Z (aux_sym_9859 J) := fun ω ω' h => aux_sym_5952 fun i hi => congrFun h ⟨i, hi⟩
  have hB : (aux_sym_788.aux_decl_51 J).Is (aux_sym_9859 J) := aux_sym_1069.iff_of_finset_lem_31.mpr (eq_of_finset_lem_348 J)
  have aux_sym_6589 := (h_step_34098 t ht u).mono h_step_44086
  rw [aux_eq_lem_11924 hB (h_step_44527.mono h_step_44086)]
  have h1 := (dist_le_lem_121 (aux_lem_5172 (X := W.M.F) (aux_sym_9859 J)).1 (aux_lem_5172 (X := W.M.F) (aux_sym_9859 J)).2
    (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z ⊞₂ (aux_sym_5807 * r : ℝ≥0) • (aux_sym_788.aux_decl_51 J).aux_sym_191 W)).2.2.1 _ aux_sym_6589
  have h2 := AuxNs3948.aux_lem_27896 (aux_sym_4518 Finset.univ fun k : Fin κ => zmodDef_159 S n t (fun ω => Z ω k) u)
    (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z) ((aux_sym_5807 * r : ℝ≥0) • (aux_sym_788.aux_decl_51 J).aux_sym_191 W)
  have h3 := sum_lem_175 ((aux_sym_788.aux_decl_51 J).aux_sym_191 W) Finset.univ fun k : Fin κ => zmodDef_159 S n t (fun ω => Z ω k) u
  have h4 : ∀ k ∈ (Finset.univ : Finset (Fin κ)),
      -aux_sym_8858 p n t ≤ aux_sym_6129 ((aux_sym_788.aux_decl_51 J).aux_sym_191 W) (zmodDef_159 S n t (fun ω => Z ω k) u) := fun k _ => by
    rw [AuxNs3948.aux_sym_876]; exact aux_le_lem_8471 S ht (h_step_45489 k) u _
  have h5 := Finset.sum_le_sum h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  rw [AuxNs3948.eq_of_nnreal_lem_359, AuxNs3948.aux_sym_876 _ (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z),
    AuxNs3948.aux_sym_876 _ ((aux_sym_788.aux_decl_51 J).aux_sym_191 W),
    AuxNs3948.aux_sym_876 _ (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z ⊞₂ (aux_sym_5807 * r : ℝ≥0) • (aux_sym_788.aux_decl_51 J).aux_sym_191 W)] at h2
  have hθ : (0 : ℝ) ≤ ((aux_sym_5807 * r : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have aux_sym_10106 := mul_le_mul_of_nonneg_left (h5.trans h3) hθ
  push_cast at aux_sym_10106 h2 ⊢
  unfold aux_decl_921
  linarith

end aux_sym_10207.Filter.AuxNs4717
