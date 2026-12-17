module
public import Proofs.Measure.MeasureZmodPrime172
public import Proofs.Measure.MeasureZmodDist67
import Proofs.Measure.MeasureZmodPrime178
import Proofs.Measure.MeasurableMeasureIntegralEqZero7
import Proofs.Measure.MeasureZmodDistLe78
import Proofs.Measure.MeasureLogFinsetEq2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Finset.SubgroupFinsetIff
import Proofs.Topology.SubgroupFilterDistLe
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDistLe

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (aux_sym_9860 : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem dist_lem_9 {X : Type*} [MetricSpace X] [AuxNs355 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    AuxNs355.AuxNs2133 (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := AuxNs355.dist_le_lem_306 y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have aux_sym_9449 : 0 ≤ t := ht.1
  have aux_sym_799 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg aux_sym_9449 aux_sym_799) (sq_nonneg _)
  have hsq : dist x (AuxNs355.aux_sym_3431 y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 aux_sym_799, mul_le_mul_of_nonneg_left hz2 aux_sym_9449]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

private theorem dist_log_le_of_zmod_lem_5 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α)) {ϱ : ℝ≥0}
    (h_step_2350 : ∀ α i μ, A α i μ ≤ ϱ) {F F' : aux_sym_1797 → σ → ZMod (p ^ n)} (hF : AuxNs2909 F) (hF' : AuxNs2909 F') {τ'' : ℝ}
    (hτ : ∀ α, aux_sym_297 (fun o => F o α ≠ F' o α) ≤ τ'') :
    dist (Cone.aux_decl_413 aux_sym_9860 n A F) (Cone.aux_decl_413 aux_sym_9860 n A F') ≤
      4 * ϱ * Fintype.card σ * aux_sym_406 τ'' (n * Real.log p) := by
  have hu := (aux_iff_lem_1763 (E := fun α o => F o α)).1 hF
  have hu' := (aux_iff_lem_1763 (E := fun α o => F' o α)).1 hF'
  have h_step_12338 : ∀ α, dist (zmodPrimeNnrealDef_6 aux_sym_9860 n (A α) fun o => F o α) (zmodPrimeNnrealDef_6 aux_sym_9860 n (A α) fun o => F' o α) ≤
      4 * ϱ * aux_sym_406 τ'' (n * Real.log p) := by
    intro α
    have hm := Cone.dist_le_of_zmod_nnreal_lem_13 (S := aux_sym_9860) (hA α) (ϱ := ϱ) (fun μ _ => h_step_2350 α 0 μ) (hu.1 α) (hu'.1 α)
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => F o α - F' o α :=
      ((hu.1 α).1.aux_sym_352 (hu'.1 α).1).comp fun x : ZMod (p ^ n) × ZMod (p ^ n) => x.1 - x.2
    have hH := log_card_le_lem_33 hloc 0
    have hpr : (aux_sym_297 fun o => F o α - F' o α ≠ 0) = aux_sym_297 fun o => F o α ≠ F' o α :=
      aux_sym_1069.aux_eq_lem_4678 fun o => sub_ne_zero
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hH
    have h0 := aux_sym_1069.aux_sym_9130 (fun o => F o α ≠ F' o α)
    have h1 := aux_sym_1069.aux_sym_607 (fun o => F o α ≠ F' o α)
    have hb := aux_le_lem_4596 h0 h1
    have hr : (aux_sym_297 fun o => F o α ≠ F' o α) ^ ((3 : ℝ) / 4) ≤ τ'' ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow h0 (hτ α) (by norm_num)
    have hl : 0 ≤ (n : ℝ) * Real.log p :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
    rw [aux_sym_406]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
  calc dist (Cone.aux_decl_413 aux_sym_9860 n A F) (Cone.aux_decl_413 aux_sym_9860 n A F')
      ≤ ∑ α ∈ Finset.univ, dist (zmodPrimeNnrealDef_6 aux_sym_9860 n (A α) fun o => F o α) (zmodPrimeNnrealDef_6 aux_sym_9860 n (A α) fun o => F' o α) :=
        dist_sum_le_of_finset_lem_2 _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * aux_sym_406 τ'' (n * Real.log p) :=
        Finset.sum_le_sum fun α _ => h_step_12338 α
    _ = 4 * ϱ * Fintype.card σ * aux_sym_406 τ'' (n * Real.log p) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem dist_log_le_of_zmod_lem_9 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α)) {ϱ : ℝ≥0}
    (h_step_2350 : ∀ α i μ, A α i μ ≤ ϱ) {F : aux_sym_1797 → σ → ZMod (p ^ n)} (hF : AuxNs2909 F) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z)
    {f : σ → Γ → ZMod (p ^ n)} {τ' : ℝ} (h_step_13602 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, aux_sym_297 (fun o => F o α ≠ f α (Z o)) ≤ τ') :
    dist (Cone.aux_decl_413 aux_sym_9860 n A F) (aux_decl_921 Z (Cone.aux_decl_413 aux_sym_9860 n A F)) ≤
      4 * ϱ * Fintype.card σ * aux_sym_406 (2 * τ') (n * Real.log p) := by
  have hu := (aux_iff_lem_1763 (E := fun α o => F o α)).1 hF
  have h_step_25833 : 0 ≤ 4 * (ϱ : ℝ) * Fintype.card σ * aux_sym_406 (2 * τ') (n * Real.log p) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have aux_sym_4717 : ∀ g : auxDef_4947, aux_decl_574 g Z = Z → ∀ α, aux_sym_297 (fun o => F o α ≠ aux_decl_574 g F o α) ≤ 2 * τ' := by
    intro g hg α
    have hZ' : ∀ o, Z (g.1.symm o) = Z o := fun o => congrFun hg o
    have hloc : Loc (fun o => F o α ≠ f α (Z o)) :=
      AuxNs325.aux_sym_9630 (hu.1 α).1 aux_sym_5944 (fun x y => x ≠ f α y)
    have hC : aux_sym_297 (fun o => aux_decl_574 g F o α ≠ f α (Z o)) = aux_sym_297 (fun o => F o α ≠ f α (Z o)) := by
      rw [← aux_eq_lem_7317 g hloc]
      congr 1
      funext o
      simp only [aux_decl_574, Function.comp_apply, hZ']
    calc aux_sym_297 (fun o => F o α ≠ aux_decl_574 g F o α)
        ≤ aux_sym_297 (fun o => F o α ≠ f α (Z o)) + aux_sym_297 (fun o => aux_decl_574 g F o α ≠ f α (Z o)) :=
          AuxNs325.aux_le_lem_2945 fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ' := by rw [hC]; linarith [hf α]
  obtain ⟨I, hI⟩ := aux_sym_5944
  obtain ⟨J, aux_sym_5952⟩ := hF.1
  have h_step_23571 : DependsOn F ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) :=
    aux_sym_5952.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_step_29461 : DependsOn Z ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) :=
    hI.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have h_step_21010 : AuxNs6681 (I ∪ J) (Cone.aux_decl_413 aux_sym_9860 n A F) := (Cone.aux_lem_11205 aux_sym_9860 hA hF).aux_sym_7447 h_step_23571
  have hmem := AuxNs6234.mem_of_finset_lem_66 (I₀ := ∅) (Finset.disjoint_empty_right _) h_step_29461 h_step_21010
    (dist_lem_9 (Cone.aux_decl_413 aux_sym_9860 n A F) h_step_25833) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, (Cone.aux_lem_11819 aux_sym_9860 hA).eqv g F hF, dist_comm]
      exact dist_log_le_of_zmod_lem_5 aux_sym_9860 hA h_step_2350 hF (hF.aux_decl_574 g) (aux_sym_4717 g hg))
  rw [Metric.mem_closedBall] at hmem
  rw [dist_comm]
  exact hmem

end aux_sym_9833
