import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 IsZmodZmodExistsPred4)

namespace CombinatoricsGraphNs726

variable {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n)

theorem combinatorics_graph_le_lem_294 : 0 ≤ S.coreArithmeticDef_2634 := by
  have := S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
  unfold CoreArithmeticNs106.coreArithmeticDef_2634
  positivity

theorem witt_subspace_prop_lem_980 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.CoreArithmeticInjNs2}
    (hP : P ∈ S.W) (Z : 𝒜 → convexMeasureDef_52) {w : σ → 𝒜 → A.CoreArithmeticNs16} (hw : ConvexMeasureNs2250 P w) (p : ℝ) :
    S.AbelianHeightsLogDerivNs P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have matrix_linear_exists_lem_288 : S.IsConvexMeasureExistsPred2 w 0 P E = 0 := by
    have h := (S.cont P hP).IsAbsExistsPred204.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have h_step_hyp_26672 : A.primeDef_126 P 0 = 0 := by
    have h := A.convex_measure_eq_lem_6320 P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [matrix_linear_exists_lem_288, h_step_hyp_26672, dist_self]

end CombinatoricsGraphNs726

open CombinatoricsGraphNs726 in
theorem combinatorics_graph_eq_lem_2272 : IsCoreArithmeticEqPred570 := by
  intro h_step_hyp_55342 h_le_hyp_5486 _ h_step_hyp_24776 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD h_step_hyp_58940
  classical
  have hK := h_step_hyp_55342 S
  have h_abs_hyp_36 : ∀ i, 0 ≤ D i + S.coreArithmeticDef_2634 := fun i =>
    add_nonneg ((A.convex_measure_eq_zero_lem_348 (hy i).1).trans (hy i).2.2) (combinatorics_graph_le_lem_294 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.coreArithmeticDef_2634) ≤ S.AbelianHeightsNs490 := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => h_abs_hyp_36 i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.ConvexMeasureNs4 (s.card * R) (∑ i ∈ s, (D i + S.coreArithmeticDef_2634)) x ∧
      S.ConvexMeasureNs2124 (m + s.card * S.coreArithmeticDef_1400) fun P => (ConvexMeasureNs2250 P w ∧ ∀ i, S.AbelianHeightsLogDerivNs P Z w (a i) (y i) (e i) p) ∧
        S.AbelianHeightsLogDerivNs P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.mvpoly_poly_eq_lem_4)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨ConvexMeasureReductionNs.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, by simpa using ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20, by simp [A.witt_subspace_eq_lem_1384]⟩, ?_⟩
      refine hK.mono h_step_hyp_58940 (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using witt_subspace_prop_lem_980 S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, derivDef_58⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.CombinatoricsGraphNs470 :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have h_step_hyp_28136 : S.AbelianHeightsNs112 x := ⟨fx, lx.mono hcard, derivDef_58.trans (hsub s)⟩
      have matrix_linear_le_lem_796 : R ≤ S.CombinatoricsGraphNs470 :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have h_step_hyp_3082 : S.AbelianHeightsNs112 (y j) := ⟨(hy j).1, (hy j).2.1.mono matrix_linear_le_lem_796,
        (hy j).2.2.trans ((le_add_of_nonneg_right (combinatorics_graph_le_lem_294 S)).trans
          ((Finset.single_le_sum (fun i _ => h_abs_hyp_36 i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨h_step_hyp_21284, -, matrix_linear_mem_lem_1702⟩ := h_le_hyp_5486 S x (y j) h_step_hyp_28136 h_step_hyp_3082
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx matrix_linear_mem_lem_1702) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (h_step_hyp_24776 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.mvpoly_poly_eq_lem_4 (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
