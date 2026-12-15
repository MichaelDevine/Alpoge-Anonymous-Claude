import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2322CombinatoricsGraphIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456 abs_exists_lem_324)

theorem core_arithmetic_le_of_abs_lem_56 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := core_arithmetic_le_of_abs_lem_56 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem core_arithmetic_eq_lem_5306 : IsCoreArithmeticEqPred1646 := by
  intro _ A d T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have h_le_hyp_11174 : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have h_log_le_hyp_818 : T.k ≤ K.Q := h.k.trans h_le_hyp_11174
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, fun r hr => ?_⟩
  ·
    calc Fintype.card (Arithmetic2.G.WittSubspaceNs122 T.dep) ≤ Fintype.card T.ι * T.n :=
          CoreArithmeticNs2322.card_le_lem_664 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  ·
    calc T.rules.length ≤ (T.rules.map fun r => absDef_456 (r.K T.o)).sum :=
          core_arithmetic_le_of_abs_lem_56 _ _ fun r _ => abs_exists_lem_324 _
      _ ≤ T.k := h.wf.size
      _ ≤ K.Q := h_log_le_hyp_818
  · have h_eq_hyp_6812 := h.wf.rule r hr
    have hK := h_eq_hyp_6812.2.1
    unfold Arithmetic2.WittSubspaceNs74.K at hK
    rw [ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem] at hK
    have hc : (Arithmetic2.CoreArithmeticNs2806.c r.ω r.γ : Arithmetic2.CoreArithmeticNs2806 T.ι T.V).ConvexMeasureSitesNs2 T.k := ((ArtinGaloisJoinNs.core_arithmetic_iff_lem_948 _ _).1 hK.1).1
    have hS : (Arithmetic2.CoreArithmeticNs2806.t r.z r.T r.θ : Arithmetic2.CoreArithmeticNs2806 T.ι T.V).ConvexMeasureSitesNs2 T.k := by
      have h1 := h_eq_hyp_6812.1
      unfold Arithmetic2.WittSubspaceNs74.S at h1
      exact (ArtinGaloisJoinNs.core_arithmetic_iff_lem_948 _ _).1 h1
    simp only [Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have h_step_hyp_14294 := h_eq_hyp_6812.2.2 f hf
    have ht : (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic2.CoreArithmeticNs2806 T.ι T.V).ConvexMeasureSitesNs2 T.k :=
      (CoreArithmeticNs2322.combinatorics_graph_eq_lem_5312 T h.wf r hr).2 f hf |>.2
    simp only [Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2] at ht
    have hN : 0 < s.N := s.convex_measure_le_lem_744
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_log_le_hyp_818
      linarith [hS.2.1, ht.2.2]
    refine ⟨h_step_hyp_14294.1, mul_nonneg h_step_hyp_14294.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N h_step_hyp_14294.2
      _ ≤ K.Q := by rw [mul_one]; exact hg

end Arithmetic2.E.CoreArithmeticNs3364
