import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic3032Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2322CombinatoricsGraphIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456 abs_exists_lem_324)

namespace CoreArithmeticNs2742

private theorem core_arithmetic_le_of_abs_lem_56 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := core_arithmetic_le_of_abs_lem_56 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private def IsCardAbsSumLePred2 {α : Type} : ArtinGaloisJoinNs α → List α
  | .atom a => [a]
  | .sup x y => IsCardAbsSumLePred2 x ++ IsCardAbsSumLePred2 y
  | .inf x y => IsCardAbsSumLePred2 x ++ IsCardAbsSumLePred2 y

private theorem abs_mem_lem_70 {α : Type} (x : ArtinGaloisJoinNs α) : (IsCardAbsSumLePred2 x).length = absDef_456 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp [IsCardAbsSumLePred2, absDef_456, ih, ih']
  | inf x y ih ih' => simp [IsCardAbsSumLePred2, absDef_456, ih, ih']

private theorem core_arithmetic_mem_lem_110 {α : Type} (q : α → Prop) (x : ArtinGaloisJoinNs α) :
    (∀ a ∈ IsCardAbsSumLePred2 x, q a) → x.CoreArithmeticNs186 q := by
  induction x with
  | atom a => intro h; exact h a (by simp [IsCardAbsSumLePred2])
  | sup x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [IsCardAbsSumLePred2, ha]),
      ih' fun a ha => h a (by simp [IsCardAbsSumLePred2, ha])⟩
  | inf x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [IsCardAbsSumLePred2, ha]),
      ih' fun a ha => h a (by simp [IsCardAbsSumLePred2, ha])⟩

end CoreArithmeticNs2742

open CoreArithmeticNs2742 in
theorem core_arithmetic_eq_lem_5306 : IsCoreArithmeticEqPred1646 := by
  intro A T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have h_le_hyp_11174 : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have h_log_le_hyp_818 : T.k ≤ K.Q := h.k.trans h_le_hyp_11174
  have h_mem_hyp_1694 : T.rules.length ≤ m :=
    calc T.rules.length ≤ (T.rules.map fun r => absDef_456 (r.K T.o)).sum :=
          core_arithmetic_le_of_abs_lem_56 _ _ fun r _ => abs_exists_lem_324 _
      _ ≤ T.k := h.wf.size
      _ ≤ m := h.k
  have h_eq_hyp_6974 := (E.CoreArithmeticNs3364.core_arithmetic_prop_lem_3032.IsCombinatoricsGraphIffPred16 T s m h).2.1
  set coreArithmeticDef_680 : List T.V := ((E.CoreArithmeticNs2322.IsCombinatoricsGraphIffPred16 T s).flatMap fun x => (IsCardAbsSumLePred2 x).map fun i => i.y.1) ++
    T.rules.map fun r => r.z with h_eq_hyp_3328
  have hlen : coreArithmeticDef_680.length ≤ K.Q := by
    have h1 : ((E.CoreArithmeticNs2322.IsCombinatoricsGraphIffPred16 T s).flatMap fun x => (IsCardAbsSumLePred2 x).map fun i => i.y.1).length ≤
        35 * m ^ 3 := by
      rw [List.length_flatMap]
      calc ((E.CoreArithmeticNs2322.IsCombinatoricsGraphIffPred16 T s).map fun x => ((IsCardAbsSumLePred2 x).map fun i => i.y.1).length).sum
          = ((E.CoreArithmeticNs2322.IsCombinatoricsGraphIffPred16 T s).map absDef_456).sum := by
            congr 1
            exact List.map_congr_left fun x _ => by rw [List.length_map, abs_mem_lem_70]
        _ ≤ 35 * m ^ 3 := h_eq_hyp_6974
    have h2 : m ≤ 65 * m ^ 3 := by
      calc m ≤ m * (m * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
        _ ≤ 65 * (m * (m * m)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 65 * m ^ 3 := by ring
    rw [h_eq_hyp_3328, List.length_append, List.length_map, hQ]
    omega
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, (hk.1.trans h.k).trans h_le_hyp_11174, fun r hr => ?_,
    coreArithmeticDef_680, hlen, fun r hr => ?_, fun x hx => ?_⟩
  ·
    calc Fintype.card (Arithmetic2.G.WittSubspaceNs122 T.dep) ≤ Fintype.card T.ι * T.n :=
          E.CoreArithmeticNs2322.card_le_lem_664 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  · exact h_mem_hyp_1694.trans h_le_hyp_11174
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
      (E.CoreArithmeticNs2322.combinatorics_graph_eq_lem_5312 T h.wf r hr).2 f hf |>.2
    simp only [Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2] at ht
    have hN : 0 < s.N := s.convex_measure_le_lem_744
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_log_le_hyp_818
      linarith [hS.2.1, ht.2.2]
    refine ⟨h_step_hyp_14294.1, mul_nonneg h_step_hyp_14294.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N h_step_hyp_14294.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
  · exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · refine core_arithmetic_mem_lem_110 _ x fun i hi => List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hi⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
