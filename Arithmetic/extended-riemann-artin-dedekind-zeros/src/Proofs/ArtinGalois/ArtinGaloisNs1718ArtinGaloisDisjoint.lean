module

public import Proofs.ArtinGalois.ArtinGaloisNs748CoreArithmeticEq
public import Proofs.CombinatoricsGraph.ArtinGaloisNs1718CombinatoricsGraph134

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs1718

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_disjoint_lem_10 {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} (s : MatrixLinearStateNs h p) (J₀ : Finset CombinatoricsGraphNs16)
    (hs : ∀ z ∈ s.IsSchemesCurvesNeZeroPred10, ConvexMeasureConeNs26 J₀ z) {I₀ J : Finset CombinatoricsGraphNs16} (hIJ : Disjoint I₀ J) :
    ∃ σ : SchemesCurvesNs400 CombinatoricsGraphNs16, (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ s.IsConvexMeasureExistsPred2 = s.IsConvexMeasureExistsPred2 ∧
      (∀ x : h.W.M.F, ConvexMeasureConeNs26 I₀ x → σ • (injDef_80 h.toExt).φ x = (injDef_80 h.toExt).φ x) ∧
      ∃ val_fld_1388 : Finset CombinatoricsGraphNs16, CoreArithmeticNs2236 val_fld_1388 ∧ Disjoint val_fld_1388 J₀ ∧
        ∀ x : h.W.M.F, ConvexMeasureConeNs26 J x → ConvexMeasureConeNs26 val_fld_1388 (σ • (injDef_80 h.toExt).φ x) := by
  classical
  let h_step_hyp_17946 : h.W.M.F → Finset CombinatoricsGraphNs16 := fun z => if hz : z ∈ s.IsSchemesCurvesNeZeroPred10 then (s.log_eventually_lem_8 z hz).choose else ∅
  have h_mem_hyp_1308 : ∀ z ∈ s.IsSchemesCurvesNeZeroPred10, CoreArithmeticNs2236 (h_step_hyp_17946 z) ∧ ConvexMeasureConeNs26 (h_step_hyp_17946 z) z := fun z hz => by
    simp only [h_step_hyp_17946, dif_pos hz]
    exact (s.log_eventually_lem_8 z hz).choose_spec
  let D : Finset CombinatoricsGraphNs16 := J.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)
  let A : Finset CombinatoricsGraphNs16 := J₀ ∪ (I₀ ∪ J).image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0) ∪ s.IsSchemesCurvesNeZeroPred10.toFinset.biUnion h_step_hyp_17946
  let c : ℕ := A.sup Prod.snd + 1
  have hA : ∀ n ∈ A, n.2 < c := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hn)
  have hDA : D ⊆ A := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨m, Finset.mem_union_right _ hm, rfl⟩))
  have hc : ∀ n ∈ D, n.2 < c := fun n hn => hA n (hDA hn)
  have hoff : ∀ n, CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c n ∉ A := fun n hn =>
    absurd (hA _ hn) (not_lt.2 (Nat.left_le_pair c n.2))
  obtain ⟨σ, hσ⟩ := combinatorics_graph_prop_lem_196 D hc
  have h_eq_hyp_9790 : Renaming σ.1 (D ∪ D.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) := (CombinatoricsGraphNs702.renaming hσ).1
  have h_mem_hyp_3576 : Disjoint (D.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) A := by
    rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hoff m hnA
  have hdisj : ∀ I : Finset CombinatoricsGraphNs16, I ⊆ A → Disjoint I D → Disjoint I (D ∪ D.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) :=
    fun I hI hID => Finset.disjoint_union_right.2 ⟨hID, (h_mem_hyp_3576.mono_right hI).symm⟩
  have hz : ∀ z ∈ s.IsSchemesCurvesNeZeroPred10, σ • z = z := fun z hz => by
    obtain ⟨hF, hL⟩ := h_mem_hyp_1308 z hz
    refine hL σ _ h_eq_hyp_9790 (hdisj _ ?_ ?_)
    · intro n hn
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, List.mem_toFinset.2 hz, hn⟩)
    · rw [Finset.disjoint_left]
      intro n hn h_le_hyp_7018
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 h_le_hyp_7018
      exact hF _ hn m rfl
  have h_step_hyp_26984 : ∀ (l : List h.W.M.F) (n : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X), (∀ z ∈ l, σ • z = z) →
      (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ n = n →
        (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ (l.foldl (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p)) n) = l.foldl (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p)) n := by
    intro l
    induction l with
    | nil => intro n _ hn; exact hn
    | cons z l ih =>
      intro n hl hn
      simp only [List.foldl_cons]
      apply ih _ (fun z' hz' => hl z' (List.mem_cons_of_mem _ hz'))
      rw [core_arithmetic_eq_lem_19570 (h.core_arithmetic_eq_lem_17920 p) (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p) ⟨h.W.act, h.W.prop_fld_1460⟩ (h.convex_measure_prop_lem_1384 p), hn]
      congr 1
      exact hl z (by simp)
  refine ⟨σ, h_step_hyp_26984 s.IsSchemesCurvesNeZeroPred10 Chain2.o hz ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_6376 σ), ?_, D.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c), ?_, ?_, ?_⟩
  · intro x hx
    have hl := combinatorics_graph_prop_lem_268 (hd := artin_galois_eq_lem_2234 h.toExt) hx
    refine hl σ _ h_eq_hyp_9790 (hdisj _ ?_ ?_)
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_union_left _ hm, rfl⟩))
    · rw [Finset.disjoint_left]
      intro n hn h_le_hyp_7018
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', hm', he⟩ := Finset.mem_image.1 h_le_hyp_7018
      obtain rfl := (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 he).2
      exact Finset.disjoint_left.1 hIJ hm hm'
  · intro n hn m he
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hn
    exact Nat.succ_ne_zero _ (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 he).1.symm
  · exact h_mem_hyp_3576.mono_right (fun n hn => Finset.mem_union_left _ (Finset.mem_union_left _ hn))
  · intro x hx
    have hl := combinatorics_graph_prop_lem_268 (hd := artin_galois_eq_lem_2234 h.toExt) hx
    have h2 := ConvexMeasureConeNs26.convex_measure_eq_lem_6174 (I := ∅) (I₁ := D) (by rw [Finset.empty_union]; exact hl) hσ
      (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at h2
    exact h2

end ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs1718
