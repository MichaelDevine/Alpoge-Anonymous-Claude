module

public import Proofs.ArtinGalois.ArtinGaloisNs748BlockArtinGaloisMem

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L}

theorem artin_galois_mem_lem_734 : (Chain2.o : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X) ∈ absDef_468 (h.core_arithmetic_eq_lem_17920 p) := by
  refine ⟨(h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.convex_measure_eq_zero_lem_570, (Chain2.o : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X).pt.2, 0, ?_⟩
  have e : (Chain2.o : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X).pt.1 = (h.core_arithmetic_eq_lem_17920 p).T.o := by
    show (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.o.pow Unit = (h.core_arithmetic_eq_lem_17920 p).T.o
    exact Closed2.matrix_mem_lem_262 _
  have hm : (h.core_arithmetic_eq_lem_17920 p).T.o ∈ (h.core_arithmetic_eq_lem_17920 p).T.L Unit := e ▸ (Chain2.o : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X).pt.2
  have hz := Closed2.convex_measure_mem_lem_46 ((h.core_arithmetic_eq_lem_17920 p).T.prop_fld_1106 _ hm)
  rw [e]
  exact ⟨by rw [hz], by rw [neg_zero, hz]⟩

theorem MatrixLinearStateNs.artin_galois_le_lem_404 {ConvexMeasureNs1540 : Set h.W.M.F} {r' : ℝ} (hr' : 0 ≤ r')
    (h_step_hyp_14174 : ∀ z ∈ ConvexMeasureNs1540, IsCardLePred12 z ∧ IsCoreArithmeticExistsPred342 z ∧ norm_integral_eq_of_measurable_lem z ≤ r' ∧ ∃ I : Finset CombinatoricsGraphNs16, CoreArithmeticNs2236 I ∧ ConvexMeasureConeNs26 I z)
    {k : ℕ} {Λ : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X}
    (hΛ : Λ ∈ (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).coreArithmeticDef_120 ConvexMeasureNs1540 Chain2.o k) :
    ∃ s : MatrixLinearStateNs h p, s.IsConvexMeasureExistsPred2 = Λ ∧ s.IsSchemesCurvesNeZeroPred10.length ≤ k ∧ s.mvpolyPolySuppDef ≤ k * r' ∧ ∀ z ∈ s.IsSchemesCurvesNeZeroPred10, z ∈ ConvexMeasureNs1540 := by
  induction k generalizing Λ with
  | zero =>
    have e : Λ = Chain2.o := hΛ
    subst e
    exact ⟨⟨[], by simp, by simp, by simp⟩, rfl, by simp, by simp [MatrixLinearStateNs.mvpolyPolySuppDef], by simp⟩
  | succ k ih =>
    obtain hΛ | ⟨n', hn', z, hz, rfl⟩ := hΛ
    · obtain ⟨s, h1, h2, h3, h4⟩ := ih hΛ
      refine ⟨s, h1, by omega, ?_, h4⟩
      push_cast
      linarith
    · obtain ⟨s, rfl, h2, h3, h4⟩ := ih hn'
      obtain ⟨hc, hb, hn, h_norm_le_hyp_172⟩ := h_step_hyp_14174 z hz
      refine ⟨⟨s.IsSchemesCurvesNeZeroPred10 ++ [z], ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.convexMeasureDef_242 w hw
        · rw [List.mem_singleton.1 hw]
          exact hc
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.bdd w hw
        · rw [List.mem_singleton.1 hw]
          exact hb
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.log_eventually_lem_8 w hw
        · rw [List.mem_singleton.1 hw]
          exact h_norm_le_hyp_172
      · show (s.IsSchemesCurvesNeZeroPred10 ++ [z]).foldl (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p)) Chain2.o = convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) (s.IsSchemesCurvesNeZeroPred10.foldl (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p)) Chain2.o) z
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      · simp only [List.length_append, List.length_singleton]
        omega
      · show ((s.IsSchemesCurvesNeZeroPred10 ++ [z]).map norm_integral_eq_of_measurable_lem).sum ≤ ((k + 1 : ℕ) : ℝ) * r'
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h_eq_hyp_9622 : (s.IsSchemesCurvesNeZeroPred10.map norm_integral_eq_of_measurable_lem).sum ≤ k * r' := h3
        push_cast
        linarith
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact h4 w hw
        · rw [List.mem_singleton.1 hw]
          exact hz

end ArtinDedekindLSeries.ArtinGaloisNs748
