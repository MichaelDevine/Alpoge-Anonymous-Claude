module

public import Proofs.ArtinGalois.ArtinGaloisNs2062ArtinGalois936
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2062
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_zero_lem_174 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ArtinGaloisNs950 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : towerBound → convexMeasureDef_696 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.ArtinGaloisStruct502 f n m F Λ → f a τ i ≠ 0 →
      ConvexMeasureNs1540 E.w E.sc m q → E.IsArtinGaloisLePred72 m (2 * F) q → MatrixLinearNs1134 X →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i))) F
               (E.IsLogExpLePred8 (τ, i)))) q X))
        (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (artinGaloisDef_936 E (E.artinGaloisDef_1282 (sumDef_508 f)) F (E.IsLogExpLePred8 (τ, i)))) q X)) ≤
        (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.matrix_card_le_lem_36 hH 0 k
  refine ⟨c₁, fun E hE ι _ _ f n m F Λ q _ X a τ i hI matrix_eq_lem_2288 h_step_hyp_14174 h_step_hyp_59220 hX => ?_⟩
  obtain ⟨-, h_step_hyp_47076, h_step_hyp_46990, -, -, h_step_hyp_24592, h_le_hyp_16, h_mem_hyp_2414, hdR, hap, h_le_hyp_7034, h_step_hyp_3706, h_step_hyp_48942⟩ := artin_galois_eq_lem_5468 E hI matrix_eq_lem_2288 h_step_hyp_14174
  have hS : E.SchemesCurvesNs40 m F q := E.artin_galois_eq_lem_1920 h_step_hyp_59220
  have hm1 : 1 ≤ m := hI.core_arithmetic_le_lem_838.trans hI.n_le_m
  have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 (fun _ : Option Empty => X) := by
    unfold SchemesCurvesNs564.IsArtinGaloisPropPred54
    exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.funUnique (Option Empty) _).symm
  have hpr : ∀ j : Option Empty, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 F ((fun _ : Option Empty => X) j) ω ≠
      E.matrixDef_884 1 F (fun _ : Option Empty => X) j ω) ≤ E.sc.τ / 16 := by
    intro j
    have e : ∀ ω, E.matrixDef_884 1 F (fun _ : Option Empty => X) j ω = E.tensor_liouville_le_lem_2 F X ω := by
      intro ω
      have hj : j = default := Subsingleton.elim j default
      subst hj
      simp only [SchemesCurvesNs564.matrixDef_884]
      rw [Fintype.sum_unique, Matrix.one_apply_eq, one_smul]
    simp only [e, ne_eq, not_true_eq_false]
    have h0 : card_abs_prod_le_lem (fun _ : towerBound => False) = 0 := by simp [card_abs_prod_le_lem]
    rw [h0]
    have := E.sc.core_arithmetic_lt_lem_244
    positivity
  have h := h₁ E hE (μ := Empty) m F (artinGaloisDef_1080 (E.IsLogExpLePred8 (τ, i)).1 (E.IsLogExpLePred8 (τ, i)).2 F)
    (IsArtinGaloisNeZeroPred24 E F (E.IsLogExpLePred8 (τ, i)))
    (fun _ => E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i))) F (E.IsLogExpLePred8 (τ, i))))
    (fun _ => E.convex_measure_ne_zero_lem_166 (artinGaloisDef_936 E (E.artinGaloisDef_1282 (sumDef_508 f)) F (E.IsLogExpLePred8 (τ, i)))) 1 (fun _ => q) (fun _ => q)
    (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) hm1 hI.prop_fld_72 hI.combinatorics_graph_le_lem_680 h_mem_hyp_2414 hdR hap h_le_hyp_7034 h_step_hyp_3706 h_step_hyp_48942
    (fun _ => h_step_hyp_47076) (fun _ => h_step_hyp_46990) (fun _ => h_step_hyp_24592) (fun _ => h_le_hyp_16) (fun _ => hS) (fun _ => hS) matrix_eq_zero_lem_168 matrix_eq_zero_lem_168 hpr
  simpa [SchemesCurvesNs564.artinGaloisDef_332, Finset.univ_unique, convex_measure_mem_lem_64] using h

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2062

end
