module

public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart5
public import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2574
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_eq_lem_4516 {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {j n : ℕ}
    (ha : ConvexMeasureNs1910 j a) (hjn : j ≤ n) {R B e τ ε : ℝ} (J : w.ArtinGaloisNs814 ω β q j a R B e τ ε) :
    ∃ J' : w.ArtinGaloisNs814 ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, coreArithmeticDef_824 := J.coreArithmeticDef_824, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have matrix_eq_zero_lem_168 := J.names X hX
  unfold AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.WittSubspaceNs1054 at matrix_eq_zero_lem_168 ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω matrix_eq_zero_lem_168 le_rfl fun P _ hP E hE => ?_
  have h_exp_le_hyp_114 : MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o))) ≤ τ := hE
  have val_fld_2826 : MatrixLinearNs1134 (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j ∘ E) := h_exp_le_hyp_114.1.comp (inj_zmod_eq_lem_18 (p := (P : ℕ)) hjn)
  have h_step_hyp_26672 : ∀ o, E o = w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) →
      (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j ∘ E) o = w.matrix_linear_exists_lem_470 P j (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.IsMultiplicativeSpectrumPoint
    · rw [← w.zmod_eq_lem_788 hP' hjn, ZMod.castHom_apply]
    · simp [AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.matrix_linear_exists_lem_470, hP']
  have hpr : card_abs_prod_le_lem (fun o => (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j ∘ E) o ≠ w.matrix_linear_exists_lem_470 P j (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o))) ≤
      card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (h_step_hyp_26672 o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.combinatoricsGraphDef_32.cone_2 P n a E = w.combinatoricsGraphDef_32.cone_2 P j a (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j ∘ E) := by
    unfold AnalyticZeroFree.CombinatoricsGraphNs232.cone_2
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.convex_measure_eq_lem_5850 (w.combinatoricsGraphDef_32.sys P h7) ha hjn h_exp_le_hyp_114.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.ConvexMeasureNs1418 P j τ (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j ∘ E) (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) :=
    ⟨val_fld_2826, hpr.trans h_exp_le_hyp_114.2⟩
  exact hP _ hH

theorem artin_galois_eq_lem_9324 {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.ArtinGaloisNs814 ω β q n a R B e τ ε) :
    (h ▸ J : w.ArtinGaloisNs814 ω β q n a' R B e τ ε).Y = J.Y := by
  subst h
  rfl

theorem artin_galois_prop_of_log_card_lem_6 {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {b : ℕ → ℝ → ℝ≥0}
    {R B e τ ε e₁ : ℝ} (J : w.ArtinGaloisNs814 ω β q n b R B e τ ε) (hb : ConvexMeasureNs1910 n b) (κ : ℝ≥0) (hκ : κ ≤ 1)
    (hω : w.ArtinGaloisNs846 ω) (hε : 0 ≤ ε) (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (he₁ : 0 < e₁)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (R + 2) * (B + w.artinGaloisDef_1328 * (R + 2) * Real.log (2 * (R + 2) / e))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.ArtinGaloisNs814 ω β q n (κ • b) (2 * (R + 2)) (B + w.artinGaloisDef_1328 * (R + 2) * Real.log (2 * (R + 2) / e))
        (30 * e + e₁) τ (ε + e₁), ∀ X, J'.Y X = κ • J.Y X := by
  classical
  obtain ⟨J', hJ'⟩ := w.convex_measure_prop_of_log_card_lem_48 (Finset.univ : Finset Unit) (N := 1) (by simp) le_rfl (fun _ => b)
    (fun _ => κ) (fun _ => J) hω hε (fun _ _ => hb) (fun _ _ => hκ) hR hB he he1 he₁ rfl
    (by simpa using hΛ)
  have hst : (fun m μ => ∑ i ∈ (Finset.univ : Finset Unit), (fun _ => κ) i * (fun _ => b) i m μ) = κ • b := by
    funext m μ
    simp
  obtain ⟨val_fld_1388, h_step_hyp_40812⟩ := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs814.mono w (R' := 2 * (R + 2))
    (B' := B + w.artinGaloisDef_1328 * (R + 2) * Real.log (2 * (R + 2) / e)) (e' := 30 * e + e₁) (τ' := τ) (ε' := ε + e₁) (hst ▸ J')
    (le_of_eq (by simp)) (le_of_eq (by simp)) (le_of_eq (by simp)) le_rfl (le_of_eq (by simp))
  refine ⟨val_fld_1388, fun X => ?_⟩
  rw [h_step_hyp_40812, artin_galois_eq_lem_9324 w hst J', hJ' X]
  show ((Finset.univ : Finset Unit).toList.map fun _ => κ • J.Y X).foldr (· ⊞₂ ·) 0 = κ • J.Y X
  simp [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852]

theorem convex_measure_eq_zero_lem_998 {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.ConvexMeasureNs14 (0 : w.W.M.F) R B e := by
  have hr : ConvexMeasureExactNs (0 : w.W.M.F) 0 := ⟨(convex_measure_iff_lem_334 one_pos).2.1, (convex_measure_iff_lem_334 one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).matrix_linear_eq_lem_3254, (Ext.IsRat.matrix_linear_eq_lem_3254 (ConvexMeasureBasicNs2.polynomial_rings_exists_of_prime_lem_8 _) hr).mono ?_ ?_, ?_⟩
  · simp [FilteredRingGrading.convex_measure_eq_zero_lem_854]; linarith
  · rw [ConvexMeasureBasicNs2.log_height_eq_zero_lem_44]; linarith
  · have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact w.W.mass
    rw [ConvexMeasureNs64.abs_le_lem_2408 h_sum_hyp_258, FilteredRingGrading.convex_measure_eq_zero_lem_854, abs_zero];   exact he

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2574
