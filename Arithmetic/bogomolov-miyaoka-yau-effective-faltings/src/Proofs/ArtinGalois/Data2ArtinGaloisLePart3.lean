import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2ArtinGaloisNe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_le_lem_1144 : IsArtinGaloisEqPred1940 := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ S D h_eq_hyp_3386 hD
  subst h_eq_hyp_3386
  have hg : 2 ≤ genus k₀ F₀ := hD.genus ▸ hD.low.1
  have polynomial_rings_eq_lem_4466 := sp.forms I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ
  have hc (ν : Fin S.g) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).abelianHeightsDef_4 ν = (D.abelianHeightsDef_4 ν).map (φ i) := by
    filter_upwards [artin_galois_eventually_lem_14 hσ D.Q (D.G ν 2), artin_galois_eventually_lem_14 hσ D.Q (D.G ν S.n₀), artin_galois_eventually_lem_14 hσ D.Q fun j => D.X.D (D.G ν S.n₀ j),
      artin_galois_eventually_lem_14 hσ D.Q (D.G ν S.n₁), artin_galois_eventually_lem_14 hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ - 1)),
      artin_galois_eventually_lem_14 hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ + 1)), hX,
      eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.G ν S.n₀ j),
      eventually_all.mpr fun a => eventually_all.mpr fun j => sp.absDef_100 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b
        (D.u a) hD.branch _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 ((hD.cell ν).2.2 2 (witt_subspace_le_lem_868 _ _).1) j)] with i h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32
    simp only [← h7, (X i).hD, mul_one] at h_dvd_hyp_98
    simp only [SchemesCurvesNs262.abelianHeightsDef_4, SchemesCurvesNs262.push, PolynomialRingsNs50.map, h1, h2, h4, h5, core_arithmetic_eq_lem_23628, h_dvd_hyp_98, h3, h_eq_hyp_32]
    rfl
  filter_upwards [eventually_all.mpr hc, artin_galois_eventually_lem_14 hσ D.Q' D.f, artin_galois_eventually_lem_14 hσ D.Q₁ D.f₁, artin_galois_eventually_lem_108 hσ hX D.Q, artin_galois_eventually_lem_108 hσ hX D.Q',
    artin_galois_eventually_lem_108 hσ hX D.Q₁, (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2,
    (sp.val_fld_442 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b).1, artin_galois_eventually_lem_88 sp hl hσ hX hD.measurableDef_6.1,
    artin_galois_eventually_lem_88 sp hl hσ hX hD.measurableDef_6.2.1, artin_galois_eventually_lem_88 sp hl hσ hX hD.measurableDef_6.2.2, artin_galois_eventually_lem_26 sp hl hX,
    eventually_all.mpr fun ν => hl.const.matrix_linear_ne_zero_lem_18 (hD.cell ν).1,
    eventually_all.mpr fun ν => (hl.const.matrix_linear_ne_zero_lem_18 (hD.cell ν).2.1).and
      (hl.const.det ((D.abelianHeightsDef_4 ν).E.submatrix id S.σ)),
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w hw => (polynomial_rings_eq_lem_4466 w).2 hg
      (by have := artin_galois_le_lem_296 hD.low.2.1 hD.low.2.2.1 hw; omega) _ _ ((hD.cell ν).2.2 w hw),
    (polynomial_rings_eq_lem_4466 S.m).2 hg (by have := hD.low; omega) _ _ hD.basis.1, (polynomial_rings_eq_lem_4466 1).2 hg one_pos _ _ hD.basis.2, hl.const.one,
    hl.const.mvpoly_poly_eq_lem_20] with i h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12 h13 h_step_hyp_27294 h_norm_lt_hyp_10 h_norm_lt_hyp_22 h_le_hyp_4630 h_step_hyp_41014 h_eq_hyp_1574
  have hn : (D.push (X i) (φ i) (Φ i) (σ i)).abelian_heights_le_lem_14 = D.abelian_heights_le_lem_14.map (φ i) := by
    simp only [SchemesCurvesNs262.abelian_heights_le_lem_14, CombinatoricsGraphNs.map, funext h1]
    simp only [SchemesCurvesNs262.push, h2, h3, h4, h5, core_arithmetic_eq_lem_23628]
  refine ⟨⟨hD.low, h7.trans hD.genus, h_dvd_hyp_98.mpr hD.branch, ⟨h_eq_hyp_32, h_step_hyp_48100, h_step_hyp_13094⟩, ?_, fun ν => ⟨h13 ν, ?_, h_norm_lt_hyp_10 ν⟩, ⟨h_norm_lt_hyp_22, h_le_hyp_4630⟩,
    ?_⟩, hn⟩
  · have := hD.coreArithmeticDef_826
    simp only [ConvexMeasureNs1206, ← h12] at this
    exact this
  · rw [h1 ν]
    exact fun h => (h_step_hyp_27294 ν).1 ((h_step_hyp_27294 ν).2.trans h)
  · rw [hn]
    exact ⟨(congrArg (·.map (φ i)) hD.unit.1).trans (Matrix.map_one _ h_eq_hyp_1574 h_step_hyp_41014),
      (congrArg (·.map (φ i)) hD.unit.2).trans (Matrix.map_one _ h_eq_hyp_1574 h_step_hyp_41014)⟩

end Arithmetic2.Parshin.Data2
