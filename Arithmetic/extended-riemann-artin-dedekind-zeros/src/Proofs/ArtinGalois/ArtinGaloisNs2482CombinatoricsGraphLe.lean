module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs736ArtinGalois1478
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs2864ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs3198ArtinGalois686

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisNs2482
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem combinatorics_graph_le_lem_520 {E : SchemesCurvesNs564 L} (x y : E.w.W.M.F) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h1 : dist (x ⊞₂ y) x = norm_integral_eq_of_measurable_lem y := by
    rw [dist_comm]
    exact CoreArithmeticNs3666.convex_measure_le_lem_3588 x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + norm_integral_eq_of_measurable_lem y
  linarith

theorem sum_le_lem_1132 {E : SchemesCurvesNs564 L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (combinatorics_graph_le_lem_520 _ _).trans (by linarith)

theorem convex_measure_eq_zero_lem_830 {E : SchemesCurvesNs564 L} (u : Empty → E.w.W.M.F) : core_arithmetic_prop_lem_1546 Finset.univ u = 0 := by
  simp [core_arithmetic_prop_lem_1546]

theorem artin_galois_exists_lem_672 {E : SchemesCurvesNs564 L} (u : Unit → E.w.W.M.F) : core_arithmetic_prop_lem_1546 Finset.univ u = u () := by
  simp [core_arithmetic_prop_lem_1546]

theorem mvpolyPolyDef_574 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.CoreArithmeticNs236 (F.CoreArithmeticNs1612 w) ∧ (F.CoreArithmeticNs1612 w).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (F.CoreArithmeticNs1612 w) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ArtinDedekindLSeries.ArtinGaloisNs736.card_le_lem_46 (L := L) κ
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs2864.artin_galois_le_lem_482 (L := L)
  obtain ⟨c₃, h₃⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_878 (L := L) 0
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM w hw => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_eq_hyp_5914 : E.ArtinGaloisNs1154 F.m F.c F.q := (h₂ E h_step_hyp_29610 F).1 F.c (by simp) F.q (by simp)
  have hU : ∀ k, MatrixLinearNs1134 (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 k)) := (ArtinGaloisNs3198.artin_galois_prop_lem_1988 F).2.2.1
  have hT : E.CoreArithmeticNs236 (F.CoreArithmeticNs1612 w) := by
    have h := h₁ E h_step_hyp_23638 (ν := Fin F.M) (μ := Empty) F.m (fun _ => F.c) (fun _ => F.q)
      (fun k => E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 k)) (fun _ => PUnit) (fun j => j.elim) w (fun _ => 0)
      (by simpa using hM) (by simp; positivity) (fun _ => h_eq_hyp_5914) hU (fun j => j.elim) (fun j => j.elim)
      (fun k => hw k) (fun j => j.elim)
    rw [convex_measure_eq_zero_lem_830, convex_measure_eq_lem_2852] at h
    exact h
  refine ⟨hT, hT.1.1, ?_⟩
  have h_eq_hyp_9468 : ∀ k, norm_integral_eq_of_measurable_lem (F.coreArithmeticDef_926 k) ≤ E.Z := by
    intro k
    have h := h₃ E h_eq_hyp_5152 (ν := Unit) F.m (fun _ => F.c) (fun _ => F.q) (fun _ => E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 k))
      (by simp) (fun _ => h_eq_hyp_5914) (fun _ => hU k)
    simpa [SchemesCurvesNs564.artinGaloisDef_332, artin_galois_exists_lem_672, ArtinGaloisNs3050.coreArithmeticDef_926] using h
  calc norm_integral_eq_of_measurable_lem (F.CoreArithmeticNs1612 w) ≤ ∑ k, norm_integral_eq_of_measurable_lem (w k • F.coreArithmeticDef_926 k) := sum_le_lem_1132 _ _
    _ ≤ ∑ _k : Fin F.M, E.Z := by
        gcongr with k
        rw [convex_measure_eq_lem_6884]
        have hwk : (w k : ℝ) ≤ 1 := by exact_mod_cast hw k
        have hn := convex_measure_eq_zero_lem_728 (F.coreArithmeticDef_926 k)
        nlinarith [h_eq_hyp_9468 k, (w k).2]
    _ = F.M * E.Z := by simp
    _ ≤ E.Z ^ κ * E.Z := by gcongr
    _ = E.Z ^ (κ + 1) := by ring

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisNs2482

end
