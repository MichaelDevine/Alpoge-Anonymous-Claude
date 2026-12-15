module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLe
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs2912
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_eq_lem_10068 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x : X) :
    norm_integral_eq_of_measurable_lem x = dist x 0 := by
  have h := convex_measure_le_lem_3588 (0 : X) x
  rw [convex_measure_eq_lem_2438] at h
  rw [← h, dist_comm]

private theorem artin_galois_le_lem_718 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_eq_lem_7224 x y (0 : X) 0
  rw [convex_measure_eq_lem_2852] at h
  simpa only [artin_galois_eq_lem_10068] using h

private theorem artin_galois_eq_zero_lem_340 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (s : Finset ι) :
    core_arithmetic_prop_lem_1546 s (fun _ => (0 : X)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, convex_measure_eq_lem_2852]

private theorem sum_le_lem_458 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) (u : ι → X) : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  have h := sum_le_lem_206 s u (fun _ => (0 : X))
  rw [artin_galois_eq_zero_lem_340] at h
  simpa only [artin_galois_eq_lem_10068] using h

theorem artin_galois_le_lem_2268 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ X₀ : towerBound → convexMeasureDef_696 E.w.D F.q, MatrixLinearNs1134 (fun ω => (X₀ ω, fun k => F.CombinatoricsGraphNs270 k ω)) →
      norm_integral_eq_of_measurable_lem (artinGaloisDef_226 F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := by
  intro κ
  obtain ⟨c₁, hc₁⟩ := ArtinGaloisNs2912.artin_galois_eq_lem_1042 (L := L)
  obtain ⟨c₂, hc₂⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_46 (L := L) κ
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hq₁ : ArtinDedekindLSeries.ConvexMeasureNs1540 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_step_hyp_40824 : MatrixLinearNs1134 X₀ := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := X₀) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω) hU
  have hXs : MatrixLinearNs1134 (fun ω k => F.CombinatoricsGraphNs270 k ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X₀) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω) hU
  have h_step_hyp_7792 : ∀ k, MatrixLinearNs1134 (F.CombinatoricsGraphNs270 k) := ((convex_measure_iff_lem_316 (E := F.CombinatoricsGraphNs270)).mp hXs).1
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.convex_measure_le_lem_1730
  have val_fld_588 : (1 : ℝ) ≤ E.Z ^ κ := hM1.trans hM
  have hrd : ∀ (q : ℕ) [NeZero q] (X : towerBound → convexMeasureDef_696 E.w.D q), ArtinDedekindLSeries.ConvexMeasureNs1540 E.w E.sc F.m q → MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y q X) ≤ E.sc.T := by
    intro q _ X hq hX
    have h := hc₂ E (hE.mono (by omega)) (ν := Unit) (μ := Empty) F.m (fun _ => F.y) (fun _ => q)
      (fun _ => X) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (by simpa using val_fld_588) (by simpa using zero_le_one.trans val_fld_588)
      (fun _ => ⟨F.prop_fld_1336, F.m_le_n, F.prop_fld_72, ArtinGaloisNs2912.artin_galois_eq_lem_1854 F, hq⟩)
      (fun _ => hX) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h' : E.CoreArithmeticNs236 (E.ℛ.matrix_linear_exists_lem_470 F.y q X) := by
      simpa [core_arithmetic_prop_lem_1546] using h
    exact h'.1.2
  have hy₀ : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q X₀) ≤ E.sc.T := hrd F.q X₀ F.adm h_step_hyp_40824
  have core_arithmetic_eq_lem_9086 : norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ≤ F.M * E.sc.T := by
    show norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 k)) ≤ F.M * E.sc.T
    refine (sum_le_lem_458 _ _).trans ?_
    calc ∑ k : Fin F.M, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 k)) ≤ ∑ _k : Fin F.M, E.sc.T :=
          Finset.sum_le_sum fun k _ => hrd F.q₁ (F.CombinatoricsGraphNs270 k) hq₁ (h_step_hyp_7792 k)
      _ = F.M * E.sc.T := by simp
  have val_fld_2864 : 0 ≤ E.sc.T :=
    (show 0 ≤ norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q X₀) by rw [artin_galois_eq_lem_10068]; exact dist_nonneg).trans hy₀
  calc norm_integral_eq_of_measurable_lem (artinGaloisDef_226 F X₀) ≤ norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q X₀) + norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 := artin_galois_le_lem_718 _ _
    _ ≤ E.sc.T + F.M * E.sc.T := add_le_add hy₀ core_arithmetic_eq_lem_9086
    _ = (F.M + 1) * E.sc.T := by ring
    _ ≤ 2 * E.Z ^ κ * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) val_fld_2864

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs2912

end
