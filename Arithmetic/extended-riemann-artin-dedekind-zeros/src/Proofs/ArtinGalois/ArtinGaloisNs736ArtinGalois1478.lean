module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs736Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs36ExpLe562
public import Proofs.ArtinGalois.ArtinGaloisNs1632Sqrt14
import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs736
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_prop_lem_1478 {w : Quantitative.CombinatoricsGraphNs232 L} {ρ ρ' o o' : ℝ} {z : w.W.M.F} (h : PolynomialRingsNs1660 w.toExt ρ o z) (hρ : ρ ≤ ρ')
    (ho : o ≤ o') : PolynomialRingsNs1660 w.toExt ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := h
  exact ⟨z', ConvexMeasureExactNs.mono hz' hρ, hd.trans ho⟩

private theorem card_prop_lem_36 {w : Quantitative.CombinatoricsGraphNs232 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) {ρ o : ℝ}
    (h : ∀ i ∈ s, PolynomialRingsNs1660 w.toExt ρ o (u i)) : PolynomialRingsNs1660 w.toExt (s.card * ρ) (s.card * o) (core_arithmetic_prop_lem_1546 s u) := by
  have key : ∀ l : List σ, (∀ i ∈ l, PolynomialRingsNs1660 w.toExt ρ o (u i)) →
      PolynomialRingsNs1660 w.toExt (l.length * ρ) (l.length * o) ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, ConvexMeasureNs2096.convex_measure_le_lem_2760 (by simp), by simp⟩
    | cons x l ih =>
      intro hl
      have hx := hl x (by simp)
      have hr := ih fun i hi => hl i (by simp [hi])
      have e1 : ((x :: l).length : ℝ) * ρ = ρ + l.length * ρ := by rw [List.length_cons]; push_cast; ring
      have e2 : ((x :: l).length : ℝ) * o = o + l.length * o := by rw [List.length_cons]; push_cast; ring
      rw [List.map_cons, List.foldr_cons, e1, e2]
      exact ArtinGaloisNs36.artin_galois_prop_lem_3118 hx hr
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.length_toList s]
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem artin_galois_eq_zero_lem_582 {w : Quantitative.CombinatoricsGraphNs232 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i ∈ s, (u i).integrable_integral_eq_of_tendsto_lem = 0) : (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = 0 := by
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).integrable_integral_eq_of_tendsto_lem = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using FilteredRingGrading.convex_measure_eq_zero_lem_854
    | cons x l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, FilteredRingGrading.convex_measure_eq_lem_1062, hl x (by simp), ih fun i hi => hl i (by simp [hi]),
        add_zero]
  unfold core_arithmetic_prop_lem_1546
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem combinatorics_graph_le_lem_1850 {w : Quantitative.CombinatoricsGraphNs232 L} (x y : w.W.M.F) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := by
  have h0 : ∀ z : w.W.M.F, norm_integral_eq_of_measurable_lem z = dist 0 z := fun z => by rw [← convex_measure_le_lem_3588 (0 : w.W.M.F) z, convex_measure_eq_lem_2438]
  rw [h0 x, h0 y, dist_comm x y]
  exact dist_triangle _ _ _

theorem card_le_lem_46 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → ConvexMeasureNs884 L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, towerBound → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, MatrixLinearNs1134 (X i)) → (∀ j, MatrixLinearNs1134 (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.CoreArithmeticNs236 ((core_arithmetic_prop_lem_1546 Finset.univ fun i => s i • E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ⊞₂
        core_arithmetic_prop_lem_1546 Finset.univ fun j => t j • IsMvpolyPolyIdealEqZeroPred12 E.w.W (Y j)) := by
  intro κ
  obtain ⟨c₀, hc₀⟩ := sqrt_prop_lem_2 (L := L)
  refine ⟨max c₀ (4 * κ + 4), ?_⟩
  intro E hE ν μ _ _ _ _ m a q _ X Γ _ Y s t hν hμ hF hX hY hΓ hs ht
  have h_step_hyp_40588 : E.ConvexMeasureSitesNs2 c₀ := hE.mono (le_max_left _ _)
  have hZT : E.Z ^ (max c₀ (4 * κ + 4)) ≤ E.sc.T := hE.2.1
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) ≤ E.Z := zero_le_one.trans val_fld_588
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, k ≤ 4 * κ + 4 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ val_fld_588 (hk.trans (le_max_right _ _))).trans hZT
  have h_eq_hyp_7790 : (10 : ℝ) ^ 8 ≤ E.sc.T := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) E.prop_fld_1142 4
      _ ≤ E.sc.T := deriv_coeff_nat_deg_le_lem_6 4 (by omega)
  have h_sqrt_le_hyp_14 : 4 * E.Z ^ κ ≤ Real.sqrt E.sc.T := by
    have hsq : (4 * E.Z ^ κ) ^ 2 ≤ E.sc.T := by
      calc (4 * E.Z ^ κ) ^ 2 = 16 * E.Z ^ (2 * κ) := by ring
        _ ≤ E.Z * E.Z ^ (2 * κ) := mul_le_mul_of_nonneg_right (by linarith [E.prop_fld_1142]) (by positivity)
        _ = E.Z ^ (2 * κ + 1) := by ring
        _ ≤ E.sc.T := deriv_coeff_nat_deg_le_lem_6 _ (by omega)
    calc 4 * E.Z ^ κ = Real.sqrt ((4 * E.Z ^ κ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt hsq
  have h_step_hyp_58618 : E.Z ^ κ ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h_le_hyp_1842 : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg h_diff_hyp κ) h_le_hyp_1842 (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact deriv_coeff_nat_deg_le_lem_6 _ (by omega)
  have hs1 : (1 : ℝ) ≤ Real.sqrt E.sc.T := by simpa using Real.sqrt_le_sqrt val_fld_5822
  have h_sqrt_hyp_48 : Real.sqrt E.sc.T * Real.sqrt E.sc.T = E.sc.T := Real.mul_self_sqrt val_fld_2864.le
  have hN : (Fintype.card ν : ℝ) + Fintype.card μ ≤ Real.sqrt E.sc.T / 2 := by linarith
  have hrd : ∀ i ∈ (Finset.univ : Finset ν),
      PolynomialRingsNs1660 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (s i • E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) :=
    fun i _ => ArtinGaloisNs36.artin_galois_prop_lem_1436 (hs i) (hc₀ E h_step_hyp_40588 m (q i) (a i) (X i) (hF i) (hX i))
  have matrix_linear_exists_lem_288 : ∀ j ∈ (Finset.univ : Finset μ),
      PolynomialRingsNs1660 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (t j • IsMvpolyPolyIdealEqZeroPred12 E.w.W (Y j)) := by
    intro j _
    refine ArtinGaloisNs36.artin_galois_prop_lem_1436 (ht j) (ArtinGaloisNs1632.sqrt_prop_lem_14 E.w (hY j).1 h_eq_hyp_7790 ?_)
    rw [(hY j).H]
    exact (hΓ j).trans h_step_hyp_58618
  have h_le_hyp_1140 := ArtinGaloisNs36.artin_galois_prop_lem_3118 (card_prop_lem_36 _ _ hrd) (card_prop_lem_36 _ _ matrix_linear_exists_lem_288)
  rw [Finset.card_univ, Finset.card_univ] at h_le_hyp_1140
  have hρ : (Fintype.card ν : ℝ) * Real.sqrt E.sc.T + Fintype.card μ * Real.sqrt E.sc.T ≤ E.sc.T / 2 := by
    have := mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg E.sc.T)
    nlinarith
  have ho : (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ := by
    have h_step_hyp_44056 : (Fintype.card ν : ℝ) + Fintype.card μ ≤ E.sc.T := by nlinarith
    calc (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹
        = ((Fintype.card ν : ℝ) + Fintype.card μ) * (E.sc.T ^ 3)⁻¹ := by ring
      _ ≤ E.sc.T * (E.sc.T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right h_step_hyp_44056 (by positivity)
      _ = (E.sc.T ^ 2)⁻¹ := by field_simp
  have hB : (E.sc.T ^ 2)⁻¹ ≤ E.sc.T / 2 := (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)).trans (by linarith)
  unfold SchemesCurvesNs564.CoreArithmeticNs236 ConvexMeasurePermNs
  refine ⟨⟨?_, ?_⟩, artin_galois_prop_lem_1478 h_le_hyp_1140 (hρ.trans (by linarith)) ho⟩
  ·
    have hm1 : ∀ i ∈ (Finset.univ : Finset ν), (s i • E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)).integrable_integral_eq_of_tendsto_lem = 0 := by
      intro i _
      have hmem : (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i), E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ∈ artinGaloisDef_328 E.ℛ E.g :=
        ⟨m, q i, inferInstance, a i, a i, X i, (hF i).1, (hF i).2.1, (hF i).2.2.2.1, (hF i).2.2.2.1,
          (hF i).2.2.2.2, hX i, rfl⟩
      have h0 : (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)).integrable_integral_eq_of_tendsto_lem = 0 := (E.indep.size _ _ hmem).1.1
      rw [FilteredRingGrading.integral_le_lem_12, h0, mul_zero]
    have matrix_linear_eq_zero_lem_508 : ∀ j ∈ (Finset.univ : Finset μ), (t j • IsMvpolyPolyIdealEqZeroPred12 E.w.W (Y j)).integrable_integral_eq_of_tendsto_lem = 0 := by
      intro j _
      have h0 : (IsMvpolyPolyIdealEqZeroPred12 E.w.W (Y j)).integrable_integral_eq_of_tendsto_lem = 0 := (E.w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (hY j).1)).1
      rw [FilteredRingGrading.integral_le_lem_12, h0, mul_zero]
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, artin_galois_eq_zero_lem_582 _ _ hm1, artin_galois_eq_zero_lem_582 _ _ matrix_linear_eq_zero_lem_508, add_zero]
  ·
    obtain ⟨z', hz', hd⟩ := h_le_hyp_1140
    have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (E.w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact E.w.W.mass
    have h_step_hyp_25994 := ConvexMeasureNs2096.convex_measure_le_lem_708 h_sum_hyp_258 (by positivity) hz'
    refine (combinatorics_graph_le_lem_1850 _ z').trans ?_
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs736

end
