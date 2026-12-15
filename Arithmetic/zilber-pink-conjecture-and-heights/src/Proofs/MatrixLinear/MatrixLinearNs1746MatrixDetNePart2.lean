module

public import Proofs.ConvexMeasure.MatrixLinearNs1746FixedConvexMeasureFixedPart2
import Proofs.ConvexMeasure.ConvexMeasureNs952SumIff66Part2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ConvexMeasureNs860 dep)

def IsMatrixDetNeZeroPred8 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (MatrixLinearNs2330 τ c N')
def card_le_of_mvpoly_poly_lem_20 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c : ℝ) : ℝ :=
  (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def ConvexMeasureNs1494 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem convex_measure_le_lem_1378 : S.P.ε ≤ 1 := by
  exact ConvexMeasureNs952.convex_measure_le_lem_1378 S
theorem matrix_linear_le_lem_1098 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) :
    IsMatrixDetNeZeroPred8 S τ c N₁ ≤ IsMatrixDetNeZeroPred8 S τ c' N₂ := by
  exact mul_le_mul_of_nonneg_left (convex_measure_le_lem_1516 hc hN) S.ok.r_pos.le
theorem matrix_linear_le_lem_1240 : S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤ 2 * S.X.convexMeasureDef_642 S.P := by
  exact ConvexMeasureNs952.convex_measure_le_lem_3506 S
theorem combinatorics_graph_le_lem_76 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c : ℝ) : IsMatrixDetNeZeroPred8 S τ c S.P.N ≤ 2 * S.X.convexMeasureDef_642 S.P := by
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (show MatrixLinearNs2330 τ c S.P.N ⊆ primeDef_218 _ S.P.N from fun x hx => ⟨hx.1, hx.2.1, by simp⟩)
    (convex_measure_ne_lem_70 _ _ _)) S.ok.r_pos.le).trans (matrix_linear_le_lem_1240 S)

theorem card_abs_le_lem_20 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c : ℝ) :
    |(convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real (S.P.absDef_52 (MatrixLinearNs2330 τ c S.P.N)) - IsMatrixDetNeZeroPred8 S τ c S.P.N| ≤
    20 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  refine (S.ok.measurable_le_fld _ (measurable_abs_le_lem_32 τ c S.P.N) fun x hx β => ⟨(convex_measure_ne_lem_108 _ _ _ x hx β).1, by
    linarith [(convex_measure_ne_lem_108 _ _ _ x hx β).2, S.convex_measure_le_lem_744]⟩).trans ?_
  have := mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_76 S τ c)
    (by positivity [S.ok.ε_pos] : (0 : ℝ) ≤ 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε)
  rw [IsMatrixDetNeZeroPred8] at this
  linarith

theorem card_le_lem_1018 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : ConvexMeasureNs860 dep) (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c : ℝ), ConvexMeasureNs1494 τ →
    IsMatrixDetNeZeroPred8 S τ (c + 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) ≤
      IsMatrixDetNeZeroPred8 S τ c S.P.N + C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C, hC, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_170 (WittSubspaceNs1048.ConvexMeasureNs106 dep)
  refine ⟨8 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * C, by positivity, fun S τ c hτ => ?_⟩
  set b := (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ)
  have hN := S.convex_measure_le_lem_744
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hε := S.ok.ε_pos
  have h := (core_arithmetic_eq_lem_15176 S.P.N (4 * b * S.P.Δ) hN (by rw [S.ok.abelian_heights_eq_lem_1160]; positivity) (by
    rw [S.ok.abelian_heights_eq_lem_1160]; nlinarith [mul_le_mul_of_nonneg_right (ConvexMeasureNs952.card_le_lem_342 S) hN.le])).2
      τ c hτ.1 hτ.2
  rw [show 4 * b * S.P.Δ / S.P.N = 4 * b * S.P.ε by rw [S.ok.abelian_heights_eq_lem_1160]; field_simp] at h
  have h1 := mul_le_mul_of_nonneg_left h S.ok.r_pos.le
  have h3 := mul_le_mul_of_nonneg_left (matrix_linear_le_lem_1240 S) (by positivity : 0 ≤ C * (4 * b * S.P.ε))
  simp only [IsMatrixDetNeZeroPred8]
  linarith

variable {S} {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {C₀ : ℝ}
theorem abs_le_lem_834 (h : S.GeneralPosition t C₀) : |S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r := by
  exact h.mass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) S.ok.ε_pos.le) S.ok.r_pos.le)

theorem abs_le_lem_1570 (h : S.GeneralPosition t C₀) {τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ} (hτ : ConvexMeasureNs1494 τ) (c : ℝ) :
    IsMatrixDetNeZeroPred8 S τ c S.P.N ≤ card_le_of_mvpoly_poly_lem_20 S τ c * matrixLinearDef_900 (S.abelianHeightsDef_4 t) + 2 * |C₀| * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  have h1 : S.prodDef_138 * volume.real (MatrixLinearNs2330 τ c S.P.N) ≤ card_le_of_mvpoly_poly_lem_20 S τ c :=
    ncard_prod_le_lem (ConvexMeasureNs952.convex_measure_le_lem_26 S) (fun β => (hτ.1 β).1) c S.P.N
  have h2 := (abs_le.1 (abs_le_lem_834 h)).1
  have h3 : S.P.r * volume.real (MatrixLinearNs2330 τ c S.P.N) ≤ 2 * S.X.convexMeasureDef_642 S.P := combinatorics_graph_le_lem_76 S τ c
  have core_arithmetic_eq_lem_15176 : 0 ≤ volume.real (MatrixLinearNs2330 τ c S.P.N) := measureReal_nonneg
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  have h5 := mul_le_mul_of_nonneg_left h1 (matrix_le_lem_220 (S.abelianHeightsDef_4 t))
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right
    (by linarith : S.P.r ≤ S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t) + |C₀| * S.P.ε * S.P.r) core_arithmetic_eq_lem_15176
  rw [IsMatrixDetNeZeroPred8]
  linarith

theorem card_le_lem_886 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ConvexMeasureNs860 dep) t, S.GeneralPosition t C₀ →
    ∀ (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c c' : ℝ), ConvexMeasureNs1494 τ →
      c + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) ≤
        c' + 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ →
      card_le_of_mvpoly_poly_lem_20 S τ c * matrixLinearDef_900 (S.abelianHeightsDef_4 t) ≤ IsMatrixDetNeZeroPred8 S τ c' S.P.N + C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C, hC, hl⟩ := card_le_lem_1018 dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hcc => ?_⟩
  set b := (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ)
  have hV : 0 ≤ volume.real (MatrixLinearNs2330 τ (c + b) (S.P.N + b)) := measureReal_nonneg
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hΔ : 1 ≤ S.P.Δ := by nlinarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134, convex_measure_le_lem_1378 S, S.ok.ε_pos]
  have h1 : card_le_of_mvpoly_poly_lem_20 S τ c ≤ S.prodDef_138 * volume.real (MatrixLinearNs2330 τ (c + b) (S.P.N + b)) :=
    card_ncard_prod_le_lem_2 (ConvexMeasureNs952.convex_measure_le_lem_26 S) hτ.1 c S.P.N
  have h2 := mul_le_mul_of_nonneg_right (abs_le.1 (abs_le_lem_834 h)).2 hV
  have h3 : S.P.r * volume.real (MatrixLinearNs2330 τ (c + b) (S.P.N + b)) ≤
      IsMatrixDetNeZeroPred8 S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) :=
    matrix_linear_le_lem_1098 S τ hcc (by nlinarith [mul_le_mul_of_nonneg_left hΔ hb, hb])
  have hk : 0 ≤ |C₀| * S.P.ε := mul_nonneg (abs_nonneg _) S.ok.ε_pos.le
  have h4 := hl S τ c' hτ
  have h5 := mul_le_mul_of_nonneg_left h3 hk
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left (show IsMatrixDetNeZeroPred8 S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) ≤
    (2 + C) * S.X.convexMeasureDef_642 S.P by nlinarith [combinatorics_graph_le_lem_76 S τ c', mul_nonneg hC S.convex_measure_lt_lem_122.le, convex_measure_le_lem_1378 S]) hk
  linarith [mul_le_mul_of_nonneg_right h1 (matrix_le_lem_220 (S.abelianHeightsDef_4 t))]

variable (S)
theorem convex_measure_iff_lem_96 (ω : ι → ℝ) (c : ℝ) (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) :
    a ∈ matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WittSubspaceNs1048.matrixLinearDef_1512 S.p 1 a < S.P.N ∧ WittSubspaceNs1048.matrixLinearDef_1512 S.p ω a ≤ c := by
  rw [prime_sum_eq_lem, prime_sum_eq_lem]
  simp only [matrix_linear_nonempty_lem_12, MatrixLinearNs2330, Set.mem_ofPred_eq, Pi.one_apply, one_mul]
  exact ⟨fun h => h.2, fun h => ⟨fun β => by positivity, h⟩⟩

theorem finrank_eq_of_submodule_lem_20 (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)
    (b : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)) :
    matrixLinearDef_900 (S.submoduleDef_14 t b) = Module.finrank (CoreArithmeticNs2718 S.p) b * matrixLinearDef_900 (S.abelianHeightsDef_4 t) := by
  rw [ConvexMeasureNs860.submoduleDef_14, finrank_eq_of_submodule_lem_26, LinearEquiv.finrank_map_eq]

theorem matrix_linear_le_of_submodule_lem_24 (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)
    {b b' : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)} (h : b ≤ b') :
    S.submoduleDef_14 t b ≤ S.submoduleDef_14 t b' := by
  exact matrix_linear_iff_of_submodule_lem_38.2 fun v core_arithmetic_eq_lem_15176 => matrix_linear_iff_of_submodule_lem_38.1 le_rfl v (Submodule.map_mono h core_arithmetic_eq_lem_15176)

theorem mvpoly_poly_finrank_le_lem_18 (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') :
    S.submoduleDef_160 z T θ ≤ S.submoduleDef_160 z T θ' := by
  rw [ConvexMeasureNs860.submoduleDef_160, ConvexMeasureNs860.submoduleDef_160, ← S.h.dist.prop_fld_2186 _ S.convex_measure_le_lem_1372, ← S.h.dist.prop_fld_2186 _ S.convex_measure_le_lem_1372]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a ha => le_trans ha h))

theorem finrank_eq_lem_126 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (CoreArithmeticNs2718 S.p) (S.submoduleDef_160 z T θ) : ℝ) = card_le_of_mvpoly_poly_lem_20 S (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β) θ := by
  rw [ConvexMeasureNs860.submoduleDef_160, WittSubspaceNs1048.finrank_ncard_abs_le_lem, card_le_of_mvpoly_poly_lem_20]
  simp_rw [sum_lt_lem_114]
  congr 2
  ext a
  exact (convex_measure_iff_lem_96 S (WittSubspaceNs1048.wittSubspaceDef_564 T) θ a).symm

theorem finrank_card_le_lem_32 (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) : ℝ) ≤
    Module.finrank (CoreArithmeticNs2718 S.p) (S.submoduleDef_256 ω γ) + card_le_of_mvpoly_poly_lem_20 S (fun β => ω β.1.1) γ := by
  have hw := ConvexMeasureNs952.convex_measure_le_lem_26 S
  rw [S.log_height_exp_card_exists_lem, ConvexMeasureNs860.submoduleDef_256, WittSubspaceNs1048.finrank_ncard_abs_le_lem_4, card_le_of_mvpoly_poly_lem_20, ← Nat.cast_add, Nat.cast_le]
  refine (Set.ncard_le_ncard (fun a ha => ?_) (((convex_measure_eq_lem_1568 hw 0 0 S.P.N).subset
    fun a ha => ConvexMeasureNs952.convex_measure_iff_lem_96.2 ha.1).union (convex_measure_eq_lem_1568 hw _ γ S.P.N))).trans
    (Set.ncard_union_le _ _)
  have h1 := ConvexMeasureNs952.convex_measure_iff_lem_96.1 ha
  exact (le_total γ _).imp (⟨h1, ·⟩) fun h => (convex_measure_iff_lem_96 S (fun l => (ω l : ℝ)) γ a).2 ⟨h1, h⟩

theorem matrix_linear_eq_lem_6252 {T : Finset ι} (h : (InjSurjStruct dep T).Nonempty) :
    ConvexMeasureNs1494 fun β => (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  exact ⟨fun β' => by by_cases hb : β' ∈ InjSurjStruct dep T <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, hb], β, by norm_num [polynomial_rings_prop_of_mvpoly_poly_lem_412, hβ]⟩

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
