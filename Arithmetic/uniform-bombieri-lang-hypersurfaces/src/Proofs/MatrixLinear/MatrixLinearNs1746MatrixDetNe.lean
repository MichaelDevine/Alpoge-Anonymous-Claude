module

public import Proofs.ConvexMeasure.MatrixLinearNs1746FixedConvexMeasureFixed

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ConvexMeasureNs860 dep)

def IsMatrixDetNeZeroPred8 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (MatrixLinearNs2330 τ c N')
def card_le_of_mvpoly_poly_lem_20 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c : ℝ) : ℝ := (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def ConvexMeasureNs1494 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem card_le_lem_458 : 100 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) ≤ 1 := by linarith [S.ok.card_le_lem_534, S.ok.ε_pos]
theorem convex_measure_le_lem_1378 : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.card_le_lem_534, S.ok.ε_pos]
theorem matrix_linear_le_lem_2230 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c N' : ℝ) : 0 ≤ IsMatrixDetNeZeroPred8 S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
theorem matrix_linear_le_lem_1098 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : IsMatrixDetNeZeroPred8 S τ c N₁ ≤ IsMatrixDetNeZeroPred8 S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (convex_measure_le_lem_1516 hc hN) S.ok.r_pos.le
theorem matrix_linear_le_lem_1240 : S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤ 2 * S.X.convexMeasureDef_642 S.P := by
  have pos : 0 ≤ S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) := matrix_linear_le_lem_2230 S 0 0 _
  have sum_ne_zero_of_abs_lem := (abs_le.1 S.card_abs_le_lem_52).1
  nlinarith [card_le_lem_458 S]
theorem combinatorics_graph_le_lem_76 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c : ℝ) : IsMatrixDetNeZeroPred8 S τ c S.P.N ≤ 2 * S.X.convexMeasureDef_642 S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (convex_measure_ne_lem_70 _ _ _)) S.ok.r_pos.le) (matrix_linear_le_lem_1240 S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩

theorem card_abs_le_lem_20 (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c : ℝ) : |(convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real (S.P.absDef_52 (MatrixLinearNs2330 τ c S.P.N)) - IsMatrixDetNeZeroPred8 S τ c S.P.N| ≤
    20 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  have flat := S.ok.measurable_le_fld _ (measurable_abs_le_lem_32 τ c S.P.N) fun x hx β =>
    ⟨(convex_measure_ne_lem_108 τ c _ x hx β).1, by linarith [(convex_measure_ne_lem_108 τ c _ x hx β).2, S.convex_measure_le_lem_744]⟩
  have pos : 0 ≤ 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_76 S τ c) pos).trans_eq (by ring))

theorem card_le_lem_1018 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ConvexMeasureNs860 dep) (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c : ℝ), ConvexMeasureNs1494 τ →
    IsMatrixDetNeZeroPred8 S τ (c + 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) ≤
      IsMatrixDetNeZeroPred8 S τ c S.P.N + C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C, hC, IsSumZmodLePred8⟩ := convex_measure_exists_lem_170 (WittSubspaceNs1048.ConvexMeasureNs106 dep)
  refine ⟨8 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.convex_measure_le_lem_1602]
  have hε := S.ok.ε_pos
  have card_le_lem_910 := (IsSumZmodLePred8 S.P.N (4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) S.convex_measure_le_lem_744 (by positivity)
    (by linarith [card_le_lem_242 S, S.convex_measure_le_lem_744])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ / S.P.N = 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := by
    rw [S.ok.abelian_heights_eq_lem_1160, div_eq_iff S.convex_measure_le_lem_744.ne']
    ring
  rw [ratio] at card_le_lem_910
  have matrixDef_808 := mul_le_mul_of_nonneg_left card_le_lem_910 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (matrix_linear_le_lem_1240 S)
    (show 0 ≤ C * (4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) by positivity)
  unfold IsMatrixDetNeZeroPred8
  linarith

variable {S} {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {C₀ : ℝ}
theorem abs_le_lem_834 (h : S.GeneralPosition t C₀) : |S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)

theorem abs_le_lem_1570 (h : S.GeneralPosition t C₀) {τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ} (hτ : ConvexMeasureNs1494 τ) (c : ℝ) :
    IsMatrixDetNeZeroPred8 S τ c S.P.N ≤ card_le_of_mvpoly_poly_lem_20 S τ c * matrixLinearDef_900 (S.abelianHeightsDef_4 t) + 2 * |C₀| * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  have count := mul_le_mul_of_nonneg_right (ncard_prod_le_lem (w := fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2)
    (fun β => convex_measure_le_lem_26 S _) (fun β => (hτ.1 β).1) c S.P.N) (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (S.abelianHeightsDef_4 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (abs_le_lem_834 h)).1
    (measureReal_nonneg (μ := volume) (s := MatrixLinearNs2330 τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_76 S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold IsMatrixDetNeZeroPred8 card_le_of_mvpoly_poly_lem_20 ConvexMeasureNs860.prodDef_138 at *
  rw [convex_measure_eq_lem_1920] at count
  linarith

theorem card_le_lem_886 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ConvexMeasureNs860 dep) t, S.GeneralPosition t C₀ →
    ∀ (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c c' : ℝ), ConvexMeasureNs1494 τ → c + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) ≤ c' + 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ →
      card_le_of_mvpoly_poly_lem_20 S τ c * matrixLinearDef_900 (S.abelianHeightsDef_4 t) ≤ IsMatrixDetNeZeroPred8 S τ c' S.P.N + C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C, hC, card_le_lem_910⟩ := card_le_lem_1018 dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.convex_measure_lt_lem_122
  have count := mul_le_mul_of_nonneg_right (card_ncard_prod_le_lem_2 (w := fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2)
    (fun β => convex_measure_le_lem_26 S _) hτ.1 c S.P.N) (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (S.abelianHeightsDef_4 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (abs_le_lem_834 h)).2 (measureReal_nonneg (μ := volume)
    (s := MatrixLinearNs2330 τ (c + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) (S.P.N + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))))
  have wide : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * 1 ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.convex_measure_le_lem_1602]) (Nat.cast_nonneg _)
  have sum_ne_zero_of_abs_lem := (matrix_linear_le_lem_1098 S τ hc (N₁ := S.P.N + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) (by linarith)).trans (card_le_lem_910 S τ c' hτ)
  have small : C * S.P.ε * S.X.convexMeasureDef_642 S.P ≤ C * 1 * S.X.convexMeasureDef_642 S.P := by gcongr; exact convex_measure_le_lem_1378 S
  have bound : IsMatrixDetNeZeroPred8 S τ (c + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) (S.P.N + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) ≤ (2 + C) * S.X.convexMeasureDef_642 S.P := by
    linarith [combinatorics_graph_le_lem_76 S τ c']
  have matrixDef_808 := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold IsMatrixDetNeZeroPred8 card_le_of_mvpoly_poly_lem_20 ConvexMeasureNs860.prodDef_138 at *
  rw [convex_measure_eq_lem_1920] at count
  linarith

variable (S)
theorem convex_measure_iff_lem_96 (ω : ι → ℝ) (c : ℝ) (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) :
    a ∈ matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WittSubspaceNs1048.matrixLinearDef_1512 S.p 1 a < S.P.N ∧ WittSubspaceNs1048.matrixLinearDef_1512 S.p ω a ≤ c := by
  have := convex_measure_lt_lem_2 S
  simp only [prime_sum_eq_lem, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity

theorem finrank_eq_of_submodule_lem_20 (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (b : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)) :
    matrixLinearDef_900 (S.submoduleDef_14 t b) = Module.finrank (CoreArithmeticNs2718 S.p) b * matrixLinearDef_900 (S.abelianHeightsDef_4 t) := by
  rw [ConvexMeasureNs860.submoduleDef_14, finrank_eq_of_submodule_lem_26, LinearEquiv.finrank_map_eq]

theorem matrix_linear_le_of_submodule_lem_24 (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) {b b' : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)} (h : b ≤ b') :
    S.submoduleDef_14 t b ≤ S.submoduleDef_14 t b' := matrix_linear_iff_of_submodule_lem_38.2 fun v core_arithmetic_eq_lem_15176 => matrix_linear_iff_of_submodule_lem_38.1 le_rfl v (Submodule.map_mono h core_arithmetic_eq_lem_15176)

theorem mvpoly_poly_finrank_le_lem_18 (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.submoduleDef_160 z T θ ≤ S.submoduleDef_160 z T θ' := by
  rw [ConvexMeasureNs860.submoduleDef_160, ConvexMeasureNs860.submoduleDef_160, ← S.h.dist.prop_fld_2186 _ S.convex_measure_le_lem_1372, ← S.h.dist.prop_fld_2186 _ S.convex_measure_le_lem_1372]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))

theorem finrank_eq_lem_126 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (CoreArithmeticNs2718 S.p) (S.submoduleDef_160 z T θ) : ℝ) = card_le_of_mvpoly_poly_lem_20 S (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β) θ := by
  rw [ConvexMeasureNs860.submoduleDef_160, WittSubspaceNs1048.finrank_ncard_abs_le_lem, card_le_of_mvpoly_poly_lem_20]
  simp only [sum_lt_lem_114]
  exact congrArg (fun s : Set (WittSubspaceNs1048.CombinatoricsGraphNs4 dep) => (s.ncard : ℝ)) (Set.ext fun a => (convex_measure_iff_lem_96 S _ θ a).symm)

theorem finrank_card_le_lem_32 (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) : ℝ) ≤
    Module.finrank (CoreArithmeticNs2718 S.p) (S.submoduleDef_256 ω γ) + card_le_of_mvpoly_poly_lem_20 S (fun β => ω β.1.1) γ := by
  have fin := convex_measure_eq_lem_1568 (w := fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) fun β => convex_measure_le_lem_26 S _
  have total := convex_measure_iff_lem_96 S 0 0
  rw [S.log_height_exp_card_exists_lem, ConvexMeasureNs860.submoduleDef_256, WittSubspaceNs1048.finrank_ncard_abs_le_lem_4, card_le_of_mvpoly_poly_lem_20, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (convex_measure_iff_lem_96 S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [prime_sum_eq_lem]⟩

theorem matrix_linear_eq_lem_6252 {T : Finset ι} (h : (InjSurjStruct dep T).Nonempty) : ConvexMeasureNs1494 fun β => (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [polynomial_rings_prop_of_mvpoly_poly_lem_412, hβ]⟩
  by_cases h : β ∈ InjSurjStruct dep T <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, h]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
