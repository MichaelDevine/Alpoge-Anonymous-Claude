module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Abs46
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois108
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart7
import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
import Proofs.CoreArithmetic.FieldZmodEq1158
import Proofs.ConvexMeasure.FieldAbs364

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2674 (hR : AnalyticZeroFree.Field.Quantitative.IsPrimeCardExistsPred2 L) : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422)
    (p₀ : CoreArithmeticNs226 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328)
    (C : Chain2 g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (MatrixLinearNs1768 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.CoreArithmeticNs3984 k) sc.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
      (MatrixLinearNs1444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.M k) sc.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.coreArithmeticDef_534 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444))
          ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := core_arithmetic_prop_lem_3194 hR
  exact ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF MatrixLinearNs1768 MatrixLinearNs1444 => core_arithmetic_prop_lem_1056 w G C hF G.matrix_linear_mem_of_mvpoly_poly_lem_134 G.M MatrixLinearNs1768 MatrixLinearNs1444
    (fun j hj => G.core_arithmetic_le_lem_5482 hj.le) (fun j hj => G.core_arithmetic_le_lem_558 hj.le)
    (fun k hk => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).1)⟩

theorem artin_galois_lt_lem_260 (hR : AnalyticZeroFree.Field.Quantitative.IsPrimeCardExistsPred2 L) : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422)
    (p₀ : CoreArithmeticNs226 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328)
    (C : Chain2 g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (MatrixLinearNs1768 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.CoreArithmeticNs3984 k) sc.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
      (γ : convexMeasureDef_312),
      (∀ k < G.n, convex_measure_eq_lem_1760 γ (G.X k) = w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * w.artinGaloisDef_1058 1 G.R o) →
      dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • (γ • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)))
          ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := core_arithmetic_prop_lem_3194 hR
  refine ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF MatrixLinearNs1768 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with core_arithmetic_le_lem_1142 | hnpos
  · have h0 : G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768 = 0 := by simp [matrixLinearDef_1008, core_arithmetic_le_lem_1142, core_arithmetic_prop_lem_1546]
    rw [h0, convex_measure_eq_zero_lem_972]
    simp [core_arithmetic_le_lem_1142]
  obtain ⟨γ₀, h_step_hyp_7804, -, -, -, h_step_hyp_13934⟩ := G.convex_measure_ne_lem_28
  let ν : w.W.M.F → (w.norm_iff_lem p₀).T.toConvexMeasureNs1682.X := fun y => (w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • y)
  have h_step_hyp_44990 : ∀ (h : convexMeasureDef_312) (y : w.W.M.F), ν (h • y) = (w.polynomial_rings_eq_of_mvpoly_poly_lem_238 p₀).convexMeasureDef_598 h (ν y) := by
    intro h y
    show (w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • h • y) = (w.polynomial_rings_eq_of_mvpoly_poly_lem_238 p₀).convexMeasureDef_598 h ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • y))
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ← ConvexMeasureNs210.convex_measure_eq_lem_4068]
    exact w.toConvexMeasureReductionNs.artin_galois_eq_lem_2948 p₀ h (g.β.toNNReal • y)
  let x₀ := G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768
  let S₀ := core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 : ℕ × (L ≃ₐ[ℚ] L) =>
    (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 h_step_hyp_13470.1) (G.small (G.coreArithmeticDef_1846 0) h_step_hyp_13470.1 o)
  let S₁ := core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 : ℕ × (L ≃ₐ[ℚ] L) =>
    (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 h_step_hyp_13470.1) (G.small (G.coreArithmeticDef_1846 1) h_step_hyp_13470.1 o)
  let P₁ := core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 : ℕ × (L ≃ₐ[ℚ] L) =>
    (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X h_step_hyp_13470.1)))
  have h_step_hyp_592 : G.small (G.coreArithmeticDef_1846 0) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [coreArithmeticDef_1846]
  have h_eq_hyp_2056 : γ₀ • x₀ = S₀ := by
    show γ₀ • core_arithmetic_prop_lem_1546 _ _ = _
    rw [abs_eq_lem_178]
    refine convex_measure_eq_lem_5068 fun h_step_hyp_13470 h_step_hyp_41374 => ?_
    have hk' : h_step_hyp_13470.1 < G.n := Finset.mem_range.1 (Finset.mem_product.1 h_step_hyp_41374).1
    rw [(MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).eqv γ₀ (G.X h_step_hyp_13470.1) (G.artin_galois_eq_lem_5580 hk'), h_step_hyp_7804 h_step_hyp_13470.1 hk', h_step_hyp_592]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • core_arithmetic_prop_lem_1546 _ _ = _
    rw [abs_eq_lem_178, abs_eq_lem_178]
    refine convex_measure_eq_lem_5068 fun h_step_hyp_13470 h_step_hyp_41374 => ?_
    have hu := G.artin_galois_eq_lem_5580 (Finset.mem_range.1 (Finset.mem_product.1 h_step_hyp_41374).1)
    rw [(MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).eqv γ (G.X h_step_hyp_13470.1) hu, (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).eqv γ₀ _ (hu.convex_measure_eq_lem_1760 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_eq_hyp_2056, h_step_hyp_44990 γ₀ (γ • x₀), h_step_hyp_44990 γ₀ x₀]
    exact (((w.polynomial_rings_eq_of_mvpoly_poly_lem_238 p₀).convex_measure_eq_lem_5640 γ₀).dist_eq _ _).symm
  have h_step_hyp_47216 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 : ℕ × (L ≃ₐ[ℚ] L) =>
        (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 h_step_hyp_13470.1) (G.small (G.coreArithmeticDef_1846 c') h_step_hyp_13470.1 o)))
        (ν x₀) ≤ G.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → towerBound → 𝓞 L := fun j =>
      if j = G.n then fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.R o) else G.small (G.coreArithmeticDef_1846 c') j
    have core_arithmetic_eq_lem_15176 : ∀ j < G.n, v j = G.small (G.coreArithmeticDef_1846 c') j := fun j hj => if_neg (by omega)
    have key := core_arithmetic_prop_lem_1056 w G C hF v G.CoreArithmeticNs3984 MatrixLinearNs1768 MatrixLinearNs1768
      (fun j hj => by rw [core_arithmetic_eq_lem_15176 j hj]; exact G.core_arithmetic_eq_lem_3608 hc' hj)
      (fun j hj => by rw [core_arithmetic_eq_lem_15176 j hj]; exact G.core_arithmetic_eq_lem_14672 hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1
        (by rw [core_arithmetic_eq_lem_15176 k hk] at h2; exact h2))
    rwa [convex_measure_eq_lem_5068 fun h_step_hyp_13470 h_step_hyp_41374 => by
      rw [core_arithmetic_eq_lem_15176 h_step_hyp_13470.1 (Finset.mem_range.1 (Finset.mem_product.1 h_step_hyp_41374).1)]] at key
  have h_eq_hyp_8354 : ∀ y : w.W.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).integrable_integral_eq_of_tendsto_lem = 0 := by
    rintro y (rfl | rfl) <;> rw [FilteredRingGrading.integral_le_lem_12, convex_measure_eq_zero_lem_466 _ _ fun h_step_hyp_13470 h_step_hyp_41374 => ?_, mul_zero]
    · exact (MatrixLinearNs1768 _ _ _).integrable_integral_eq_of_tendsto_lem w (((G.artin_galois_eq_lem_5580 (Finset.mem_range.1 (Finset.mem_product.1 h_step_hyp_41374).1)).convex_measure_eq_lem_1760 γ).convex_measure_eq_lem_1760 γ₀)
    · exact (MatrixLinearNs1768 _ _ _).integrable_integral_eq_of_tendsto_lem w (G.core_arithmetic_eq_lem_3608 (Or.inr rfl) (Finset.mem_range.1 (Finset.mem_product.1 h_step_hyp_41374).1))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.val_fld_5168.le
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by
    have := (w.matrix_linear_eq_of_mvpoly_poly_lem 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have h_lt_hyp_554 : ∀ k < G.n, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 γ₀ (w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * w.artinGaloisDef_1058 1 G.R o)) o ≠
      G.small (w.artinGaloisDef_1058 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
    intro k hk
    refine (h_step_hyp_13934 k hk).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : (0 : ℝ) ≤ 2 * G.n := by positivity
    nlinarith
  have h_eq_hyp_2426 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.norm_iff_lem p₀).abs_eq_zero_lem_218 (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    have h_mem_hyp_3636 : ∀ y : w.W.M.F, y.integrable_integral_eq_of_tendsto_lem = 0 → y.matrix_linear_eq_lem_3254 = y := fun y hy => by
      unfold FilteredRingGrading.matrix_linear_eq_lem_3254
      rw [hy, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
    rw [h_mem_hyp_3636 _ (h_eq_hyp_8354 _ (Or.inl rfl)), h_mem_hyp_3636 _ (h_eq_hyp_8354 _ (Or.inr rfl)), CoreArithmeticNs3666.convex_measure_eq_zero_lem, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (convex_measure_prop_lem_1230 w G C hF hnpos MatrixLinearNs1768 γ γ₀ hγ h_lt_hyp_554) g.val_fld_5168.le)
  have h1 := h_step_hyp_47216 1 (Or.inr rfl)
  have h0 := h_step_hyp_47216 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  have h_lt_hyp_316 : 0 ≤ g.β := g.val_fld_5168.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he h_lt_hyp_316]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end AnalyticZeroFree.Field.CoreArithmeticNs3528
