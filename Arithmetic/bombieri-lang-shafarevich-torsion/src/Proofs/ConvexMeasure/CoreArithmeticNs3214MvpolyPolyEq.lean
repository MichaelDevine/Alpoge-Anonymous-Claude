import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.ConvexMeasure.ConvexMeasureNs896ConvexMeasureEq

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.CoreArithmeticNs3214
open MeasureTheory

theorem ConvexMeasureNs896.mvpoly_poly_eq_lem (c₀ : PolynomialRingsNs32) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : ConvexMeasureNs1070 n V}
    {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z) {c : ComplexAnalyticNs64 n Z.M} {A : Set (E n)} {χ κ : E n → ℝ} {ε : ℝ} (matrix_linear_le_lem_2338 : IsDetLtPred c) (sub : A ⊆ c.target)
    (t : ConvexMeasureNs42 A χ) (hκ : ConvexMeasureNs466 κ) (ε0 : 0 < ε) : ∃ (T : E n → K.S →L[ℂ] V) (C D : ℝ), 0 ≤ C ∧ 0 ≤ D ∧
      (∀ u y y', ‖T y u - T y' u‖ ≤ C * ‖u‖ * dist y y') ∧ ∀ u (B : ℝ), 0 ≤ B → (∀ y ∈ A, ‖T y u‖ ≤ B) →
        ∃ s, K.ι s = core_arithmetic_eq_of_matrix_lem_232 G c (fun y => χ y • 1) (integralDef_4 κ ε) (fun y => χ y • 1) (K.ι u) ∧ ‖s‖ ≤ D * B := by
  obtain ⟨-, -, r1, r2⟩ := c₀.D2 n V G Z
  obtain ⟨C₁, p₁, h₁⟩ := (c₀.ConvexMeasureNs358 n V G Z K).2.2.1 c A matrix_linear_le_lem_2338 t.1 sub
  obtain ⟨C₂, h₂⟩ := (c₀.E6 n V G κ hκ).2 ε ε0
  obtain ⟨_, h₃⟩ := c₀.ArtinGaloisNs896.2 n V G κ hκ
  obtain ⟨M, hM⟩ := t.1.exists_bound_of_continuousOn t.2.1.continuous.continuousOn
  have d := fun u => fun y hy => ((r1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c matrix_linear_le_lem_2338 y hy).1
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ u, ConvexMeasureNs42 A fun y => χ y • G.rep (K.ι u) c y := fun u =>
    (c₀.CoreArithmeticNs3312.2 n V A c.target _ t.1 c.open_target sub fun y hy => (d u y hy).contDiffWithinAt).2 ℝ V
      (ContinuousLinearMap.lsmul ℝ ℝ) χ t
  have mvpoly_poly_le_of_submodule_lem : ∀ u, C₂ * sqrtNormIntegralDef (fun y => χ y • G.rep (K.ι u) c y) ≤ |C₂| * Real.sqrt (M ^ 2 * C₁) * ‖u‖ := fun u => by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (ConvexMeasureNs896.core_arithmetic_prop_lem_2 t.1 t.2.2 hM (fun y hy => (d u y (sub hy)).continuousAt.norm.continuousWithinAt)
      (fun _ _ => le_rfl) p₁ (norm_nonneg u) (h₁ u).1) (Real.sqrt_nonneg _) (abs_nonneg _)
  choose T hT using fun y => ConvexMeasureNs896.convex_measure_eq_of_norm_lem_8 (fun u => integralDef_4 κ ε (fun y => χ y • G.rep (K.ι u) c y) y) (fun a u u' => by
    refine Eq.trans (congrArg (integralDef_4 κ ε · y) (funext fun z => ?_))
      (congrFun ((h₃ ε ε0 A _ (matrix_linear_eq_zero_of_norm_lem_2 u)).2.2.2.2.2.2.2 A _ a (matrix_linear_eq_zero_of_norm_lem_2 u')).1 y)
    simp only [ConvexMeasureNs1070.rep, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (χ z) a])
    fun u => ((h₂ A _ (matrix_linear_eq_zero_of_norm_lem_2 u)).2 y).1.trans (mvpoly_poly_le_of_submodule_lem u)
  refine ⟨T, _, C₁ * Real.sqrt (M ^ 2 * volume.real A), mul_nonneg (abs_nonneg C₂) (Real.sqrt_nonneg (M ^ 2 * C₁)),
    mul_nonneg p₁ (Real.sqrt_nonneg _), fun u y y' => ?_, fun u B constantZero hB => ?_⟩
  · rw [hT, hT]
    exact ConvexMeasureNs896.IsSumZmodLePred8 (h₃ ε ε0 A _ (matrix_linear_eq_zero_of_norm_lem_2 u)).1.2.1 (fun z => ((h₂ A _ (matrix_linear_eq_zero_of_norm_lem_2 u)).2 z).2.trans (mvpoly_poly_le_of_submodule_lem u)) y y'
  · have tg : ConvexMeasureNs42 A fun y => χ y • integralDef_4 κ ε (fun y => χ y • G.rep (K.ι u) c y) y :=
      ⟨t.1, t.2.1.smul (h₃ ε ε0 A _ (matrix_linear_eq_zero_of_norm_lem_2 u)).1.2.1, fun y hy => by simp only [t.2.2 y hy, zero_smul]⟩
    obtain ⟨s, hs⟩ := (K.range _).2 (r2 c A _ matrix_linear_le_lem_2338 sub tg).1
    refine ⟨s, hs, ((h₁ s).2 _ tg hs).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ConvexMeasureNs896.core_arithmetic_prop_lem_2 t.1 t.2.2 hM continuousOn_const (fun y hy => (congrArg norm (hT y u)).ge.trans (hB y hy))
      measureReal_nonneg constantZero (ConvexMeasureNs896.IsAbelianHeightsLePred24 A B)) p₁

theorem convex_measure_eq_lem_4212 : PolynomialRingsNs32 → IsNormExistsPred50 := by
  intro c₀ n V _ _ _ G Z K m c A χ κ J hp hκ matrix_eq_zero_lem_168 k δ δ0
  choose T C D C0 CoreArithmeticNs646 IsSumZmodLePred8 h using fun l => ConvexMeasureNs896.mvpoly_poly_eq_lem c₀ K ((c₀.D1 n Z).1 _ (hp.artin_galois_prop_lem_1672 l)).1 (hp.sub l) (hp.test l) hκ
    (Nat.one_div_pos_of_nat (n := k))
  refine ConvexMeasureNs896.core_arithmetic_eq_lem_23790 (fun l => (hp.test l).1) T C0 IsSumZmodLePred8 (p := fun u => ‖J k u‖) (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => CoreArithmeticNs646 l)
    (fun u B constantZero hB => ?_) δ0
  choose s hs b using fun l => h l u B constantZero (hB l)
  have e : J k u = ∑ l, s l := K.inj (by rw [matrix_eq_zero_lem_168, map_sum]; exact Finset.sum_congr rfl fun l _ => (hs l).symm)
  rw [e, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun l _ => b l

end ProjectiveVarieties.CoreArithmeticNs3214
