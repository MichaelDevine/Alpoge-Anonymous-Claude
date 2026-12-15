module

public import Proofs.CoreArithmetic.CoreArithmeticNs810SumLeFin
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.MatrixLinear.CoreArithmeticNs2200MatrixLinearCard
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConeConvexMeasureNs2250
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1640LogLe236
public import Proofs.MatrixLinear.AnalyticZeroFreeZmodEq1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1348DerivNormEventually
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeMatrixLinearEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLt

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1038

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

open Classical in
theorem zmod_eq_of_prime_lem_60 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} (c : Core W) {k : ℕ} (ν : Fin k → ℤ)
    (x : OnePoint (ZMod p) → c.W'.M.F) (z : OnePoint (AlgebraicClosure (ZMod p)) → W.M.F)
    (hz : ∀ v, z (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      c.convexMeasureDef_4 (x (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))))
    (s : ZMod p) :
    convexMeasureDef_844 p (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p)))) z
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
    c.convexMeasureDef_4 (zmodDef_6 p (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))) x (s : OnePoint (ZMod p))) := by
  classical
  have hr : ∀ u : ZMod p, linear_recurrence_le_lem (K := AlgebraicClosure (ZMod p)) p (u : OnePoint (ZMod p)) =
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) u : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := fun u => rfl
  have hri : ∀ i : ℤ, linear_recurrence_le_lem (K := AlgebraicClosure (ZMod p)) p ((i : ZMod p) : OnePoint (ZMod p)) =
      ((i : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) := by
    intro i
    rw [hr, map_intCast]
  unfold zmodDef_6
  show _ = ConvexMeasureNs826.matrix_linear_prop_lem_2170 c.φ (c.matrixLinearDef_900 Unit) _
  rw [← convex_measure_prop_lem_1358 (p := p) (φ := c.φ) (hφ := c.matrixLinearDef_900 Unit), hr s]
  have hN : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))).map
      (linear_recurrence_le_lem (K := AlgebraicClosure (ZMod p)) p) =
      Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply convex_measure_eq_zero_lem_892
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  rw [hz i]
  have hinv : Function.invFun (linear_recurrence_le_lem (K := AlgebraicClosure (ZMod p)) p)
      (((ν i : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      (((ν i : ℤ) : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hri (ν i)]
    exact Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgebraicClosure (ZMod p)) p).injective _
  rw [hinv]
  rfl


theorem log_sqrt_le_of_prime_abs_lem {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
    {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
    {m : ℕ} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (matrix_linear_exists_lem_288 : ∀ i μ, |(a i μ : ℝ) - b i μ| ≤ δ) (hsupp : ∀ i μ, a i μ ≠ b i μ → i < m ∧ μ ∈ Set.Icc A B) :
    dist (primeZmodDef_20 S n a E) (primeZmodDef_20 S n b E) ≤ δ * Real.sqrt (m * Real.log (B / A)) := by
  set L := Real.log (B / A) with hL
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have hsq := Cone.convex_measure_eq_lem_4504 S ha hb hE
  have h_abs_hyp_36 : ∀ i ∈ Finset.range n, PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i)) ≤
      if i < m then δ ^ 2 * L else 0 := by
    intro i _
    split_ifs with core_arithmetic_eq_of_has_deriv_lem
    · exact AnalyticZeroFree.ConvexMeasureNs1640.integral_le_of_measurable_prime_lem hA hAB hδ (matrix_linear_exists_lem_288 i) (fun μ coeff_ne_zero_of_val_lem => (hsupp i μ coeff_ne_zero_of_val_lem).2)
    · have hab : a i = b i := by
        funext μ
        by_contra coeff_ne_zero_of_val_lem
        exact core_arithmetic_eq_of_has_deriv_lem (hsupp i μ coeff_ne_zero_of_val_lem).1
      rw [hab]
      unfold PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_4
      simp
  have hbound : Cone.finrankSubmoduleLogDef p n a b ≤ m * (δ ^ 2 * L) := by
    unfold Cone.finrankSubmoduleLogDef
    refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg δ) h_le_hyp_4022)
    have hc : ((Finset.range n).filter fun i => i < m).card ≤ m := by
      calc ((Finset.range n).filter fun i => i < m).card ≤ (Finset.range m).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact hi.2
        _ = m := Finset.card_range m
    exact_mod_cast hc
  have hd : dist (primeZmodDef_20 S n a E) (primeZmodDef_20 S n b E) ≤ Real.sqrt (m * (δ ^ 2 * L)) := by
    rw [← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (hsq ▸ hbound)
  have he : Real.sqrt (m * (δ ^ 2 * L)) = δ * Real.sqrt (m * L) := by
    rw [show (m : ℝ) * (δ ^ 2 * L) = δ ^ 2 * (m * L) by ring, Real.sqrt_mul (sq_nonneg δ),
      Real.sqrt_sq hδ]
  rw [he] at hd
  exact hd



theorem convex_measure_exists_lem_366 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 m a) (hmn : m ≤ n) : ConvexMeasureNs1910 n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (le_trans hmn hj)⟩

theorem combinatorics_graph_eq_lem_3096 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem convex_measure_prop_lem_724 {n k : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ i μ, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hd : ∀ m μ, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    ConvexMeasureNs1910 n (a - Cone.IsCardLePred66 k a c) ∧ ConvexMeasureNs1910 n (c + Cone.IsCardLePred66 k a c) ∧
      ∀ i μ, (c + Cone.IsCardLePred66 k a c) i μ ≤ (a - Cone.IsCardLePred66 k a c) i μ ∧
        (a - Cone.IsCardLePred66 k a c) (i + 1) μ ≤ (c + Cone.IsCardLePred66 k a c) i μ := by
  have h2 : ∀ i μ, c i μ + Cone.IsCardLePred66 k a c i μ + Cone.IsCardLePred66 k a c i μ ≤ a i μ := by
    intro i μ
    unfold Cone.IsCardLePred66
    split_ifs with he
    · simp [he]
    · rcases hd i μ with h | ⟨h1, -⟩
      · exact absurd h he
      · rw [← NNReal.coe_le_coe]
        push_cast
        rcases le_or_gt μ 0 with hμ | hμ
        · rw [Real.toNNReal_of_nonpos hμ]; simp; exact_mod_cast (hac i μ).1
        · rw [Real.coe_toNNReal _ hμ.le]
          have : μ / k + μ / k = 2 * μ / k := by ring
          linarith
  have artin_galois_le_lem_914 : ∀ i μ, c i μ + Cone.IsCardLePred66 k a c i μ ≤ a i μ - Cone.IsCardLePred66 k a c i μ := by
    intro i μ
    exact le_tsub_of_add_le_right (h2 i μ)
  have hmeas : ∀ m, Measurable (Cone.IsCardLePred66 k a c m) := by
    intro m
    unfold Cone.IsCardLePred66
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (hmeas m), ⟨MatrixLinearNs1932, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (hmeas m), ⟨MatrixLinearNs1932, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun i μ => ⟨artin_galois_le_lem_914 i μ, ?_⟩⟩
  · exact (tsub_le_self).trans (h_step_hyp_42998 m μ)
  · show a (m + 1) μ - _ ≤ a m μ - _
    exact (tsub_le_self.trans (hac m μ).2).trans (le_add_right le_rfl |>.trans (artin_galois_le_lem_914 m μ))
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    show a m μ - _ = 0
    rw [h0]; simp
  · exact (artin_galois_le_lem_914 m μ).trans (tsub_le_self.trans (h_step_hyp_42998 m μ))
  · show c (m + 1) μ + _ ≤ c m μ + _
    exact ((artin_galois_le_lem_914 (m + 1) μ).trans (tsub_le_self.trans (hac m μ).2)).trans le_self_add
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    have h1 : c m μ = 0 := by rw [hc.2.2.2 m hm]; rfl
    show c m μ + Cone.IsCardLePred66 k a c m μ = 0
    simp [Cone.IsCardLePred66, h0, h1]
  · show a (i + 1) μ - _ ≤ c i μ + _
    exact (tsub_le_self.trans (hac i μ).2).trans le_self_add

theorem convex_measure_prop_of_prime_lem_38 (ω : ConvexMeasureNs10) (ε : ℝ) (hε : 0 ≤ ε) (Q : Nat.Primes → Prop)
    (hQ : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Q P) : ω.ConvexMeasureNs2124 ε Q := by
  classical
  unfold ConvexMeasureNs10.ConvexMeasureNs2124
  rw [Finset.filter_false_of_mem fun P hP => not_not.2 (hQ P (ω.prop_fld_2172 P hP))]
  simpa using hε

theorem zmod_eventually_lem_12 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} (Z : towerBound → Γ) :
    MatrixLinearNs370.ConvexMeasureConeNs2 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

end ArtinDedekindLSeries.ConvexMeasureNs1038
