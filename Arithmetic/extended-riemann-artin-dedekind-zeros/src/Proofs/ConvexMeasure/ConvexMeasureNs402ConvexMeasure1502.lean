module
public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmetic1914
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureIff
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasure402
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs402

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_prop_lem_1502 {n r : ℕ} (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) (hc : AnalyticZeroFree.ConvexMeasureNs1910 n c) :
    IsConvexMeasureEqPred56 n (a • coreArithmeticDef_1914 r b c) := by
  intro i
  obtain ⟨artin_galois_exists_lem_376, ⟨B₁, hB₁⟩, hba, hbz⟩ := hb
  obtain ⟨abs_eq_lem_1044, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨a * (r * B₁ + B₂), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have h1 := artin_galois_exists_lem_376 m
    have h2 := abs_eq_lem_1044 m
    show Measurable fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, coreArithmeticDef_1914]
    have hr : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
    gcongr
    · exact hB₁ m μ
    · exact hB₂ m μ
  · simp only [Pi.smul_apply, smul_eq_mul, coreArithmeticDef_1914]
    gcongr
    · exact hba m μ
    · exact hca m μ
  · funext μ
    simp [coreArithmeticDef_1914, hbz m hm, hcz m hm]

theorem convex_measure_prop_lem_1370 {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b)
    (hc : AnalyticZeroFree.ConvexMeasureNs1910 n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    IsConvexMeasureEqPred56 n ((3 * a) • zmodDef_240 r a b c) := by
  intro i
  obtain ⟨artin_galois_exists_lem_376, -, hba, hbz⟩ := hb
  obtain ⟨abs_eq_lem_1044, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨3 * a * (B₂ + ((r : ℝ) / 2 + |rho r i|).toNNReal), fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · have h1 := artin_galois_exists_lem_376 m
    have h2 := abs_eq_lem_1044 m
    show Measurable fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * (a : ℝ))) * rho r i).toNNReal * b m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, zmodDef_240]
    gcongr
    · exact hB₂ m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · rw [h1, mul_one]
        obtain ⟨hl, hu⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        apply Real.toNNReal_le_toNNReal
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        have hx0 : 0 ≤ 1 - 2 * μ / (3 * a) := by
          rw [sub_nonneg, div_le_one (by positivity)]
          linarith
        have hx1 : 1 - 2 * μ / (3 * a) ≤ 1 := by
          have : 0 ≤ 2 * μ / (3 * a) := by
            apply div_nonneg <;> linarith
          linarith
        have : (1 - 2 * μ / (3 * a)) * rho r i ≤ |rho r i| := by
          calc (1 - 2 * μ / (3 * a)) * rho r i ≤ |(1 - 2 * μ / (3 * a)) * rho r i| := le_abs_self _
            _ = |1 - 2 * μ / (3 * a)| * |rho r i| := abs_mul _ _
            _ ≤ 1 * |rho r i| := by
              gcongr
              rw [abs_of_nonneg hx0]
              exact hx1
            _ = |rho r i| := one_mul _
        linarith
  · simp only [Pi.smul_apply, smul_eq_mul, zmodDef_240]
    gcongr
    · exact hca m μ
    · exact hba m μ
  · funext μ
    simp [zmodDef_240, hbz m hm, hcz m hm]

theorem zmod_eq_of_prime_lem_74 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : towerBound → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (T : 𝔅 → AbsAbsStruct r) (hT : ∀ β, IsConvexMeasureEqPred56 n (T β)) (t : ℤ) :
    w.ideal_mem_of_mvpoly_poly_lem P n (fun x : 𝔅 × Fin (r + 1) => T x.1 x.2)
        (fun x ω => sumDef_528 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) =
      (w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 (w.sys P h7) n (T β) (fun ω => Z ω β) t) := by
  classical
  rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w P h7]
  congr 1
  set F : towerBound → 𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n) :=
    fun ω x => sumDef_528 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 with hF
  have h_mem_hyp_2596 : MatrixLinearNs1134 F := by
    let f : (𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+ (𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun g x => sumDef_528 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (g x.1) x.2
        map_zero' := by
          funext x
          simp [sumDef_528]
        map_add' := fun g g' => by
          funext x
          simp [sumDef_528, Matrix.mulVec_add] }
    have hf : Function.Surjective f := fun g =>
      ⟨fun β => sumDef_528 (-((t : ℤ) : ZMod ((P : ℕ) ^ n))) (fun i => g (β, i)), by
        funext x
        show sumDef_528 _ (sumDef_528 _ _) x.2 = g x
        rw [sumDef_528, sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, add_neg_cancel, matrix_ne_lem_16, Matrix.one_mulVec]⟩
    exact IsConvexMeasureExistsPred82.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.sys P h7).convex_measure_eq_zero_of_zmod_lem_32 (n := n) (E := fun x ω => F ω x) h_mem_hyp_2596
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem zmodZmodDef_46 AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
  rw [← Finset.univ_product_univ, AnalyticZeroFree.Cone.ConvexMeasureNs620.convex_measure_eq_lem_6858 hfl]
  intro x
  exact hmem x _ (AnalyticZeroFree.Cone.abs_mem_lem_258 _ (hT x.1 x.2))

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs402
