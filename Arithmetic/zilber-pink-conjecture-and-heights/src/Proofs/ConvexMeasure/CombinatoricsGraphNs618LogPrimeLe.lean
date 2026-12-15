module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart47
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart46
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure1232
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

attribute [-instance] PlacedTensorLiouville.Heights.instFactPrimeValNat_proofs

set_option maxHeartbeats 800000

theorem CombinatoricsGraphNs232.log_prime_le_of_galois_lem (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L l η : ℝ) (q₁ mvpolyPolyMvpolyDef_40 : ℕ)
    [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] (U : ℝ → ℝ≥0) (X : towerBound → ZMod q₁) (Y : towerBound → ZMod mvpolyPolyMvpolyDef_40)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    ConvexMeasureNs2052 ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ mvpolyPolyMvpolyDef_40) →
    (mvpolyPolyMvpolyDef_40 : ℝ) * S ^ 40 ≤ q₁ → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : towerBound → ZMod (P : ℕ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) →
        IsConvexMeasureExistsPred82 (P : ℕ) (fun i => ((convexMeasureDef_106 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.zmod_eq_of_measurable_lem_2 P U fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.zmod_eq_of_measurable_lem_2 P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.zmod_eq_of_measurable_lem_2 P (g P) (fun ω => e₁ ω + 2 * e₂ ω))) →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.ConvexMeasureNs1088 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P)))
      (Sum.elim (fun _ => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) (fun _ => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 2 * core_arithmetic_iff_lem_206 Y ω)))
      (l * L ^ c) (650 / S) := by
  refine ⟨c₀ + 40, ?_⟩
  intro w ω S G L l η q₁ mvpolyPolyMvpolyDef_40 _ _ U X Y f g hreg hL2 h_log_hyp_372 h_log_le_hyp_12 hLc h_finrank_le_hyp_28 h_step_hyp_18126 h_eq_hyp_7112 h_step_hyp_51772 h_step_hyp_51094 h_lt_hyp_1032 h_le_hyp_12678 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_step_hyp_36616
    hq₁ h_le_hyp_11268 h_step_hyp_63142 hXY h_step_hyp_16730 val_fld_4958 hfg h_mem_hyp_342
  obtain ⟨h_le_hyp_1344, h_step_hyp_57512, h_log_le_hyp_990, h_le_hyp_8320⟩ := id hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have val_fld_5668 : 1 ≤ L := by linarith
  have h_sum_le_hyp_136 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have h_step_hyp_43654 : L ≤ S := by linarith
  have val_fld_1558 : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have h_le_hyp_36 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have h_mem_hyp_2646 : S ≤ l := h_le_hyp_36.trans h_step_hyp_18126
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h_log_le_hyp_950 : Real.log l ≤ L := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(h_step_hyp_36616 P₀ hP₀).2]
    exact (Real.log_le_log h_ne_zero_hyp_608 h1).trans (h_log_le_hyp_12 P₀ hP₀)
  have h_log_le_hyp_936 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (h_log_le_hyp_12 P hP).trans h_step_hyp_43654
  have hn3 : ∀ v : Fin 3, convexMeasureDef_106 v ≤ 6 := by
    intro v; fin_cases v <;> simp [convexMeasureDef_106]
  have prop_fld_166 : ∀ P : Nat.Primes, ∃ E₆ E' : towerBound → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E') ∧
      Indep E' (mvpoly_poly_eq_lem_28 (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) E₆) ∧
      card_abs_prod_le_lem (fun ω => E₆ ω ≠ matrixLinearDef_666 ((P : ℕ) ^ 1) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) ω) +
        card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 ((P : ℕ) ^ 1) (core_arithmetic_iff_lem_206 Y) ω) + 12 * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ ≤ tau_2 S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have h_step_hyp_8564 := (h_step_hyp_36616 P hP).1
      have hp0 : (0 : ℝ) ≤ ((P : ℕ) ^ 1 : ℕ) := by positivity
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have h_le_hyp_4054 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have h_le_hyp_11598 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have h_lt_hyp_200 : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have h_le_hyp_6872 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have h_le_hyp_324 : (P : ℕ) ^ 1 ≤ mvpolyPolyMvpolyDef_40 := by
        have h1 := h_le_hyp_11268 P hP
        have h2 : (P : ℝ) ≤ mvpolyPolyMvpolyDef_40 := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨h_step_hyp_17142, A', hu, hi, core_arithmetic_eq_lem_23628, h'⟩ := zmod_ne_lem_24 hXY ((P : ℕ) ^ 1) h_le_hyp_6872 h_le_hyp_324
      have h_lt_hyp_1364 : (0 : ℝ) < mvpolyPolyMvpolyDef_40 := by
        have : (0 : ℕ) < mvpolyPolyMvpolyDef_40 := Nat.pos_of_ne_zero (NeZero.ne mvpolyPolyMvpolyDef_40)
        exact_mod_cast this
      refine ⟨h_step_hyp_17142, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at core_arithmetic_eq_lem_23628 h'
      exact ConvexMeasureNs490.convex_measure_le_lem_2024 h_le_hyp_1344 h_lt_hyp_200 h_lt_hyp_1364 core_arithmetic_eq_lem_23628 h' (hq₁ P hP) (h_le_hyp_11268 P hP) h_step_hyp_63142
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using prop_fld_166
  have h_eq_hyp_7104 : ConvexMeasureShapesNs ω S 1 fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U :=
    MatrixLinearNs1712.convex_measure_eq_of_measurable_log_lem (γ := fun _ => U) hS1 hS1 h_log_le_hyp_936 fun _ _ => ⟨h_step_hyp_16730, fun μ => by exact_mod_cast val_fld_4958 μ⟩
  have val_fld_5684 : ∀ v : Fin 3, ∃ (y : w.A.M.F) (integralDef_28 : Nat.Primes → ℝ),
      IsRat w.d y (20 * √L * √(1 + Real.log (√L * S)) + 2) (l * L ^ c₀) ∧ (∀ P, 0 ≤ integralDef_28 P) ∧
      ∑ P ∈ ω.S, ω.w P * integralDef_28 P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → towerBound → ZMod ((P : ℕ) ^ 1),
        CombinatoricsGraphNs150 (tau_2 S) E (fun _ => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => ((convexMeasureDef_106 v : ℕ) : ℤ) * core_arithmetic_iff_lem_206 Y ω)) →
        dist (w.A.primeDef_126 P y) (w.ideal_mem_of_mvpoly_poly_lem P 1 (fun (_ : Unit) => convexMeasureDef_644 U) E) ≤ integralDef_28 P := by
    intro v
    have hV := h_mem_hyp_342 (fun _ => mvpolyPolyDef_12 X fun ω => ((convexMeasureDef_106 v : ℕ) : ℤ) * core_arithmetic_iff_lem_206 Y ω)
      (MatrixLinearNs1712.witt_subspace_eq_of_zmod_lem_30 (MatrixLinearNs1712.matrix_linear_prop_of_zmod_lem_22 hXY _))
    have ht : ArtinGaloisNs2378 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U)
        (fun _ => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => ((convexMeasureDef_106 v : ℕ) : ℤ) * core_arithmetic_iff_lem_206 Y ω)) :=
      MatrixLinearNs1712.convex_measure_prop_of_prime_zmod_lem_66 h_eq_hyp_7104 (fun _ => MatrixLinearNs1712.convex_measure_eq_of_zmod_lem_464 hXY.1 _) fun P hP =>
        ⟨_, MatrixLinearNs1712.zmod_eq_lem_956 hXY (hE P hP).1 (hE P hP).2.2 (convexMeasureDef_106 v) (hn3 v)⟩
    have h_step_hyp_16176 : ∀ P ∈ ω.S, ∀ E : Unit → towerBound → ZMod ((P : ℕ) ^ 1), (MatrixLinearNs1134 fun o α => E α o) →
        norm_integral_eq_of_measurable_lem (w.ideal_mem_of_mvpoly_poly_lem P 1 ((fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U) P) E) ≤ √L := by
      intro P hP E h_step_hyp_57612
      have h := w.log_card_le_lem_150 P (h_step_hyp_36616 P hP).1 (fun _ => convex_measure_prop_of_measurable_lem_30 h_step_hyp_16730 ⟨1, val_fld_4958⟩) (ϱ := 1)
        (fun _ μ _ => by simp [convexMeasureDef_644, val_fld_4958 μ]) h_step_hyp_57612
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (h_log_le_hyp_12 P hP)
    have hν : 1 ≤ √L := Real.one_le_sqrt.mpr val_fld_5668
    have h_step_hyp_31568 : √L ≤ S ^ 2 := by
      have h1 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.convex_measure_le_lem_8 hreg ht he hν h_step_hyp_31568 h_step_hyp_16176
  choose y integralDef_28 hyR core_arithmetic_eq_zero_lem_46 hfe hfd using val_fld_5684
  obtain ⟨h_step_hyp_32862, hR'⟩ := ConvexMeasureNs490.log_sqrt_le_lem_26 (S := S) hL2 hS1 h_log_hyp_372
  set R' : ℝ := 20 * √L * √(1 + Real.log (√L * S)) + 2 with h_step_hyp_42748
  have artin_galois_eq_lem_3756 : ∀ v, IsRat w.d (l.toNNReal • y v) (l * R') (l * (l * L ^ c₀)) := by
    intro v
    have h := IsRat.convex_measure_prop_lem_1232 (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ h_ne_zero_hyp_608.le] at h
  obtain ⟨diff_det_eq_of_matrix_lem_6, hap, hH, hp, hoff, h_eq_hyp_7622⟩ := MatrixLinearNs1712.det_coprime_ne_zero_lem
  have h_abs_ne_zero_hyp_2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_step_hyp_57512
  have h_le_hyp_64 : 100 ≤ G := by linarith
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans h_step_hyp_57512)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have h_eq_hyp_1320 : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have h_lt_hyp_74 : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_608.le
    push_cast
    nlinarith
  have h_le_hyp_9404 : L ^ c₀ ≤ l := (pow_le_pow_right₀ val_fld_5668 (by omega : c₀ ≤ c₀ + 40)).trans (hLc.trans h_mem_hyp_2646)
  have hB : ∑ _v : Fin 3, l * (l * L ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * L ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_hyp_9404 h_ne_zero_hyp_608.le) h_ne_zero_hyp_608.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ val_fld_2938 (by norm_num)).trans h_le_hyp_8320
  obtain ⟨w₀, hw₀, hM⟩ := artin_galois_prop_of_matrix_det_lem_26 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω h_le_hyp_64 hδ hδ1 (fun v => MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v))
    diff_det_eq_of_matrix_lem_6 hap hH hp hoff (by norm_num) h_eq_hyp_1320 h_eq_hyp_7622 artin_galois_eq_lem_3756 hρ hB hΛ
  have hyw : IsRat w.d (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * L ^ (c₀ + 40)) := by
    have h := IsRat.convex_measure_prop_lem_1232 hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (ConvexMeasureNs490.combinatorics_graph_le_lem_2546 hL2 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_log_le_hyp_950 h_step_hyp_32862 hR')⟩
  have h_step_hyp_52822 := ConvexMeasureNs490.convex_measure_le_lem_1306 (l := l) h_le_hyp_1344 h_step_hyp_43654 (by linarith) hR'
  have h_le_hyp_10406 : ∀ τ, tau_2 S ≤ τ → ∀ P ∈ ω.S,
      CombinatoricsGraphNs150 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
        (Sum.elim (fun (_ : Unit) => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω))
          (fun (_ : Unit) => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 2 * core_arithmetic_iff_lem_206 Y ω))) := by
    intro τ hτ P hP
    have h := (MatrixLinearNs1712.convex_measure_prop_of_prime_zmod_lem_34 hXY (h_step_hyp_36616 P hP).1 (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat] at h
    exact h
  have hst : ConvexMeasureShapesNs ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using h_log_le_hyp_936 P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact convex_measure_prop_of_measurable_lem_30 (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact convex_measure_prop_of_measurable_lem_30 (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, convexMeasureDef_644] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : ArtinGaloisNs2378 ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P)))
      (Sum.elim (fun (_ : Unit) => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω))
        (fun (_ : Unit) => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 2 * core_arithmetic_iff_lem_206 Y ω))) :=
    MatrixLinearNs1712.convex_measure_prop_of_prime_zmod_lem_66 hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · exact MatrixLinearNs1712.convex_measure_eq_of_zmod_lem_464 hXY.1 6
      · exact MatrixLinearNs1712.convex_measure_eq_of_zmod_lem_464 hXY.1 2) fun P hP => ⟨_, h_le_hyp_10406 _ le_rfl P hP⟩
  have h_le_hyp_10768 : tau_2 S ≤ 4 * tau_2 S := by
    have : 0 ≤ tau_2 S := by unfold tau_2; positivity
    linarith
  have IsSumExistsPred28 : ∑ P ∈ ω.S, ω.w P * ∑ v, integralDef_28 v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * integralDef_28 v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have h_step_hyp_47216 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h1 : S ^ 60 = S ^ 2 * S ^ 58 := by ring
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := h_step_hyp_18126
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ h_ne_zero_hyp_608]
    have h_dvd_hyp_98 : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have h_eq_hyp_32 : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have h_eq_hyp_3334 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P => dist (w.A.primeDef_126 P (l⁻¹.toNNReal • w₀))
      (w.ideal_mem_of_mvpoly_poly_lem P 1 (Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))) ≤
        ∑ v, integralDef_28 v P + S⁻¹ ^ 2 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hM le_rfl fun P hP hQ => ?_
    have h := ConvexMeasureNs490.convex_measure_prop_of_measurable_prime_lem w (h_step_hyp_36616 P hP).1 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_step_hyp_16730 val_fld_4958 (hfg P hP).1 (hfg P hP).2.1 (hfg P hP).2.2.1
      (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => integralDef_28 v P)
      (fun v => hfd v P hP _ (MatrixLinearNs1712.zmod_eq_lem_956 hXY (hE P hP).1 (hE P hP).2.2 (convexMeasureDef_106 v) (hn3 v))) hQ
    linarith
  have hfin := w.convex_measure_prop_of_prime_sum_lem_2 hreg ht hyw h_step_hyp_52822
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
    (fun P hP => h_le_hyp_10406 _ h_le_hyp_10768 P hP) (g := fun P => ∑ v, integralDef_28 v P)
    (fun P => Finset.sum_nonneg fun v _ => core_arithmetic_eq_zero_lem_46 v P) he IsSumExistsPred28 h_eq_hyp_3334
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end AnalyticZeroFree
