import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmetic2508

noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs

open Classical in
def primeDef_278 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      MatrixLinearNs370.ConvexMeasureNs280 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
  ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' →
      MatrixLinearNs370.polynomial_rings_prop_lem_12 ((Real.log J)⁻¹ ^ 2) l ≤ MatrixLinearNs370.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        MatrixLinearNs370.ConvexMeasureNs280 (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').IsCardZmodLePred ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J →
        MatrixLinearNs370.ConvexMeasureNs40 J z L →
        ∃ (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ), A.ConvexMeasureReductionNs2 y ∧ y.integrable_integral_eq_of_tendsto_lem = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * MatrixLinearNs370.lo ((Real.log J)⁻¹ ^ 2) l *
            MatrixLinearNs370.absDef_16 ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (schemes_curves_prop_lem_1272.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ schemes_curves_prop_lem_1272 → ∀ (E : towerBound → ZMod ((p : ℕ) ^ n)) (I : Finset CombinatoricsGraphNs16),
            MatrixLinearNs1134 E → ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker E) I → ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker L) I →
            MatrixLinearNs370.convexMeasureDef_588 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.primeDef_126 p y)
                ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem CoreArithmeticNs2022.core_arithmetic_prop_of_log_lem_20 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ)
    (hd : d.IsLogLePred30 c₀) (matrix_eq_zero_lem_168 : LogStruct44 n b C c₀ J (Real.log J))
    (hL : primeDef_278 d (fun p _ _ _ 𝒥 => MatrixLinearNs1650.CoreArithmeticPrimeNs (p := p) 𝒥) n 10 2 b C J) :
    ∃ W : CoreArithmeticNs2022 d n, W.scale = J ∧ W.val_fld_1092 = b ∧ W.val_fld_732 = C ∧
      W.schemesCurvesDef_788 = c₀ := by
  classical
  have ht : (20 : ℝ) ≤ Real.log J :=
    (le_add_of_nonneg_left (by positivity)).trans matrix_eq_zero_lem_168.prop_fld_2310.2.1
  have hb : 2 ≤ b := le_trans (by norm_num) matrix_eq_zero_lem_168.prop_fld_910
  obtain ⟨hη, val_fld_128⟩ := log_le_lem_1144 (by linarith : (3 : ℝ) ≤ Real.log J)
  have hθ : (1 : ℝ) / 2 < 1 := by norm_num
  have h_lt_hyp_48 : 3 * IsConvexMeasureLePred J < 1 - 1 / 2 := by
    have : IsConvexMeasureLePred J ≤ 1 / 400 := by
      rw [IsConvexMeasureLePred, inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hpos : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred J) (Real.log J ^ b)
  have mem := combinatorics_graph_le_lem_624 le_rfl hθ hη val_fld_128 hpos
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hpos).trans_le (mem l hl).1
  obtain ⟨𝒥, h_measurable_hyp_16, lifts⟩ := hL Λ (fun l hl => ⟨(mem l hl).1,
    (le_mul_of_one_le_right (pos l hl).le (by linarith)).trans (mem l hl).2⟩)
    (combinatorics_graph_le_lem_764 le_rfl hη val_fld_128 hpos)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith [matrix_eq_zero_lem_168.prop_fld_718]) (by norm_num)
    nlinarith [matrix_eq_zero_lem_168.prop_fld_2026, matrix_eq_zero_lem_168.prop_fld_718]
  choose ζ' coreArithmeticDef_1396 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    core_arithmetic_exists_of_prime_card_lem (h_measurable_hyp_16 P h.1 h.2).2 hη.le (core_arithmetic_eq_lem_16658 le_rfl hθ hη val_fld_128 hpos h_lt_hyp_48)
      (core_arithmetic_mem_lem_1272 le_rfl hθ hη val_fld_128 low (high.trans h.1)) (prime_card_le_lem_6 le_rfl hθ hη val_fld_128)
      (lam := IsConvexMeasureLePred94 b J) fun l hl => (mem l hl).2.trans convex_measure_le_lem_3932
  let ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then absDef_114 (𝒥 P h.1 h.2) else fun _ _ => 0
  let ξ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have val_fld_4452 : ConvexMeasureNs1294 d b C J Λ ζ := by
    refine ⟨by linarith, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
      (card_sum_le_lem_120 le_rfl hθ hη val_fld_128).trans_eq ?_, 𝒥, fun P h h' => ⟨(h_measurable_hyp_16 P h h').1, ?_⟩, lifts⟩
    · rw [IsConvexMeasureLePred, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩
  refine ⟨⟨b, C, c₀, J, hd, matrix_eq_zero_lem_168, ζ, ξ, val_fld_4452, fun P h h' => ?_⟩, rfl, rfl, rfl, rfl⟩
  exact (coreArithmeticDef_1396 P ⟨h, h'⟩).congr (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)
    (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)

end ExplicitBounds
