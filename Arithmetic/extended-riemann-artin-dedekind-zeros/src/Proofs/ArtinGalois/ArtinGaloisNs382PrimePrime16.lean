module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.ArtinGaloisNs1474ArtinGaloisPrime
public import Proofs.ArtinGalois.QuantitativeConvexMeasureLePart10
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs382

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def primePrimeDef_16 {σ : Type} (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    Nat.Primes → (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ) (fun α j μ => a P (α, i.2) j μ - θ) i.1

omit [IsGalois ℚ L] in
theorem artin_galois_prop_of_prime_card_lem_16 {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    ConvexMeasureShapesNs ω S n (primePrimeDef_16 a θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h3⟩
  · obtain ⟨hst, -⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ <;> obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hst (α, τ)
    · refine ⟨fun i => (hm i).min measurable_const, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
        fun i μ => min_le_min_right _ (hmono i μ), fun i hi => ?_⟩
      funext μ
      simp [primePrimeDef_16, hz i hi]
    · refine ⟨fun i => (hm i).sub measurable_const, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
        fun i μ => tsub_le_tsub_right (hmono i μ) _, fun i hi => ?_⟩
      funext μ
      simp [primePrimeDef_16, hz i hi]
  · obtain ⟨-, hb⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ i μ
    · exact (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans (hb (α, τ) i μ)
    · exact (NNReal.coe_le_coe.mpr tsub_le_self).trans (hb (α, τ) i μ)
  · have e : Fintype.card ((σ ⊕ σ) × (L ≃ₐ[ℚ] L)) = 2 * Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]; ring
    rw [e]; push_cast; exact hσ

open Classical in
theorem artin_galois_prop_of_prime_card_lem_12 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} (hS : 1 ≤ S) (hω : w.ArtinGaloisNs846 ω) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (h_eq_hyp_1520 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α)
    (h_eq_hyp_6070 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)} (hX : MatrixLinearNs1134 fun o α => X α o) :
    w.ArtinGaloisNs2378 ω S n a (zmodZmodDef_186 w X) := by
  obtain ⟨hA, hcard, diff_on_diff_exists_lem_8⟩ := ha
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (zmodZmodDef_186 w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X α.1 o) = α.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X α.1 o')
      rw [h']⟩
  refine ⟨hV, hcard, fun P hP => ⟨(hA P hP).1, (hA P hP).2, diff_on_diff_exists_lem_8 P hP, ?_⟩⟩
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with h_step_hyp_55996
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ α, Q ≤ q α := fun α => max_le (h_eq_hyp_1520 α P hP) (Nat.ceil_le.2 (h_eq_hyp_6070 α P hP))
  obtain ⟨E, hE⟩ := w.card_zmod_eq_of_prime_lem_6 hSp n Q hPQ hQ X hX
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have h_le_hyp_2238 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ tau_2 S := by
    rw [div_le_iff₀ h_ne_zero_hyp_604, AnalyticZeroFree.tau_2, inv_pow]
    have h_le_hyp_4048 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left h_le_hyp_2238 (inv_nonneg.2 h_le_hyp_4048.le)
  refine ⟨E, by convert hE.1, fun α => ?_⟩
  exact (hE.2 α.1 α.2).trans h_sum_hyp_8

open Classical in
theorem artin_galois_prop_of_prime_card_lem_10 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.ArtinGaloisNs1154 ω S n q) (hq' : w.ArtinGaloisNs1154 ω S n q') (h_step_hyp_62604 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_eq_hyp_6070 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {Z : towerBound → (α : σ) → convexMeasureDef_696 w.D (q α)} {X' : towerBound → (α : σ) → convexMeasureDef_696 w.D (q' α)} (h_eq_hyp_4346 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X')) :
    w.ArtinGaloisNs2378 ω S n (primePrimeDef_16 a θ) (zmodZmodDef_186 w fun γ o => MatrixLinearNs30.absDef_132 Z X' γ o) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have h_step_hyp_33912 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ := by
    rintro (α | α) P hP
    · have h0 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
      calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α := h_eq_hyp_6070 α P hP
        _ = q' α * 1 := (mul_one _).symm
        _ ≤ q' α * S ^ 20 := mul_le_mul_of_nonneg_left h_le_hyp_4048 h0
        _ ≤ q α := h_step_hyp_62604 α
    · exact h_eq_hyp_6070 α P hP
  have h_eq_hyp_5914 : w.ArtinGaloisNs1154 ω S n (Sum.elim q q') := fun γ => by
    cases γ with
    | inl α => exact hq α
    | inr α => exact hq' α
  have h_eq_hyp_1520 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ P hP => by
    have hf := (h_eq_hyp_5914 γ).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have h_mem_hyp_3346 := pow_pos hP0 n
    have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by
      calc ((P : ℕ) : ℝ) ^ n = ((P : ℕ) : ℝ) ^ n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := mul_le_mul_of_nonneg_left (by linarith) h_mem_hyp_3346.le
        _ = 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by ring
    have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((Sum.elim q q' γ : ℕ) : ℝ) := by
      push_cast; exact h4.trans hf
    exact_mod_cast h5
  have hU : MatrixLinearNs1134 fun o γ => MatrixLinearNs30.absDef_132 Z X' γ o := MatrixLinearNs30.convex_measure_eq_lem_4756 h_eq_hyp_4346
  convert artin_galois_prop_of_prime_card_lem_12 (σ := σ ⊕ σ) (a := primePrimeDef_16 a θ) (q := Sum.elim q q')
    (X := fun γ o => MatrixLinearNs30.absDef_132 Z X' γ o) hS hreg.2.1 (artin_galois_prop_of_prime_card_lem_16 ha hσ θ) h_eq_hyp_1520 h_step_hyp_33912 (by convert hU)

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs382
