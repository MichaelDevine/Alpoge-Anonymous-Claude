module

public import Proofs.ArtinGalois.ArtinGaloisNs1290ArtinGaloisPrimePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1290

open ArtinDedekindLSeries.ArtinGaloisNs38 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem galois_prime_eq_lem (c t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : card_le_lem_910 (c * t) j (c * x) = c * card_le_lem_910 t j x := by
  unfold card_le_lem_910
  rw [show (j : ℝ≥0) * (c * t) = c * (j * t) by ring, ← mul_tsub, mul_min_of_nonneg _ _ (by positivity)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_of_prime_card_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n r : ℕ} {σ : Type}
    [Fintype σ] {A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ConvexMeasureShapesNs ω S n A) {s : ℝ≥0}
    (hs : 2 * (s : ℝ) ≤ S) (hcard : (2 : ℝ) ^ (r + 2) * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {Q₀ Q₁ Q₂ : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q₁ α)] [∀ α, NeZero (Q₂ α)]
    (h_step_hyp_43780 : w.ArtinGaloisNs1154 ω S n Q₀) (hQ₁ : w.ArtinGaloisNs1154 ω S n Q₁) (hQ₂ : w.ArtinGaloisNs1154 ω S n Q₂)
    (matrix_linear_le_lem_662 : ∀ α, (Q₁ α : ℝ) * S ^ 20 ≤ Q₀ α) (h12 : ∀ α, (Q₂ α : ℝ) * S ^ 20 ≤ Q₁ α)
    (h_eq_hyp_6070 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₂ α) {B e : ℝ} (hB : B + S ^ 30 ≤ G) (he : e + 1 / S ≤ 1)
    (h : ArtinGaloisNs3200 w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      card_le_lem_910 (2 * s) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₀ i.1) B e) :
    ArtinGaloisNs3200 w ω S n (fun P (i : (σ × Fin (2 ^ (r + 1))) × (L ≃ₐ[ℚ] L)) m μ =>
      card_le_lem_910 s i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₂ i.1) (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.1.2.1
  have h_le_hyp_14602 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have h_mem_hyp_3180 : (0 : ℝ) ≤ 1 / S := by positivity
  have hs0 : (0 : ℝ) ≤ s := s.2
  set c : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hpr : (0 : ℝ) ≤ 2 ^ r * c := by positivity
  have h4 : (2 : ℝ) ^ (r + 2) * c = 4 * (2 ^ r * c) := by ring
  have h_step_hyp_41694 : (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * c := by
    rw [hc]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hF : ConvexMeasureShapesNs ω S n fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      card_le_lem_910 (2 * s) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).card_le_lem_910 _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have := NNReal.coe_le_coe.2 (convex_measure_le_lem_1480 (2 * s) i.1.2 (A P (i.1.1, i.2) m μ))
      push_cast at this
      linarith
    · rw [h_step_hyp_41694]
      linarith
  have h_step_hyp_60864 : 2 * (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [h_step_hyp_41694]
    linarith
  have h_step_hyp_58766 : ∀ α : σ × Fin (2 ^ r), ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₁ α.1 := by
    intro α P hP
    have h_le_hyp_11598 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have := h12 α.1
    have := h_eq_hyp_6070 α.1 P hP
    have : (Q₂ α.1 : ℝ) ≤ Q₂ α.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_hyp_11598
    linarith
  have h_mem_hyp_2630 : (s : ℝ) ≤ S := by linarith
  have val_fld_5392 : B ≤ 3 * G := by linarith
  have h_eq_hyp_1590 : e ≤ 5 / 2 := by linarith
  have h1 := ArtinGaloisNs3200.split hreg hF h_step_hyp_60864 (q := fun i => Q₀ i.1) (q' := fun i => Q₁ i.1) (fun i => h_step_hyp_43780 i.1)
    (fun i => hQ₁ i.1) (fun i => matrix_linear_le_lem_662 i.1) h_step_hyp_58766 (θ := s) h_mem_hyp_2630 val_fld_5392 h_eq_hyp_1590 h
  have hF₁ := artin_galois_prop_of_prime_card_lem_16 hF h_step_hyp_60864 s
  have h_step_hyp_49844 : 2 * (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have : (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) =
        2 * Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this, h_step_hyp_41694]
    linarith
  have hfst : ∀ x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)),
      (sum_exists_lem_32 σ r x).1 = Sum.elim (fun i => i.1) (fun i => i.1) x := by
    rintro (⟨α, j⟩ | ⟨α, j⟩) <;> simp [artin_galois_eq_lem_7322, artin_galois_eq_lem_10590]
  have h_step_hyp_30370 : w.ArtinGaloisNs1154 ω S n (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) fun i : σ × Fin (2 ^ r) => Q₁ i.1) := by
    rintro (x | x)
    exacts [h_step_hyp_43780 x.1, hQ₁ x.1]
  have h_step_hyp_62604 : ∀ x, ((Q₂ (sum_exists_lem_32 σ r x).1 : ℕ) : ℝ) * S ^ 20 ≤
      (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) (fun i : σ × Fin (2 ^ r) => Q₁ i.1) x : ℕ) := by
    intro x
    rw [hfst x]
    rcases x with x | x
    · have h_le_hyp_11598 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have := h12 x.1
      have := matrix_linear_le_lem_662 x.1
      have : (Q₁ x.1 : ℝ) ≤ Q₁ x.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_hyp_11598
      simp only [Sum.elim_inl]
      linarith
    · exact h12 x.1
  have h2 := ArtinGaloisNs3200.submoduleSubmoduleDef hreg hF₁ h_step_hyp_49844 h_step_hyp_30370 (q' := fun x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) => Q₂ (sum_exists_lem_32 σ r x).1) (fun x => hQ₂ _) h_step_hyp_62604
    (fun x => h_eq_hyp_6070 _) (by linarith) (by linarith) h1
  have h3 := artin_galois_eq_of_prime_lem_46 hF₁ (sum_exists_lem_32 σ r) (q' := fun i => Q₂ i.1) h2
  have key : ∀ P (x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) (τ : L ≃ₐ[ℚ] L) m μ,
      Sum.elim (fun α (j : ℕ) μ => min (card_le_lem_910 (2 * s) α.2 (A P (α.1, τ) j μ)) s)
        (fun α (j : ℕ) μ => card_le_lem_910 (2 * s) α.2 (A P (α.1, τ) j μ) - s) x m μ =
      card_le_lem_910 s (sum_exists_lem_32 σ r x).2 (A P ((sum_exists_lem_32 σ r x).1, τ) m μ) := by
    rintro P (⟨α, j⟩ | ⟨α, j⟩) τ m μ
    · simp only [Sum.elim_inl, artin_galois_eq_lem_7322, convex_measure_eq_lem_3506, convex_measure_eq_lem_3492]
    · simp only [Sum.elim_inr, artin_galois_eq_lem_10590, convex_measure_eq_lem_3568, convex_measure_eq_lem_3788]
  refine artin_galois_prop_of_prime_lem_56 (artin_galois_prop_of_prime_lem_72 h3 fun P _ => ?_) (by linarith) (by
    have : (3 : ℝ) / S = 1 / S + 2 / S := by ring
    linarith)
  funext i m μ
  obtain ⟨k, τ⟩ := i
  have := key P ((sum_exists_lem_32 σ r).symm k) τ m μ
  rw [Equiv.apply_symm_apply] at this
  exact this

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1290
