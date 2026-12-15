module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart15
public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisExists
public import Proofs.ArtinGalois.ArtinGaloisNs38ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs38Split

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_of_prime_card_lem_2 {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) :
    ConvexMeasureShapesNs ω S n fun P (i : (σ ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun _ : σ => (0 : ℕ → ℝ → ℝ≥0)) i.1 := by
  have hS : (0 : ℝ) ≤ S := le_trans (by positivity) hσ
  refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, ?_, ha.2.2⟩
  · rcases i with ⟨α | α, g⟩
    · exact (ha.1 P hP).1 (α, g)
    · show ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0)
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  · rcases i with ⟨α | α, g⟩
    · exact (ha.1 P hP).2 (α, g) m μ
    · show (((0 : ℕ → ℝ → ℝ≥0) m μ : ℝ≥0) : ℝ) ≤ S
      simpa using hS
  · rw [Fintype.card_prod] at hσ
    rw [Fintype.card_prod, Fintype.card_sum]
    push_cast at hσ ⊢
    have e : ((Fintype.card σ : ℝ) + Fintype.card σ) * Fintype.card (L ≃ₐ[ℚ] L) =
        2 * ((Fintype.card σ : ℝ) * Fintype.card (L ≃ₐ[ℚ] L)) := by ring
    rw [e]; exact hσ

theorem artin_galois_eq_of_prime_card_lem_4 {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) :
    ConvexMeasureShapesNs ω S n fun P (i : (σ ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun _ : σ => (0 : ℕ → ℝ → ℝ≥0)) (fun α => a P (α, i.2)) i.1 := by
  have hS : (0 : ℝ) ≤ S := le_trans (by positivity) hσ
  refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, ?_, ha.2.2⟩
  · rcases i with ⟨α | α, g⟩
    · show ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0)
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    · exact (ha.1 P hP).1 (α, g)
  · rcases i with ⟨α | α, g⟩
    · show (((0 : ℕ → ℝ → ℝ≥0) m μ : ℝ≥0) : ℝ) ≤ S
      simpa using hS
    · exact (ha.1 P hP).2 (α, g) m μ
  · rw [Fintype.card_prod] at hσ
    rw [Fintype.card_prod, Fintype.card_sum]
    push_cast at hσ ⊢
    have e : ((Fintype.card σ : ℝ) + Fintype.card σ) * Fintype.card (L ≃ₐ[ℚ] L) =
        2 * ((Fintype.card σ : ℝ) * Fintype.card (L ≃ₐ[ℚ] L)) := by ring
    rw [e]; exact hσ

open Classical in
theorem ArtinGaloisNs3200.submoduleSubmoduleDef {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.ArtinGaloisNs1154 ω S n q) (hq' : w.ArtinGaloisNs1154 ω S n q') (h_step_hyp_62604 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_eq_hyp_6070 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : ArtinGaloisNs3200 w ω S n a q B e) :
    ArtinGaloisNs3200 w ω S n a q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_hyp_10080 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
  have hG : S ^ 30 ≤ G := h_le_hyp_10080.trans hreg.1.2.1
  have h_le_hyp_14602 : 0 ≤ S ^ 30 := by positivity
  have h_mem_hyp_3180 : 1 / S ≤ 1 := by rw [div_le_one (by linarith)]; exact hS1
  have mvpoly_poly_submodule_exists_lem_6 := ArtinGaloisNs3200.split hreg ha hσ hq hq' h_step_hyp_62604 h_eq_hyp_6070 (θ := 0) (by simp only [NNReal.coe_zero]; linarith)
    (by linarith) (by linarith) h
  simp only [min_zero, tsub_zero] at mvpoly_poly_submodule_exists_lem_6
  have h_step_hyp_14074 := ArtinGaloisNs3200.swap (a := fun _ _ => (0 : ℕ → ℝ → ℝ≥0)) (a' := a) (artin_galois_eq_of_prime_card_lem_4 ha hσ) mvpoly_poly_submodule_exists_lem_6
  have h_eq_hyp_5914 : w.ArtinGaloisNs1154 ω S n (Sum.elim q' q) := fun x => by
    cases x with
    | inl α => exact hq' α
    | inr α => exact hq α
  have h_step_hyp_36302 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q' q γ := by
    rintro (α | α) P hP
    · exact h_eq_hyp_6070 α P hP
    · have h0 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
      have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α := h_eq_hyp_6070 α P hP
        _ ≤ q' α * S ^ 20 := le_mul_of_one_le_right h0 h_le_hyp_4048
        _ ≤ q α := h_step_hyp_62604 α
  have hd := ArtinGaloisNs3200.drop hreg (a := a) (a' := fun _ _ => (0 : ℕ → ℝ → ℝ≥0)) (artin_galois_eq_of_prime_card_lem_2 ha hσ) h_eq_hyp_5914
    h_step_hyp_36302 (by linarith) (by linarith) h_step_hyp_14074
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]
  exact hd

end ArtinDedekindLSeries.ArtinGaloisNs38
