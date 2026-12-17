module

public import Proofs.Measure.MeasureGaloisNumberField242

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs2980

open aux_sym_10207.AuxNs214 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem eq_of_nnreal_lem_80 (c t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : aux_sym_8131 (c * t) j (c * x) = c * aux_sym_8131 t j x := by
  unfold aux_sym_8131
  rw [show (j : ℝ≥0) * (c * t) = c * (j * t) by ring, ← mul_tsub, mul_min_of_nonneg _ _ (by positivity)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem alg_hom_of_nnreal_card_lem {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n r : ℕ} {σ : Type}
    [Fintype σ] {A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : AuxNs2219 ω S n A) {s : ℝ≥0}
    (hs : 2 * (s : ℝ) ≤ S) (hcard : (2 : ℝ) ^ (r + 2) * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {Q₀ Q₁ Q₂ : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q₁ α)] [∀ α, NeZero (Q₂ α)]
    (h_step_38679 : w.AuxNs2627 ω S n Q₀) (hQ₁ : w.AuxNs2627 ω S n Q₁) (hQ₂ : w.AuxNs2627 ω S n Q₂)
    (aux_sym_3145 : ∀ α, (Q₁ α : ℝ) * S ^ 20 ≤ Q₀ α) (h12 : ∀ α, (Q₂ α : ℝ) * S ^ 20 ≤ Q₁ α)
    (h_step_34892 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₂ α) {B e : ℝ} (hB : B + S ^ 30 ≤ G) (he : e + 1 / S ≤ 1)
    (h : AuxNs6885 w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      aux_sym_8131 (2 * s) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₀ i.1) B e) :
    AuxNs6885 w ω S n (fun P (i : (σ × Fin (2 ^ (r + 1))) × (L ≃ₐ[ℚ] L)) m μ =>
      aux_sym_8131 s i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₂ i.1) (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.1.2.1
  have h_step_52864 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have h_step_41095 : (0 : ℝ) ≤ 1 / S := by positivity
  have hs0 : (0 : ℝ) ≤ s := s.2
  set c : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hpr : (0 : ℝ) ≤ 2 ^ r * c := by positivity
  have h4 : (2 : ℝ) ^ (r + 2) * c = 4 * (2 ^ r * c) := by ring
  have h_step_36781 : (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * c := by
    rw [hc]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hF : AuxNs2219 ω S n fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      aux_sym_8131 (2 * s) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).aux_sym_8131 _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have := NNReal.coe_le_coe.2 (aux_le_lem_3651 (2 * s) i.1.2 (A P (i.1.1, i.2) m μ))
      push_cast at this
      linarith
    · rw [h_step_36781]
      linarith
  have h_step_53852 : 2 * (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [h_step_36781]
    linarith
  have h_step_52015 : ∀ α : σ × Fin (2 ^ r), ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₁ α.1 := by
    intro α P hP
    have h_step_41701 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have := h12 α.1
    have := h_step_34892 α.1 P hP
    have : (Q₂ α.1 : ℝ) ≤ Q₂ α.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_41701
    linarith
  have h_step_33878 : (s : ℝ) ≤ S := by linarith
  have aux_sym_8842 : B ≤ 3 * G := by linarith
  have h_step_9279 : e ≤ 5 / 2 := by linarith
  have h1 := AuxNs6885.split hreg hF h_step_53852 (q := fun i => Q₀ i.1) (q' := fun i => Q₁ i.1) (fun i => h_step_38679 i.1)
    (fun i => hQ₁ i.1) (fun i => aux_sym_3145 i.1) h_step_52015 (θ := s) h_step_33878 aux_sym_8842 h_step_9279 h
  have hF₁ := of_alg_hom_nnreal_lem_14 hF h_step_53852 s
  have h_step_44117 : 2 * (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have : (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) =
        2 * Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this, h_step_36781]
    linarith
  have hfst : ∀ x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)),
      (aux_sym_1709 σ r x).1 = Sum.elim (fun i => i.1) (fun i => i.1) x := by
    rintro (⟨α, j⟩ | ⟨α, j⟩) <;> simp [aux_sym_7825, aux_sym_10997]
  have h_step_26807 : w.AuxNs2627 ω S n (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) fun i : σ × Fin (2 ^ r) => Q₁ i.1) := by
    rintro (x | x)
    exacts [h_step_38679 x.1, hQ₁ x.1]
  have h_step_55426 : ∀ x, ((Q₂ (aux_sym_1709 σ r x).1 : ℕ) : ℝ) * S ^ 20 ≤
      (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) (fun i : σ × Fin (2 ^ r) => Q₁ i.1) x : ℕ) := by
    intro x
    rw [hfst x]
    rcases x with x | x
    · have h_step_41701 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have := h12 x.1
      have := aux_sym_3145 x.1
      have : (Q₁ x.1 : ℝ) ≤ Q₁ x.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_41701
      simp only [Sum.elim_inl]
      linarith
    · exact h12 x.1
  have h2 := AuxNs6885.aux_sym_50 hreg hF₁ h_step_44117 h_step_26807 (q' := fun x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) => Q₂ (aux_sym_1709 σ r x).1) (fun x => hQ₂ _) h_step_55426
    (fun x => h_step_34892 _) (by linarith) (by linarith) h1
  have h3 := of_alg_hom_nnreal_lem_7 hF₁ (aux_sym_1709 σ r) (q' := fun i => Q₂ i.1) h2
  have key : ∀ P (x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) (τ : L ≃ₐ[ℚ] L) m μ,
      Sum.elim (fun α (j : ℕ) μ => min (aux_sym_8131 (2 * s) α.2 (A P (α.1, τ) j μ)) s)
        (fun α (j : ℕ) μ => aux_sym_8131 (2 * s) α.2 (A P (α.1, τ) j μ) - s) x m μ =
      aux_sym_8131 s (aux_sym_1709 σ r x).2 (A P ((aux_sym_1709 σ r x).1, τ) m μ) := by
    rintro P (⟨α, j⟩ | ⟨α, j⟩) τ m μ
    · simp only [Sum.elim_inl, aux_sym_7825, aux_eq_lem_7722, eq_of_nnreal_lem_243]
    · simp only [Sum.elim_inr, aux_sym_10997, aux_eq_lem_7890, eq_of_nnreal_lem_263]
  refine of_alg_hom_nnreal_lem_18 (of_alg_hom_nnreal_lem_20 h3 fun P _ => ?_) (by linarith) (by
    have : (3 : ℝ) / S = 1 / S + 2 / S := by ring
    linarith)
  funext i m μ
  obtain ⟨k, τ⟩ := i
  have := key P ((aux_sym_1709 σ r).symm k) τ m μ
  rw [Equiv.apply_symm_apply] at this
  exact this

end aux_sym_10207.AuxNs214.AuxNs2980
