module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureGaloisNumberField109
public import Proofs.Measure.MeasureGaloisNumberFieldLe224
public import Proofs.Measure.MeasureGaloisNumberField162
public import Proofs.Measure.MeasureGaloisNumberField52

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_nnreal_of_card_lem {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) :
    AuxNs2219 ω S n fun P (i : (σ ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun _ : σ => (0 : ℕ → ℝ → ℝ≥0)) i.1 := by
  have hS : (0 : ℝ) ≤ S := le_trans (by positivity) hσ
  refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, ?_, ha.2.2⟩
  · rcases i with ⟨α | α, g⟩
    · exact (ha.1 P hP).1 (α, g)
    · show AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0)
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

theorem alg_hom_nnreal_of_card_lem_2 {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) :
    AuxNs2219 ω S n fun P (i : (σ ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun _ : σ => (0 : ℕ → ℝ → ℝ≥0)) (fun α => a P (α, i.2)) i.1 := by
  have hS : (0 : ℝ) ≤ S := le_trans (by positivity) hσ
  refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, ?_, ha.2.2⟩
  · rcases i with ⟨α | α, g⟩
    · show AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0)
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
theorem AuxNs6885.aux_sym_50 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.AuxNs2627 ω S n q) (hq' : w.AuxNs2627 ω S n q') (h_step_55426 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_step_34892 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : AuxNs6885 w ω S n a q B e) :
    AuxNs6885 w ω S n a q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_step_35867 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
  have hG : S ^ 30 ≤ G := h_step_35867.trans hreg.1.2.1
  have h_step_52864 : 0 ≤ S ^ 30 := by positivity
  have h_step_41095 : 1 / S ≤ 1 := by rw [div_le_one (by linarith)]; exact hS1
  have aux_sym_2720 := AuxNs6885.split hreg ha hσ hq hq' h_step_55426 h_step_34892 (θ := 0) (by simp only [NNReal.coe_zero]; linarith)
    (by linarith) (by linarith) h
  simp only [min_zero, tsub_zero] at aux_sym_2720
  have h_step_12413 := AuxNs6885.swap (a := fun _ _ => (0 : ℕ → ℝ → ℝ≥0)) (a' := a) (alg_hom_nnreal_of_card_lem_2 ha hσ) aux_sym_2720
  have h_step_34073 : w.AuxNs2627 ω S n (Sum.elim q' q) := fun x => by
    cases x with
    | inl α => exact hq' α
    | inr α => exact hq α
  have h_step_32021 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q' q γ := by
    rintro (α | α) P hP
    · exact h_step_34892 α P hP
    · have h0 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
      have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α := h_step_34892 α P hP
        _ ≤ q' α * S ^ 20 := le_mul_of_one_le_right h0 h_step_14798
        _ ≤ q α := h_step_55426 α
  have hd := AuxNs6885.drop hreg (a := a) (a' := fun _ _ => (0 : ℕ → ℝ → ℝ≥0)) (alg_hom_nnreal_of_card_lem ha hσ) h_step_34073
    h_step_32021 (by linarith) (by linarith) h_step_12413
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]
  exact hd

end aux_sym_10207.AuxNs214
