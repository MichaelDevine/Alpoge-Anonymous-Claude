module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureGaloisNumberField109
public import Proofs.Measure.MeasureGaloisNumberFieldLe224
public import Proofs.Measure.MeasureGaloisNumberField213
public import Proofs.Measure.MeasureGaloisNumberFieldLe32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem AuxNs6885.split {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.AuxNs2627 ω S n q) (hq' : w.AuxNs2627 ω S n q') (h_step_55426 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_step_34892 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2) (h : AuxNs6885 w ω S n a q B e) :
    AuxNs6885 w ω S n (fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ)
        (fun α j μ => a P (α, i.2) j μ - θ) i.1) (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.AuxStruct101 ω := hreg.2.1
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    have h0 : (0 : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := Nat.cast_nonneg _
    linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, h_step_24688, h_step_42346, h_step_5212, hXI, hIX⟩ := AuxStruct11.finset_exists_lem_11 (D := w.D) q q'
  have h_step_18853 : AuxNs2909 Z := (aux_sym_3104.1 h_step_24688).1
  have h_step_45997 : AuxNs2909 X' := (aux_sym_3104.1 h_step_24688).2.1
  have hst' := AuxNs1078.of_alg_hom_nnreal_lem_14 ha hσ θ
  refine AuxNs3323.of_alg_hom_nnreal_lem_5 hst' hω (X := fun γ o => AuxStruct11.auxDef_2921 Z X' γ o) (AuxStruct11.aux_lem_21172 h_step_24688) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, h_step_24555, h_step_27967⟩ :=
    h (fun α o => auxDef_3892 (w.aux_decl_33 1) (Z o α) (aux_sym_1850 (w.aux_decl_33 1) (X' o α))) (AuxStruct11.aux_lem_21056 (w.aux_decl_33 1) h_step_24688)
  have h_step_29535 := AuxStruct11.log_card_le_lem_13 h_step_18853 hS0.le (fun α => (hq α).1) hcard
  have h_step_37984 := AuxStruct11.log_card_le_lem_13 h_step_45997 hS0.le (fun α => (hq' α).1) hcard
  have h_step_29385 : H (aux_sym_9859 I) ≤ S ^ 2 := (aux_le_lem_9674 h_step_18853.1 h_step_5212).trans h_step_29535.1
  have h_step_54156 : H (aux_sym_9859 I') ≤ S ^ 2 := (aux_le_lem_9674 h_step_45997.1 hIX).trans h_step_37984.1
  obtain ⟨y, hy, h_step_50292⟩ := w.dist_le_of_nnreal_finset_lem hreg hy₀ hB h_step_18853.1 h_step_45997.1 h_step_29535.1 h_step_37984.1 h_step_29385 h_step_54156 hθ hTS.le
  have key := fun P (hP : P ∈ ω.S) =>
    AuxNs1078.alg_hom_zmod_le_of_card_lem hreg ha hσ hq hq' h_step_55426 h_step_34892 hθ hTS hd h_step_24688 h_step_42346 h_step_5212 hXI hIX h_step_27967 y hP
  choose! E hE aux_sym_446 using key
  refine w.of_zmod_dist_lem_12 hreg
    (AuxNs1078.of_alg_hom_nnreal_lem_9 hreg ha hσ θ hq hq' h_step_55426 h_step_34892 h_step_24688) hy le_rfl E hE hf₀
    (by linarith) h_step_24555 ?_
  exact AuxNs26.AuxNs6603.mono ω h_step_50292 le_rfl fun P hP hg => aux_sym_446 P hP hg


end aux_sym_10207.AuxNs214
