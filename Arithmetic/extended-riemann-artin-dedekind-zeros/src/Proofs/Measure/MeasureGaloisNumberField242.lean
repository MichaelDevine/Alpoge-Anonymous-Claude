module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureGaloisNumberField118
public import Proofs.Measure.MeasureGaloisNumberField243
public import Proofs.Measure.MeasureGaloisNumberField135
public import Proofs.Measure.MeasurableMeasureNnreal5
public import Proofs.Measure.MeasureZmodNnreal12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs2980

open aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem of_alg_hom_nnreal_lem_20 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a b : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : AuxNs6885 w ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) : AuxNs6885 w ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

open Classical in
theorem of_alg_hom_nnreal_lem_18 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : AuxNs6885 w ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : AuxNs6885 w ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

open Classical in
theorem of_alg_hom_nnreal_lem_15 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : AuxNs6885 w ω S n a q B e) (hq : ∀ α, q α = q' α) :
    AuxNs6885 w ω S n a q' B e := by
  obtain rfl : q = q' := funext hq
  exact h

open Classical in
theorem of_alg_hom_nnreal_lem_7 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ]
    [Fintype σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : AuxNs2219 ω S n a) {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : AuxNs6885 w ω S n a (fun α => q' (eqv α)) B e) :
    AuxNs6885 w ω S n (fun P i => a P (eqv.symm i.1, i.2)) q' B e := by
  intro X hX
  have hX' : AuxNs2909 fun o α => X (eqv α) o := by
    have := aux_sym_1069.aux_lem_17925 hX (Equiv.piCongrLeft (fun α => aux_sym_8728 w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').aux_sym_89 hst (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → w.algHomDef_175 1 (X α₁) = w.algHomDef_175 1 (X α₂) := by
    rintro _ _ rfl
    rfl
  have h2 : auxDef_9001 w (fun α => X (eqv α)) ∘ (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L))).symm = auxDef_9001 w X := by
    funext i o
    show i.2 • w.algHomDef_175 1 (X (eqv (eqv.symm i.1))) o = i.2 • w.algHomDef_175 1 (X i.1) o
    rw [key _ _ (eqv.apply_symm_apply i.1)]
  rw [h2] at h1
  exact h1

theorem of_alg_hom_nnreal_lem_14 {ω : AuxNs26} {S : ℝ} {n : ℕ} {ν : Type} [Fintype ν]
    {A : Nat.Primes → ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : AuxNs2219 ω S n A)
    (hcard : 2 * (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    AuxNs2219 ω S n fun P (i : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α j μ => min (A P (α, i.2) j μ) θ) (fun α j μ => A P (α, i.2) j μ - θ) i.1 := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hA.2.2⟩
  · rintro ⟨α | α, τ⟩
    exacts [((hA.1 P hP).1 (α, τ)).of_nnreal_lem θ, ((hA.1 P hP).1 (α, τ)).aux_lem_464 θ]
  · rintro ⟨α | α, τ⟩ m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((hA.1 P hP).2 (α, τ) m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((hA.1 P hP).2 (α, τ) m μ)
  · have : (Fintype.card ((ν ⊕ ν) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 * Fintype.card (ν × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this]
    exact hcard

def aux_sym_1709 (σ : Type) (r : ℕ) : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) ≃ σ × Fin (2 ^ (r + 1)) :=
  (Equiv.prodSumDistrib σ (Fin (2 ^ r)) (Fin (2 ^ r))).symm.trans
    (Equiv.prodCongr (Equiv.refl σ) (auxDef_5066 r))

theorem aux_sym_7825 (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    aux_sym_1709 σ r (Sum.inl (α, j)) = (α, auxDef_5066 r (Sum.inl j)) := by
  simp [aux_sym_1709]

theorem aux_sym_10997 (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    aux_sym_1709 σ r (Sum.inr (α, j)) = (α, auxDef_5066 r (Sum.inr j)) := by
  simp [aux_sym_1709]

end aux_sym_10207.AuxNs214.AuxNs2980
