module

public import Proofs.Finset.ExpLogNnreal10
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.Measure.MeasureGaloisNumberField207
public import Proofs.Measure.MeasureIntegralPrime6
public import Proofs.Measure.MeasureIntegralGalois4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def auxDef_7627 (β₀ η : ℝ) : ℤ := ⌈β₀ / η⌉

def auxDef_10122 (β₀ η : ℝ) (n : ℕ) (f : ℤ → ℕ) : Prop :=
  (∀ k, f k ≤ n) ∧ ∀ k, f k ≠ 0 → 0 ≤ k ∧ (k + 1) * η ≤ β₀

def finsetSumDef_65 {N : ℕ} (β₀ η : ℝ) (f : Fin N → ℤ → ℕ) : ℝ :=
  η * ∑ k ∈ Finset.Ico 0 (auxDef_7627 β₀ η), (∑ t, (f t k : ℝ)) / N

def logSumDef_28 : Prop :=
  ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N ∧ 1 ≤ M ∧ ((N * n * M : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, auxDef_10122 β₀ η n (f t)) ∧ c₁ * n ≤ finsetSumDef_65 β₀ η f ∧
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
      ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h : ℝ), AuxStruct10 c B x sc h →
      ∀ J : ∀ α : Fin N × Fin n × Fin M,
          w.AuxNs3805 sc ((fun _ => q) α) (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) h η),
        w.AuxNs5885 J (x ^ a')
          (h * (∑ α : Fin N × Fin n × Fin M,
              aux_sym_2427.wt (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) η n 0 (auxDef_7627 β₀ η)) * Real.log q +
            (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def algHomDef_45 {K B : ℕ} (g : Fin K → ℤ → ℕ) (g' : Fin B → Bool → ℤ → ℕ) (τ : L ≃ₐ[ℚ] L) :
    Fin K ⊕ Fin B → (L ≃ₐ[ℚ] L) → ℤ → ℕ
  | .inl t, τ' => if τ' = τ then g t else fun _ => 0
  | .inr t, τ' => g' t (decide (τ' = τ))

def algHomLogSumDef : Prop :=
  ∀ w₀ : aux_sym_9833.Field.AuxNs305.AuxNs1686 L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∃ (K aux_sym_9652 : ℕ) (g : Fin K → ℤ → ℕ) (g' : Fin aux_sym_9652 → Bool → ℤ → ℕ), 1 ≤ K ∧ (aux_sym_9652 : ℝ) ≤ C * K ∧
      ((K + aux_sym_9652 : ℕ) : ℝ) ≤ x ^ a' ∧ (∀ t, auxDef_10122 β₀ η n (g t)) ∧ (∀ t b, auxDef_10122 β₀ η n (g' t b)) ∧
      c₁ * n ≤ finsetSumDef_65 β₀ η g ∧
      ∀ (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L), w.toAuxStruct6 = w₀.toAuxStruct6 →
      ∀ (sc : AuxStruct286) (h : ℝ), GaloisNumberFieldLogStruct w c B x sc h → ∀ τ : L ≃ₐ[ℚ] L,
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
      ∀ J : ∀ ν : Fin K ⊕ Fin aux_sym_9652,
          w.AuxNs3532 sc ((fun _ => q) ν) fun τ' => aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (algHomDef_45 L g g' τ ν τ')) h η,
        AuxNs1108 w J (x ^ a')
          (h * (∑ ν : Fin K ⊕ Fin aux_sym_9652, ∑ τ' : L ≃ₐ[ℚ] L,
              aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (algHomDef_45 L g g' τ ν τ')) η n 0 (auxDef_7627 β₀ η)) * Real.log q +
            K * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

end Field

section h_step_8644

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_8130 (K s : ℕ) (ψ : ℕ → ℕ) : ℤ → ℕ := fun i =>
  if 0 ≤ i ∧ i + s + 1 ≤ K then ψ ((K : ℤ) - 1 - s - i).toNat else 0

open Classical in
def aux_sym_8317 {N I : ℕ} (η : ℝ) (aux_sym_7739 : Fin N → Fin I) (start : Fin N → ℕ)
    (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : Fin I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ ν ∈ Finset.univ.filter (fun ν => aux_sym_7739 ν = b), aux_sym_7892 η (fun j => (ψ ν τ j : ℝ)) (start ν) u

open Classical in
def algHomExpLogDef : Prop :=
  ∀ w₀ : aux_sym_9833.Field.AuxNs305.AuxNs1686 L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 10 →
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L), w.toAuxStruct6 = w₀.toAuxStruct6 → ∀ (sc : AuxStruct286) (h : ℝ), GaloisNumberFieldLogStruct w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (N I : ℕ) (aux_sym_7739 : Fin N → Fin I), (N : ℝ) ≤ x ^ a → (I : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun ν => aux_sym_7739 ν = b).card : ℝ) ≤ x) →
    ∀ (start num : Fin N → ℕ) (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ ν τ j, ψ ν τ j ≤ num ν) → (∀ ν, (num ν : ℝ) ≤ x) →
      (∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0) →
      (∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ ν ν', ν ≠ ν' → aux_sym_7739 ν = aux_sym_7739 ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
        (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η) →
    ∀ D : ℝ, ∀ J : ∀ ν : Fin N, w.AuxNs3532 sc ((fun _ => q) ν) fun τ' =>
        aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 K (start ν) (ψ ν τ'))) h η,
      AuxNs1108 w J (x ^ a) D (x ^ (-A)) →
      ∑ b, integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K₀ (Real.log x) (aux_sym_8317 L η aux_sym_7739 start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, integralSumDef_3 (Real.log x) (aux_sym_8317 L η aux_sym_7739 start ψ b) +
          ∑ b, (integralSumDef_3 (Real.log x) (aux_sym_8317 L η aux_sym_7739 start ψ b) *
              aux_sym_127 (Real.log x) (aux_sym_8317 L η aux_sym_7739 start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * integralSumDef_3 (Real.log x) (aux_sym_8317 L η aux_sym_7739 start ψ b)) +
          C * ∑ ν, (num ν : ℝ) ^ 2 * Real.exp (-((start ν : ℝ) * η)) + I / Real.sqrt x

end h_step_8644

end aux_sym_10207
