module
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Measure.MeasureIntegrableIntegralLe86
public import Proofs.Galois.GaloisNumberFieldMatrixLe18
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Matrix.MatrixDetDistLe3
public import Proofs.General.SqrtNnrealCardLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3284
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

open Classical in
theorem card_le_lem_205 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_step_4520 : w.AuxNs3444 c sc g)
    (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : aux_sym_10033.AuxStruct29 w.W.M k} {R B : ℝ}
    (hI : AlgHomZmodDistStruct w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B aux_sym_7877.j aux_sym_7877.τ aux_sym_7877.b k aux_sym_7877.V cN D) :
    (∀ v, (k : ℝ) ^ 2 * aux_sym_2804 (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * aux_sym_7877.aux_sym_2934 + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * aux_sym_7877.aux_sym_2934 - 2 * k * aux_sym_7877.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 ∧
    D.aux_sym_228.aux_sym_92 ≤ k * aux_sym_7877.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    Real.sqrt aux_sym_7877.aux_sym_2934 ≤ g.β * sc.T ^ 3 ∧
    aux_sym_6032 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 := by
  classical
  obtain ⟨⟨-, hW⟩, -⟩ := h_step_4520
  have h_step_49283 : sc.T ^ c ≤ g.β := hW.2.2.1
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith only [hT]
  have h_step_36393 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_49283
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_36393
  have h_step_45916 : 0 < g.β := by linarith only [h_step_10953]
  have h_step_54726 : 1 ≤ sc.T ^ 60 := one_le_pow₀ aux_sym_9572
  have h_step_38162 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have h_step_49722 : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have h_step_4343 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h_step_19826 : sc.T ^ 61 = sc.T * sc.T ^ 60 := by ring
    nlinarith only [h_step_38162, h_step_19826, hT, h_step_54726]
  have aux_sym_6142 : (1 : ℝ) ≤ k := h_step_54726.trans h_step_49722
  have h_step_43967 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (F := ℚ) (E := L), AuxNs1686.finrank_card_eq_lem]
  have hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, h_step_43967, Nat.cast_mul, mul_comm]
    exact aux_sym_7877.card
  obtain ⟨h_step_1013, -⟩ := AuxNs5429.card_le_lem_380 (card := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (k := k)
    hT h_step_36393 h_step_4343 hcard (by positivity) le_rfl
  obtain ⟨h_step_53842, h_step_10353, h_step_45960⟩ := aux_le_lem_740 hI
  have h_step_30410 := alg_hom_card_le_lem_7 hI
  have h_step_21100 : aux_sym_7877.aux_sym_2934 = nnrealSumDef_18 sc.n aux_sym_7877.b := rfl
  have h_step_41229 : aux_sym_7877.D₁ = integralNnrealFinsetDef_2 sc.n (aux_sym_7877.b (none, aux_sym_7877.τ)) (aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ)) := rfl
  rw [h_step_21100, h_step_41229]
  have h_step_19945 : 0 ≤ cardDef_67 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold cardDef_67 aux_sym_2300
    positivity
  have h_step_1806 : 100 * (k : ℝ) ^ 2 * (g.β * (sc.T ^ 190)⁻¹ + 3) * (g.β * sc.T ^ 2) * sc.T +
      10 * (g.β * sc.T ^ 2) ^ 2 * sc.T + 1 ≤
      aux_sym_6032 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold aux_sym_6032
    linarith only [h_step_19945]
  set E := aux_sym_6032 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k with hE
  set aux_sym_2934 := nnrealSumDef_18 sc.n aux_sym_7877.b with h_step_4380
  set D₁ := integralNnrealFinsetDef_2 sc.n (aux_sym_7877.b (none, aux_sym_7877.τ)) (aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ)) with h_step_52010
  set e₁ := g.β * (sc.T ^ 190)⁻¹ with h_step_1875
  set aux_sym_1872 := g.β * sc.T ^ 2 with h_step_9928
  set s := √aux_sym_2934 with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = aux_sym_2934 := Real.sq_sqrt h_step_53842
  have h_step_25182 : 0 ≤ e₁ := by positivity
  have h_step_34437 : 1 ≤ sc.T ^ 190 := one_le_pow₀ aux_sym_9572
  have h_step_21622 : e₁ ≤ g.β := by
    rw [h_step_1875]
    calc g.β * (sc.T ^ 190)⁻¹ ≤ g.β * 1 := by gcongr; exact inv_le_one_of_one_le₀ h_step_34437
      _ = g.β := mul_one _
  have aux_sym_10464 : 1 ≤ sc.T ^ 2 := one_le_pow₀ aux_sym_9572
  have h_step_19939 : 0 ≤ aux_sym_1872 := by positivity
  have h_step_13003 : e₁ ≤ aux_sym_1872 := by
    rw [h_step_9928]; nlinarith only [h_step_21622, aux_sym_10464, h_step_45916]
  have h_step_19095 : 1 ≤ aux_sym_1872 * sc.T := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_10464) aux_sym_9572
  have aux_sym_969 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have h_step_3248 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [aux_sym_6142]
  have h_step_22166 : 0 ≤ (k : ℝ) ^ 2 * aux_sym_1872 * sc.T := by positivity
  have h_step_23313 : (s + e₁) ^ 2 ≤ aux_sym_2934 + 3 * aux_sym_1872 * sc.T * e₁ := by
    have h3 : s * e₁ ≤ aux_sym_1872 * sc.T * e₁ := mul_le_mul_of_nonneg_right h_step_10353 h_step_25182
    have h4 : e₁ * e₁ ≤ aux_sym_1872 * e₁ := mul_le_mul_of_nonneg_right h_step_13003 h_step_25182
    have h5 : aux_sym_1872 * e₁ * 1 ≤ aux_sym_1872 * e₁ * sc.T := mul_le_mul_of_nonneg_left aux_sym_9572 (mul_nonneg h_step_19939 h_step_25182)
    nlinarith only [hsq, h3, h4, h5]
  have aux_sym_9068 : (k : ℝ) ^ 2 * (3 * aux_sym_1872 * sc.T * e₁) ≤ E := by
    have h1 : (k : ℝ) ^ 2 * (3 * aux_sym_1872 * sc.T * e₁) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * sc.T := by
      nlinarith only [h_step_22166, h_step_25182]
    have h2 : 0 ≤ 10 * aux_sym_1872 ^ 2 * sc.T + 1 := by positivity
    linarith only [h1, h2, h_step_1806]
  have h_step_4308 : 0 ≤ E := by
    have h1 : 0 ≤ (k : ℝ) ^ 2 * (3 * aux_sym_1872 * sc.T * e₁) := by positivity
    linarith only [h1, aux_sym_9068]
  have h_step_29637 : E ≤ g.β ^ 2 * sc.T ^ 30 := h_step_1013
  have hz2 : ∀ v, aux_sym_2804 (D.z v) ^ 2 ≤ (s + e₁) ^ 2 := fun v =>
    pow_le_pow_left₀ (aux_sym_6881 _) (h_step_45960 v) 2
  have aux_sym_4448 := aux_le_lem_446 D (ζ := s + e₁) h_step_45960 (p := (0, 1)) (by simp)
  have h_step_49081 : 0 ≤ D.aux_sym_228.aux_sym_92 := D.aux_sym_228.aux_le_lem_6648
  have h_step_4435 : (k : ℝ) ^ 2 * (s + e₁) ^ 2 ≤ (k : ℝ) ^ 2 * aux_sym_2934 + E := by
    have := mul_le_mul_of_nonneg_left h_step_23313 aux_sym_969
    linarith only [this, aux_sym_9068]
  have aux_sym_8602 := aux_sym_6881 (D.aux_sym_228.aux_sym_347 (0, 1))
  have h_step_38660 : 0 ≤ (k : ℝ) * (s + e₁) := by positivity
  have h_step_212 : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ (k : ℝ) * (s + e₁) := by
    by_contra hc
    push_neg at hc
    have h1 := mul_self_lt_mul_self h_step_38660 hc
    nlinarith only [h1, aux_sym_4448, h_step_49081]
  have h_step_27030 : 3 * aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ E := by
    have h_step_49366 : (k : ℝ) * (s + e₁) ≤ (k : ℝ) * (aux_sym_1872 * sc.T + e₁) := by
      have : s + e₁ ≤ aux_sym_1872 * sc.T + e₁ := by linarith only [h_step_10353]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1 : 3 * ((k : ℝ) * (aux_sym_1872 * sc.T)) ≤ 300 * ((k : ℝ) ^ 2 * aux_sym_1872 * sc.T) := by
      nlinarith only [mul_le_mul_of_nonneg_right h_step_3248 (by positivity : (0 : ℝ) ≤ aux_sym_1872 * sc.T), h_step_22166]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * aux_sym_1872 * sc.T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right h_step_3248 h_step_25182
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (aux_sym_1872 * sc.T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, h_step_19095]
      nlinarith only [h3, h4, h_step_25182, h_step_22166]
    have aux_sym_10106 : 100 * ((k : ℝ) ^ 2 * aux_sym_1872 * sc.T) * e₁ + 300 * ((k : ℝ) ^ 2 * aux_sym_1872 * sc.T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * sc.T := by ring
    have h7 : 0 ≤ 10 * aux_sym_1872 ^ 2 * sc.T + 1 := by positivity
    nlinarith only [h_step_212, h_step_49366, h1, h2, aux_sym_10106, h7, h_step_1806]
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hz2 v) aux_sym_969
    linarith only [this, h_step_4435, h_step_29637]
  · linarith only [h_step_30410, h_step_29637]
  · linarith only [aux_sym_4448, h_step_4435, h_step_30410, h_step_29637, h_step_4308]
  · linarith only [h_step_27030, h_step_29637]
  · have : aux_sym_1872 * sc.T = g.β * sc.T ^ 3 := by rw [h_step_9928]; ring
    linarith only [h_step_10353, this]
  · exact h_step_29637

end aux_sym_9833.Field.AuxNs305.AuxNs3284
