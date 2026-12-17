module
public import Proofs.NumberField.NumberFieldPlaceFinrank46
public import Proofs.NumberField.NumberFieldPlaceMatrix30
public import Proofs.NumberField.NumberFieldPlaceFinrank41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def numberFieldPlaceFinrankDef_46 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), expDef_13 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R)
      (aux_sym_5389 : FinitePlace K → Fin n → Fin R), AuxNs100 L T h_step_14247 aux_sym_5389 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), AuxNs1993 (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (placeIdealFinsetDef T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (numberFieldLogDef_7 K h₁ + S₀) ≤ h →
      aux_decl_372 (aux_sym_245 (auxDef_3289 x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def auxDef_13832 : Prop :=
  ∀ (aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_4249 : ℕ → ℕ → ℕ → ℕ), numberFieldPlaceMatrixDef_2 aux_sym_10419 → numberFieldPlaceFinrankDef_34 C₃ →
    numberFieldPlaceFinrankDef_42 h_step_4249 → matrixDef_335 → matrixDetProdDef_5 → matrixDetProdDef_4 → numberFieldLinIndepFinsetDef_2 → numberFieldPlaceFinrankDef_46 (aux_decl_586 aux_sym_10419 C₃ h_step_4249)

def auxDef_7266 (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def auxDef_11060 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_39155 : ℕ → ℕ), numberFieldPlaceFinsetDef_7 →
    numberFieldPlaceFinrankDef_34 C₃ → numberFieldPlaceFinrankDef_36 C₇ → numberFieldSubmoduleDef_6 → numberFieldSubmoduleDef → numberFieldFinrankLogDef_79 Cₛ → numberFieldPlaceFinrankDef_98 h_step_39155 →
    numberFieldPlaceFinrankDef_46 G → auxDef_10765 (aux_decl_678 G C₃ C₇ Cₛ h_step_39155) auxDef_7266

def numberFieldSubmoduleSumDef : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    auxDef_12003 (auxDef_12414 (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ finsetSumDef_128 x

def auxDef_4958 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (h_step_39155 : ℕ → ℕ), numberFieldPlaceFinsetDef_7 →
    numberFieldPlaceFinrankDef_34 C₃ → numberFieldPlaceFinrankDef_36 C₇ → numberFieldPlaceFinrankDef_98 h_step_39155 → numberFieldPlaceFinrankDef_46 G → numberFieldSubmoduleSumDef →
    auxDef_9189 fun n d t => aux_decl_678 G C₃ C₇ (fun _ _ _ => 0) h_step_39155 n (n + 1) d t

end aux_sym_5167.AuxNs191.AuxNs380
