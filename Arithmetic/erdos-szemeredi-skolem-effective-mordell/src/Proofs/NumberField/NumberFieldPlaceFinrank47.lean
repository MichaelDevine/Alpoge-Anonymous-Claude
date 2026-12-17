module
public import Proofs.NumberField.NumberFieldPlaceFinrank41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def numberFieldPlaceFinrankDef_70 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (h_step_14247 w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (aux_sym_5389 v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T h_step_14247 aux_sym_5389 x ∧
        Real.log (lhs L T h_step_14247 aux_sym_5389 x) = -((Module.finrank ℚ K : ℝ) * placeFinrankLogDef_2 L T h_step_14247 aux_sym_5389 x)

def numberFieldDef_185 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < auxDef_2074 x

def numberFieldPlaceLogDef_7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ aux_sym_2782 L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (placeIdealFinsetDef T) ∧ ∀ r, aux_decl_372 (L r) ≤ aux_sym_2782 L

def numberFieldPlaceFinrankDef_11 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    finsetSumDef_128 x → ∃ (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin (n + 1))
      (aux_sym_5389 : FinitePlace K → Fin n → Fin (n + 1)), AuxNs100 (auxDef_12414 n) T h_step_14247 aux_sym_5389 ∧
      Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ) = placeFinrankIdealDef_2 x ∧
      ((n : ℝ) + 1) * aux_decl_372 x - n * Real.log n ≤ placeFinrankLogDef_2 (auxDef_12414 n) T h_step_14247 aux_sym_5389 (fun j : Fin n => x j.succ)

def numberFieldLogSumDef : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    finsetSumDef_128 x →
      aux_decl_372 (fun j : Fin n => x j.succ) ≤ aux_decl_372 x ∧ aux_decl_372 x ≤ aux_decl_372 (fun j : Fin n => x j.succ) + Real.log n

def numberFieldLogDef_21 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), aux_sym_8602 (auxDef_12414 (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def auxDef_890 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def aux_decl_815 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end aux_sym_5167.AuxNs191.AuxNs380
