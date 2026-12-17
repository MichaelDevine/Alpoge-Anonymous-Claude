module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def placeISupDef_2 (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def placeISupDef (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def auxDef_2074 (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, placeISupDef_2 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, placeISupDef v x

def aux_decl_372 (x : Fin n → K) : ℝ := Real.log (auxDef_2074 x) / (Module.finrank ℚ K : ℝ)

def aux_sym_9179 (l : Fin n → K) : ℝ := aux_decl_372 (Fin.cons 1 l : Fin (n + 1) → K)

def aux_sym_2782 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, aux_sym_9179 (L r)

def placeIdealFinsetDef (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def aux_sym_260 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + aux_sym_2782 L + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T)

def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (h_step_14247 w i) ⬝ᵥ x) / placeISupDef_2 w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (aux_sym_5389 v i) ⬝ᵥ x) / placeISupDef v x

def AuxNs100 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (h_step_14247 w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (aux_sym_5389 v i)

def numberFieldPlaceFinrankDef_43 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R), AuxNs100 L T h_step_14247 aux_sym_5389 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_step_14247 aux_sym_5389 x ≤ auxDef_2074 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * aux_sym_260 L T < aux_decl_372 x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ aux_decl_372 y ≤ A * aux_sym_260 L T

def auxDef_14015 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, numberFieldPlaceFinrankDef_43 n R d t A

def auxDef_8861 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → numberFieldPlaceFinrankDef_43 n R d t (A n R d t)

def computableDef_46 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_8861 fun n R d t => A (n, R, d, t)

def numberFieldPlaceFinrankDef_47 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R), AuxNs100 L T h_step_14247 aux_sym_5389 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_step_14247 aux_sym_5389 x ≤ auxDef_2074 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * aux_sym_260 L T < aux_decl_372 x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ aux_decl_372 y ≤ B * (1 + aux_sym_2782 L)

def auxDef_7995 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, numberFieldPlaceFinrankDef_47 n R d t A (B n)

def auxDef_11875 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → numberFieldPlaceFinrankDef_47 n R d t (A n R d t) (B n)

def computableDef_83 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    auxDef_11875 (fun n R d t => A (n, R, d, t)) B

def aux_sym_7327 (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|

def aux_sym_7731 {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + aux_sym_2782 L + Real.log |(discr F : ℝ)|

def complexDef_33 (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ aux_sym_7327 x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * aux_sym_7731 L < Real.log (aux_sym_7327 x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (aux_sym_7327 y) ≤ A * aux_sym_7731 L

def auxDef_12020 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, complexDef_33 n R d t A

def auxDef_3766 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → complexDef_33 n R d t (A n R d t)

def computableDef_155 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_3766 fun n R d t => A (n, R, d, t)

end aux_sym_5167.AuxNs191.AuxNs380
