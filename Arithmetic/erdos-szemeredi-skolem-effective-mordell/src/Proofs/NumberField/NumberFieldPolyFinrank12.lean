module
public import Proofs.NumberField.NumberFieldPlaceFinrank40
public import Proofs.NumberField.NumberFieldFinrankLinIndep3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def numberFieldFinrankLogDef_106 (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (m : ℕ) (c β : Fin m → K) (k : ℤ), (∀ l, β l ≠ 0) → c ≠ 0 → ∑ l, c l * β l ^ k = 0 →
      ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧
        |(k : ℝ)| * aux_sym_9179 ![β i / β j] ≤
          2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (aux_sym_9179 ![c l] + aux_sym_9179 ![β l]) +
            finsetDef_100 A m d * (1 + Real.log |(discr K : ℝ)|)

def numberFieldFinrankDef_6 (aux_sym_9065 : ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d → ∀ γ : K, γ ≠ 0 →
    (∀ m : ℕ, 0 < m → γ ^ m ≠ 1) → 1 ≤ (aux_sym_9065 d : ℝ) * aux_sym_9179 ![γ]

def numberFieldPolyLogDef_7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (P : Polynomial K), P.natDegree ≤ e → ∀ k : ℤ,
    aux_sym_9179 ![P.eval (k : K)] ≤ aux_sym_9179 (fun j : Fin (e + 1) => P.coeff j) +
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1)

def numberFieldDef_11 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (α : Fin n → K) (l : Fin n), aux_sym_9179 ![α l] ≤ aux_sym_9179 α

def logDef_141 : Prop :=
  ∀ u a b : ℝ, 0 ≤ u → 0 ≤ b → u ≤ a + b * Real.log (u + 1) → u ≤ 2 * a + b ^ 2

def auxDef_10265 (A : ℕ → ℕ → ℕ → ℕ) (aux_sym_9065 : ℕ → ℕ) (n e d : ℕ) : ℕ :=
  2 * aux_sym_9065 d * (2 * (n ^ 2 + 2) * (n + 1 + n * e) + finsetDef_100 A n d) + (aux_sym_9065 d * (2 * (n ^ 2 + 2) * n * e)) ^ 2

end aux_sym_5167.AuxNs191.AuxNs380
