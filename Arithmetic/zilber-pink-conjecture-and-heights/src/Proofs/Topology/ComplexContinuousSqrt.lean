import Mathlib
import Proofs.Finrank.FinrankComplexDerivDefs
import Proofs.MvPolynomial.MvpolyDetFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

noncomputable section

def aux_sym_1703 (t : ℝ) : ℝ := 2 * t / (1 + Real.sqrt (1 + 4 * t ^ 2))
def aux_sym_10145 (u : ℝ) : ℝ := (u + Real.sqrt (u ^ 2 + 4)) / 2
def aux_sym_4812 (t u : ℝ) : ℂ := aux_sym_1703 t + (3 / 4 + aux_sym_10145 u) * Complex.I
def aux_sym_4636 {ι ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : ℂ := aux_sym_4812 (x (e₁ n)) (x (e₂ n))

def aux_sym_3765 : Prop :=
  (∃ K : AuxNs6402.AuxNs2220 8, ∀ (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] (e₁ e₂ : ν → ι) (S : ℕ),
    Function.Injective (Sum.elim e₁ e₂) → 16 ≤ S → Fintype.card ι ≤ S →
      ∃ L : List (AuxNs6402.aux_sym_6047 ι), K.ok S L ∧ ∀ n,
        (fun x => (aux_sym_4636 e₁ e₂ x n).re) ∈ AuxNs6402.W L ∧ (fun x => (aux_sym_4636 e₁ e₂ x n).im) ∈ AuxNs6402.W L ∧
        (fun x => (aux_sym_1422.aux_sym_5590 (aux_sym_4636 e₁ e₂ x n)).re) ∈ AuxNs6402.W L ^ 4 ∧
        (fun x => (aux_sym_1422.aux_sym_5590 (aux_sym_4636 e₁ e₂ x n)).im) ∈ AuxNs6402.W L ^ 4) ∧
  Continuous (fun p : ℝ × ℝ => aux_sym_4812 p.1 p.2) ∧ Function.Injective (fun p : ℝ × ℝ => aux_sym_4812 p.1 p.2) ∧
  Set.range (fun p : ℝ × ℝ => aux_sym_4812 p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im}

end

end AuxNs1566.K
