import Proofs.NumberField.NumberFieldPlaceMatrixDefs5
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix

def numberFieldPlaceExpDef : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (μ : K), μ ≠ 0 →
      aux_decl_372 (μ • x) = aux_decl_372 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R)
      (aux_sym_5389 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      lhs L T h_step_14247 aux_sym_5389 (μ • x) = lhs L T h_step_14247 aux_sym_5389 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < auxDef_2074 x ∧ 0 ≤ aux_decl_372 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → aux_decl_372 (fun i => x (e i)) ≤ aux_decl_372 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → aux_decl_372 x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → aux_decl_372 (L r) ≤ aux_sym_9179 (L r) ∧ aux_sym_9179 (L r) ≤ aux_sym_2782 L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (placeIdealFinsetDef T) ∧
      0 ≤ aux_sym_2782 L ∧ 1 ≤ aux_sym_260 L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R)
      (aux_sym_5389 : FinitePlace K → Fin n → Fin R), AuxNs100 L T h_step_14247 aux_sym_5389 →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ), AuxNs1993 (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)

end aux_sym_4781.AuxNs4098
