module
public import Proofs.NumberField.NumberFieldFinrankLinIndep3
public import Proofs.NumberField.NumberFieldPlaceFinrank41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def auxDef_9410 (a x : Fin n → K) : Fin (n + 1) → K := Fin.cons (-1) fun i => a i * x i

def numberFieldPlaceFinrankDef_12 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (T : Finset (FinitePlace K)) (a x : Fin n → K),
    (∀ i, placeFinsetDef_5 T (x i)) → ∑ i, a i * x i = 1 →
    (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      finsetSumDef_128 (auxDef_9410 a x) ∧
      placeFinrankIdealDef_2 (auxDef_9410 a x) ≤ Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ) + 2 * n * aux_sym_9179 a ∧
      aux_sym_9179 x ≤ aux_decl_372 (auxDef_9410 a x) + n * aux_sym_9179 a

def numberFieldDef_211 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a x : Fin 1 → K), a 0 * x 0 = 1 → aux_sym_9179 x ≤ aux_sym_9179 a

def logFinsetProdDef : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℤ), Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) →
    aux_decl_372 (fun i => (a i : ℚ)) = Real.log (aux_sym_7327 a) ∧
    placeFinrankIdealDef_2 (fun i => (a i : ℚ)) ≤ Real.log (prodDef_16 (∏ j, (a j).natAbs)) ∧
    (1 : ℝ) ≤ prodDef_16 (∏ j, (a j).natAbs) ∧ ∀ i, |(a i : ℝ)| ≤ aux_sym_7327 a

def logFinsetDef_2 : Prop :=
  (∀ a : Fin 2 → ℤ, a 0 + a 1 = 0 → Finset.univ.gcd a = 1 → ∀ i, |a i| = 1) ∧
    Real.log |(discr ℚ : ℝ)| = 0

def auxDef_7442 (A : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  A n d 0 + (n.choose 2 + 1) * (2 * n + 1) + n + 1

def auxDef_8955 (A : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * A n 1 0 + n.choose 2 + 1

end aux_sym_5167.AuxNs191.AuxNs380
