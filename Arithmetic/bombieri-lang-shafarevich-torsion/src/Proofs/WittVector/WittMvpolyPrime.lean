import Proofs.WittVector.WittMvpolyMatrix22

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V
open Fintype (card)

def primeFinsuppSumDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y : ℕ)
  (I : aux_sym_87 fun _ : Fin N × Fin N => m + 1), (∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) →
  2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
  (∀ i, ∑ k, aux_sym_8248 p I (i, k) ≤ T * p ^ m) → (∀ k, ∑ i, aux_sym_8248 p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, aux_sym_8248 p I (i, k) + y * p ^ m →
    ∀ i : Fin N, j ≤ i.val → (T - 2 * y - 1) * p ^ m ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩

def wittPrimeCoeffDef_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m σ : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (w : η → WittVector p S) (o o' : η) (a : WittVector p S),
  (w o).coeff 0 ≠ 0 → a * w o ^ σ = w o' → ∀ j ≤ m,
    (w o).coeff 0 ^ (σ * (j + 1) * p ^ j) * a.coeff j ∈
      aux_sym_280.submoduleDef_114 p K (m + 1) w (((1 + σ * j) * p ^ j : ℕ) / p ^ m : ℝ)

def wittPrimeCoeffDef_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : ℕ) (K S : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (J : aux_sym_87 fun _ : Fin N × Fin N => m + 1) (E : ℕ), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
  Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E →
    v.coeff 0 ^ E * ev K _ a (monomial J 1) ∈ aux_sym_280.submoduleDef_114 p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((E + Finsupp.weight (fun q => p ^ q.1.2) J : ℕ) / p ^ m : ℝ)

def auxDef_2151 : Prop := wittPrimeCoeffDef_15 → wittPrimeCoeffDef_16
def auxDef_6437 : Prop := primeFinsuppSumDef → wittPrimeCoeffDef_16 → wittSubmodulePrimeDef_2

end aux_sym_5167.AuxNs1036
