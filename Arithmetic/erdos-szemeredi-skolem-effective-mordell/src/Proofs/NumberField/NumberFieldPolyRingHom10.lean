module
public import Proofs.Computability.ComputableListSum6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly57

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Polynomial

def polySumDef_9 (N : ℕ) (c : Fin N → ℤ) : ℤ[X] :=
  X ^ N - ∑ i : Fin N, C (c i) * X ^ (Fin.rev i : ℕ)

def sumDef_21 {R : Type*} [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s : ℕ → R) : Prop :=
  ∀ k, s (k + N) = ∑ i : Fin N, (c i : R) * s (k + (Fin.rev i : ℕ))

def expPolySum_2 {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def ringHomComplexNormDef_2 {K : Type*} [Field K] (R : ℝ) (x : K) : Prop :=
  IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R

def ZerosPeriodicFromInternal (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def skolemPeriod_2 (N : ℕ) : ℕ := (auxDef_661 N.factorial).factorial

def auxDef_9006 (N M : ℕ) : ℕ := N.factorial * (N ^ N * (M + 1) ^ N) ^ N

def auxDef_1790 (N M L R : ℕ) : ℕ := N ^ 2 * (M + 1) ^ L * (2 * L) ^ N * R

def auxDef_490 (N M : ℕ) : ℕ :=
  auxDef_1790 N M (skolemPeriod_2 N) (auxDef_9006 N M)

def finsetSumDef_102 (A : ℕ → ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), A n N d

def finsetSumDef_154 (C : ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), C n d

def auxDef_11828 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  finsetSumDef_102 A N * (1 + skolemPeriod_2 N * (M + 1) + N * auxDef_490 N M +
    finsetSumDef_154 C N * (M + 2)) + auxDef_490 N M + 1

def finsetSumDef_49 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  ∑ N' ∈ Finset.range (N + 1), skolemPeriod_2 N' * (auxDef_11828 A C N' M + 1) + N

def auxDef_10030 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  finsetSumDef_49 A C N M + skolemPeriod_2 N

end aux_sym_5167.AuxNs191.AuxNs380
