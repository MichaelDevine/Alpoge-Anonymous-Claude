module

public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Measure.MeasurableMeasureIntegrableEq34

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

section AuxNs1889

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def finsetDef_414 (aux_sym_7579 b : ℕ) : Finset ℕ := (Finset.Icc 1 (2 * aux_sym_7579 / b)).image (· * b)

def polyMatrixISupDef (g : Matrix (Fin 2) (Fin 2) K) (aux_sym_7579 b : ℕ) (B : ℕ → AuxNs4727 M) : M.Sub (Fin (2 * aux_sym_7579)) :=
  ⨆ i ∈ finsetDef_414 aux_sym_7579 b, ((B i).aux_sym_3864 g i).map (polyMatrixCoeffDef_3 ((Polynomial.X : K[X]) ^ (2 * aux_sym_7579 - i)) i (2 * aux_sym_7579))

def matrixDef_188 (g : Matrix (Fin 2) (Fin 2) K) (aux_sym_7579 b : ℕ) (B : ℕ → AuxNs4727 M) (z : M.F) : ℝ :=
  aux_sym_3844.aux_sym_6360 (polyMatrixISupDef g aux_sym_7579 b B) - aux_sym_3844.aux_sym_6360 (polyMatrixISupDef g aux_sym_7579 b B ⊓ aux_sym_640 z aux_sym_7579)

def sumDef_67 (aux_sym_7579 b : ℕ) (B : ℕ → AuxNs4727 M) : ℝ :=
  ∑ i ∈ finsetDef_414 aux_sym_7579 b, (B i).aux_sym_332 * (2 * (i : ℝ) * b - (b : ℝ) ^ 2)

end AuxNs1889

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def aux_sym_8519 (b : ℕ) (B : ℕ → AuxNs4727 A.M) (v : Fin k) : A.M.Sub (Fin (2 * F.aux_sym_7579)) := polyMatrixISupDef (F.E.g v) F.aux_sym_7579 b B

def auxDef_3948 (b : ℕ) (B : ℕ → AuxNs4727 A.M) : A.M.Sub (Fin (2 * F.aux_sym_7579) × Fin k) := AuxStruct26.Sub.aux_decl_151 (F.aux_sym_8519 b B)

def delta (b : ℕ) (B : ℕ → AuxNs4727 A.M) (v : Fin k) : ℝ := matrixDef_188 (F.E.g v) F.aux_sym_7579 b B (F.E.z v)

def auxDef_12490 (ℓ : Nat.Primes) (v : Fin k) : ℝ := 2 * (2 * F.aux_sym_7579 : ℕ) * padicValInt ℓ (F.aux_sym_8326 v)

def matrixDef_120 (b e : ℕ) : Matrix (Fin b × Fin k) (Fin e) ℤ :=
  Matrix.of fun aux_sym_10603 n => ((n : ℕ).choose (aux_sym_10603.1 : ℕ) : ℤ) * F.node aux_sym_10603.2 ^ ((n : ℕ) - aux_sym_10603.1)

end AuxNs5834

end aux_sym_10207.aux_sym_4778
