module

public import Proofs.Polynomial.PolyMatrixFinset15

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs2875

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

def matrixDef_289 (c : ℤ) (b e : ℕ) : Matrix (Fin b) (Fin e) ℤ :=
  Matrix.of fun j n => ((n : ℕ).choose (j : ℕ) : ℤ) * c ^ ((n : ℕ) - j)

def low (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if p.2 < m then 1 else 0

def matrixDef_59 (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix ι (ι × Fin k) ℤ :=
  aux_sym_10991 ℤ fun j : ι => (j, m)

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def polyFinsetProdDef_13 (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ b

def polyFinsetProdDef_12 (b i : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ (if w < m then i - b else i)

def aux_sym_4709 (i : ℕ) (v : Fin k) : ℤ[X] := ((F.polyFinsetProdDef_3 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i

def auxDef_12528 (ℓ : Nat.Primes) (𝔟 : AuxNs4727 A.M) (b : ℕ) (v : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  A.aux_sym_2528 ℓ (𝔟.aux_sym_3864 (F.E.g v) b)

def auxDef_14229 (ℓ : Nat.Primes) (𝔟 : AuxNs4727 A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  AuxStruct26.Sub.aux_decl_151 fun v => (auxDef_12528 F ℓ 𝔟 b v).map (polyMatrixCoeffDef_3 (aux_sym_4709 F i v) b b)

def auxDef_1100 (ℓ : Nat.Primes) (𝔟 : AuxNs4727 A.M) (b e : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  (A.aux_sym_2528 ℓ (𝔟.b e)).map (F.matrixDef_120 b e)

def auxDef_11742 (ℓ : Nat.Primes) (𝔟 : AuxNs4727 A.M) (b e : ℕ) (m : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  (A.aux_sym_2528 ℓ (𝔟.b e)).map (matrixDef_289 (F.node m) b e)

end aux_sym_10207.aux_sym_4778.AuxNs2875
