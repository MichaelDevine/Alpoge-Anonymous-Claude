module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Measure.MeasureIntegralPoly7

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

def aux_sym_3825 (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -c; 0, 1]

structure AuxNs5834 (A : aux_sym_279) (k : ℕ) where
  E : AuxNs3693 A k
  node : Fin k → ℤ
  inj : Function.Injective node
  fld_1395 : ∀ v, E.aux_sym_9587 v = aux_sym_3825 (node v)
  aux_sym_7579 : ℕ
  fld_2981 : 1 ≤ aux_sym_7579
  aux_sym_3438 : ∀ v, E.R v = aux_sym_7579
  two_le : 2 ≤ k

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def aux_sym_283 (a : ℕ) (w : Fin k) : ℤ × ℤ := ((a : ℤ) * F.node w + 1, a)

def u (a : ℕ) (w v : Fin k) : ℤ := (a : ℤ) * (F.node w - F.node v) + 1

def polyFinsetProdDef_3 (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (F.node w))

def polyProdDef_4 : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (F.node w))

def aux_sym_8326 (v : Fin k) : ℤ := (F.polyFinsetProdDef_3 v).eval (F.node v)

def aux_sym_2064 (v : Fin k) : ℝ := Real.log |(F.aux_sym_8326 v : ℝ)|

def logDef_60 (v : Fin k) (ℓ : Nat.Primes) : ℝ := padicValInt ℓ (F.aux_sym_8326 v) * Real.log ℓ

def S : A.M.Sub (Fin (2 * F.aux_sym_7579) × Fin k) := AuxStruct26.Sub.aux_decl_151 fun v => aux_sym_640 (F.E.z v) F.aux_sym_7579

def AuxNs51 : Matrix (Fin (k * (2 * F.aux_sym_7579))) (Fin (2 * F.aux_sym_7579) × Fin k) ℤ :=
  Matrix.of fun n aux_sym_10603 => ((Polynomial.X - Polynomial.C (F.node aux_sym_10603.2)) ^ (aux_sym_10603.1 : ℕ) * F.polyFinsetProdDef_3 aux_sym_10603.2 ^ (2 * F.aux_sym_7579)).coeff n

def aux_sym_10325 : ℝ :=
  (1 - 1 / (k : ℝ)) * ∑ v, aux_sym_6129 (F.E.z v) (F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)) -
    (1 - 1 / (2 * k : ℝ)) * F.E.aux_sym_228.auxDef_7978 F.E.aux_sym_228 + 1 / 2 * ∑ v, aux_sym_2804 (F.E.z v) ^ 2

def aux_sym_9445 (v : Fin k) : A.M.F := (F.E.z v).aux_sym_366 F.aux_sym_7579

end AuxNs5834

end aux_sym_10207.aux_sym_4778
