module
public import Proofs.Measure.MeasurePolyPrimeLt
public import Proofs.Measure.MeasurePolyMatrix16

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

abbrev aux_sym_87 (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
def mvpolyMatrixCoeffDef_2 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (aux_sym_87 n) (aux_sym_87 n) K := fun m m' =>
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
def matrixDef_254 (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (aux_sym_87 n) :=
  (aux_sym_3244 fun m : aux_sym_87 n => z.step (R - m.1 0)).map (mvpolyMatrixCoeffDef_2 g n)
def aux_decl_680 (x : M.F) (c : ℝ) : ℝ := c * M.aux_sym_127 - x.aux_sym_181
def aux_decl_620 (x : M.F) (c : ℝ) : ℝ := (aux_sym_2804 x ^ 2 - (2 * c - 1) * x.aux_sym_181 + c * (c - 1) * M.aux_sym_127) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
def zmodDef_184 (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s => !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
def zmodFinsetDef_31 (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (aux_sym_138 p)
def zmodDef_95 (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v => y (Function.invFun (aux_sym_138 p) v)
variable {p}
def zmodDef_238 (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  zmodDef_95 p fun t => t.elim z₀ (z j)
def zmodDef_60 (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  zmodDef_95 p fun t => t.elim (z OnePoint.infty b) fun s => z s (a + s * b)

variable (p) in
structure AuxNs1909 (M : aux_sym_3844.{0} K) where
  c : AuxNs66 M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, AuxNs2652 (z j a) c.R
namespace AuxNs1909
variable (P : AuxNs1909 p M)
def E (n : ℕ) : M.Sub (aux_sym_87 n) := matrixDef_254 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, matrixDef_254 (zmodDef_184 p j a) (P.z j a) P.c.R n
variable [Infinite K]
def aux_sym_477 (j : OnePoint (ZMod p)) : M.F := aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_238 P.c.z P.z j) P.c.R OnePoint.infty
def aux_sym_5603 (a b : ZMod p) : M.F := aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_60 P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_238 P.c.z P.z j) P.c.R).aux_sym_228.auxDef_6872
  (aux_sym_439 OnePoint.infty) (by rw [det_eq_lem_43]; exact one_ne_zero) P.c
def aux_sym_318 : M.F := aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end AuxNs1909
end aux_sym_4249.aux_sym_1256
