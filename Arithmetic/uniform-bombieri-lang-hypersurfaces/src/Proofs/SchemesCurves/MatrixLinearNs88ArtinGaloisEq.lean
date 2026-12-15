module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

noncomputable section

namespace Arithmetic2.MatrixLinearNs88

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

variable (B) in
def artin_galois_eq_lem_7100 (y : ι → K) (c : ι) : Subalgebra B K := Algebra.adjoin B (Set.range fun a => y a / y c)

variable (B) in
def abs_exists_lem_108 (y : ι → K) (m : ℕ) : Submodule B K := Submodule.span B (Set.range y) ^ m

variable (B) in
def IsMvpolyPolyIdealEqZeroPred10 (y : ι → K) : Prop :=
  ∀ G : MvPolynomial ι B, aeval y G = 0 → ∀ m, aeval y (homogeneousComponent m G) = 0

variable (B) in
def IsIdealSubmoduleIdealMemPred (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ b ∈ abs_exists_lem_108 B y m, (∀ c, b / y c ^ m ∈ I • (artin_galois_eq_lem_7100 B y c).toSubmodule) → b ∈ I • abs_exists_lem_108 B y m

variable (B) in
def IsSubmoduleIdealExistsPred (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ t : ι → K, (∀ c, t c ∈ artin_galois_eq_lem_7100 B y c) →
    (∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c').toSubmodule) →
      ∃ b ∈ abs_exists_lem_108 B y m, ∀ c, b / y c ^ m - t c ∈ I • (artin_galois_eq_lem_7100 B y c).toSubmodule

variable (B ν g) in
structure SchemesCurvesNs168 (y : ι → K) where
  deriv : Fin g → Derivation B K K
  val_fld_3646 : ν → Fin g → K
  volume : K
  minor : (Fin g → ν) → B
  matrix_det_eq_fld : ∀ E, algebraMap B K (minor E) = volume * (Matrix.of fun i j => val_fld_3646 (E i) j).det
  ideal_eq_fld : Ideal.span (Set.range minor) = ⊤
  wronskian : ∀ a b, (fun j => y b * deriv j (y a) - y a * deriv j (y b)) ∈
    Submodule.span B {v | ∃ w ∈ abs_exists_lem_108 B y 2, ∃ e, v = w • val_fld_3646 e}
  gradient : ∀ c e, y c ^ 4 • val_fld_3646 e ∈
    Submodule.span B {v | ∃ w ∈ abs_exists_lem_108 B y 2, ∃ a b, v = w • fun j => y b * deriv j (y a) - y a * deriv j (y b)}

namespace SchemesCurvesNs168

variable {y : ι → K} (P : SchemesCurvesNs168 B ν g y)

def mvpolyPolyMvpolyDef_354 (E : Fin g → ν) (i j : Fin g) : K :=
  P.volume * ((Matrix.of fun i j => P.val_fld_3646 (E i) j).updateRow i (Pi.single j 1)).det

def field (E : Fin g → ν) (i : Fin g) : Derivation B K K := ∑ j, P.mvpolyPolyMvpolyDef_354 E i j • P.deriv j

def matrixDetDerivDef (c : ι) (I : Fin g → ι) : K := P.volume * (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det

def IsDerivSumEqZeroPred (c : ι) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → artin_galois_eq_lem_7100 B y c), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (artin_galois_eq_lem_7100 B y c) (v i) = 0

end SchemesCurvesNs168

end Arithmetic2.MatrixLinearNs88
