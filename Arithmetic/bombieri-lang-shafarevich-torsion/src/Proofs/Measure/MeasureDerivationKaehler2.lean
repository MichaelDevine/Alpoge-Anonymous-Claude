module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs256

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

variable (B) in
def aux_sym_7565 (y : ι → K) (c : ι) : Subalgebra B K := Algebra.adjoin B (Set.range fun a => y a / y c)

variable (B) in
def aux_sym_2433 (y : ι → K) (m : ℕ) : Submodule B K := Submodule.span B (Set.range y) ^ m

variable (B) in
def mvpolyAevalDef_39 (y : ι → K) : Prop :=
  ∀ G : MvPolynomial ι B, aeval y G = 0 → ∀ m, aeval y (homogeneousComponent m G) = 0

variable (B) in
def idealDef_75 (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ b ∈ aux_sym_2433 B y m, (∀ c, b / y c ^ m ∈ I • (aux_sym_7565 B y c).toSubmodule) → b ∈ I • aux_sym_2433 B y m

variable (B) in
def idealDef_79 (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ t : ι → K, (∀ c, t c ∈ aux_sym_7565 B y c) →
    (∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (aux_sym_7565 B y c ⊔ aux_sym_7565 B y c').toSubmodule) →
      ∃ b ∈ aux_sym_2433 B y m, ∀ c, b / y c ^ m - t c ∈ I • (aux_sym_7565 B y c).toSubmodule

variable (B ν g) in
structure AuxNs1344 (y : ι → K) where
  deriv : Fin g → Derivation B K K
  fld_1612 : ν → Fin g → K
  volume : K
  minor : (Fin g → ν) → B
  alg_hom_fld_9 : ∀ E, algebraMap B K (minor E) = volume * (Matrix.of fun i j => fld_1612 (E i) j).det
  aux_sym_2128 : Ideal.span (Set.range minor) = ⊤
  wronskian : ∀ a b, (fun j => y b * deriv j (y a) - y a * deriv j (y b)) ∈
    Submodule.span B {v | ∃ w ∈ aux_sym_2433 B y 2, ∃ e, v = w • fld_1612 e}
  gradient : ∀ c e, y c ^ 4 • fld_1612 e ∈
    Submodule.span B {v | ∃ w ∈ aux_sym_2433 B y 2, ∃ a b, v = w • fun j => y b * deriv j (y a) - y a * deriv j (y b)}

namespace AuxNs1344

variable {y : ι → K} (P : AuxNs1344 B ν g y)

def aux_sym_9082 (E : Fin g → ν) (i j : Fin g) : K :=
  P.volume * ((Matrix.of fun i j => P.fld_1612 (E i) j).updateRow i (Pi.single j 1)).det

def field (E : Fin g → ν) (i : Fin g) : Derivation B K K := ∑ j, P.aux_sym_9082 E i j • P.deriv j

def aux_sym_343 (c : ι) (I : Fin g → ι) : K := P.volume * (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det

def kaehlerDerivSumDef (c : ι) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → aux_sym_7565 B y c), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (aux_sym_7565 B y c) (v i) = 0

end AuxNs1344

end aux_sym_5167.AuxNs256
