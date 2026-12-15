module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs1328
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs2110
public import Proofs.CoreArithmetic.CurveReductionWittSubspaceNs8

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

abbrev CoreArithmeticNs88 (g : ℕ) : Type := {k : ℕ // k ∈ Finset.Icc 4 (8 * (8 * g - 8) + 2)}

abbrev coreArithmeticDef_1262 (g k : ℕ) : ℕ := (2 * k - 1) * (g - 1)

abbrev CoreArithmeticStruct508 (g : ℕ) : Type := Σ k : CoreArithmeticNs88 g, Fin (coreArithmeticDef_1262 g k.1)

abbrev CoreArithmeticStruct444 (g : ℕ) : Type := CoreArithmeticStruct508 g ⊕ Bool

structure ArtinGaloisNs502 : Type 1 where
  σ : WittSubspaceNs8
  β : CoreArithmeticNs2576 σ
  basis : CoreArithmeticStruct508 σ.g → σ.CoreArithmeticStepNs2
  prop_fld_62 : ∀ i, σ.wt (basis i) = i.1.1

namespace ArtinGaloisNs502

variable (s : ArtinGaloisNs502)

abbrev CoreArithmeticStruct60 : Type := s.σ.Γ ⊕ CoreArithmeticStruct4 (Fin s.β.r)

abbrev coreArithmeticDef_822 : ℕ := s.σ.coreArithmeticDef_362 * s.β.d + 1

def coreArithmeticDef_2152 : s.CoreArithmeticStruct60 → s.σ.Γ := Sum.elim id fun _ => s.σ.polynomial_rings_eq_lem_6236

def coreArithmeticDef_238 : s.CoreArithmeticStruct60 → ℕ := Sum.elim (fun _ => 1) fun _ => s.β.d

def coreArithmeticDef_1188 : CoreArithmeticStruct444 s.σ.g → ℕ := Sum.elim (fun i => i.1.1) fun _ => 0

end ArtinGaloisNs502

structure CoreArithmeticNs1012 (s : ArtinGaloisNs502) (R : Type) [CommRing R] where
  core : s.σ.AbsVariant6 → R
  branch : s.β.CoeffAbsVariant → R
  left : ∀ k : CoreArithmeticNs88 s.σ.g, Fin (coreArithmeticDef_1262 s.σ.g k.1) → CoreArithmeticStruct2 (k.1 * s.σ.coreArithmeticDef_362 ^ 2) → R
  U : R
  prop_fld_1488 : R
  q : R
  abs_eq_lem_636 : R
  mvpolyPolyMvpolyDef_354 : s.CoreArithmeticStruct60 → R[X][Y]
  denom : s.CoreArithmeticStruct60 → R[X]
  prop_fld_1540 : s.CoreArithmeticStruct60 → R[X]
  prop_fld_352 : s.CoreArithmeticStruct60 → ℕ

namespace CoreArithmeticNs1012

variable {s : ArtinGaloisNs502} {R S : Type} [CommRing R] [CommRing S] (b : CoreArithmeticNs1012 s R)

def schemesCurvesDef_528 (f : R →+* S) : CoreArithmeticNs1012 s S where
  core l := f (b.core l)
  branch l := f (b.branch l)
  left k a c := f (b.left k a c)
  U := f b.U
  prop_fld_1488 := f b.prop_fld_1488
  q := f b.q
  abs_eq_lem_636 := f b.abs_eq_lem_636
  mvpolyPolyMvpolyDef_354 η := (b.mvpolyPolyMvpolyDef_354 η).map (mapRingHom f)
  denom η := (b.denom η).map f
  prop_fld_1540 η := (b.prop_fld_1540 η).map f
  prop_fld_352 := b.prop_fld_352

abbrev mvpolyPolyDef_636 (c : s.σ.Γ) : R[X][Y] := WittSubspaceNs8.mvpolyPolyDef_636 b.core c

abbrev coreArithmeticDef_472 (c : s.σ.Γ) (t : s.σ.CoreArithmeticStepNs2) : R[X][Y] := WittSubspaceNs8.coreArithmeticDef_472 b.core c t

abbrev value_2 (i : Fin s.β.r) : R := CoreArithmeticNs2576.coreArithmeticDef_1636 b.branch i

def artin_galois_eq_lem_56 (q : CoreArithmeticNs2110 (Fin s.β.r)) : R := (b.value_2 q.1 - b.value_2 q.2.1) * b.branch (.inverse q.2.2.1 q.2.2.2)

def coreArithmeticDef_1302 : s.CoreArithmeticStruct60 → R[X] := Sum.elim (fun _ => X) fun _ => CoreArithmeticNs2576.coeffSumDef_10 b.branch

def polynomial_rings_prop_lem_22 : s.CoreArithmeticStruct60 → R := Sum.elim (fun _ => 0) fun v => b.value_2 v.1.2.1

def finrankExpDef : s.CoreArithmeticStruct60 → R := Sum.elim (fun _ => 1) fun v => b.value_2 v.1.2.2 - b.value_2 v.1.2.1

def coreArithmeticDef_2306 : s.CoreArithmeticStruct60 → R := Sum.elim (fun _ => 1) fun v => b.branch (.inverse v.1.2.2 v.1.2.1)

def mvpolyPolyDef_630 (η : s.CoreArithmeticStruct60) : R[X] := C (b.coreArithmeticDef_2306 η) * (b.coreArithmeticDef_1302 η - C (b.polynomial_rings_prop_lem_22 η))

def derivAbsDef_16 : s.CoreArithmeticStruct60 → R[X][Y]
  | .inl c => derivative (b.mvpolyPolyDef_636 c) ^ s.σ.coreArithmeticDef_362
  | .inr v => C ((coreArithmeticDef_1456 b.artin_galois_eq_lem_56 v).comp (b.mvpolyPolyDef_630 (.inr v)))

def matrixDef_10 (sc : CoreArithmeticStruct444 s.σ.g → R) (η : s.CoreArithmeticStruct60) : ArtinGaloisNs1328 (CoreArithmeticStruct444 s.σ.g) R where
  G := b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)
  π := b.coreArithmeticDef_1302 η
  b := b.polynomial_rings_prop_lem_22 η
  ρ := b.finrankExpDef η
  val_fld_4166 := b.coreArithmeticDef_2306 η
  D := b.denom η
  num c := C (C (sc c)) * match c with
    | .inl i => b.coreArithmeticDef_472 (s.coreArithmeticDef_2152 η) (s.basis i) * b.mvpolyPolyMvpolyDef_354 η ^ i.1.1
    | .inr true => b.derivAbsDef_16 η
    | .inr false => Y
  wt := s.coreArithmeticDef_1188

structure ArtinGaloisNs2492 : Prop where
  core : WittSubspaceNs8.Core b.core
  branch : CoreArithmeticNs2576.MatrixLinearNs118 b.branch b.core
  independent : ∀ k, WittSubspaceNs8.PolynomialRingsNs88 b.core (fun a => s.basis ⟨k, a⟩) (b.left k)
  prop_fld_1530 : b.U * b.prop_fld_1488 = 1
  prop_fld_1588 : b.q * b.abs_eq_lem_636 = 1
  nonzero : ∀ η, CoreArithmeticNs3932 (b.prop_fld_352 η) (b.prop_fld_1540 η) (b.denom η)
  mvpolyPolyMvpolyDef_354 : ∀ η, b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η) ∣
    b.mvpolyPolyMvpolyDef_354 η * (derivative (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ^ s.σ.coreArithmeticDef_362 * C (derivative (b.coreArithmeticDef_1302 η))) -
      C (C (b.finrankExpDef η)) * b.derivAbsDef_16 η * C ((b.denom η).comp (b.mvpolyPolyDef_630 η))

end CoreArithmeticNs1012

structure CoreArithmeticStruct222 (s : ArtinGaloisNs502) (φ : Type) where
  lines : φ → Set s.CoreArithmeticStruct60
  ε : φ → ℕ
  card_le_lem_534 : ∀ f, ε f ≤ 1
  A : ℕ

structure CoreArithmeticNs3828 (s : ArtinGaloisNs502) (φ : Type) (R : Type) [CommRing R] where
  scale : φ → CoreArithmeticStruct444 s.σ.g → R
  table : φ → s.CoreArithmeticStruct60 → CoreArithmeticNs704 (CoreArithmeticStruct444 s.σ.g) s.coreArithmeticDef_822 R

namespace CoreArithmeticNs3828

variable {s : ArtinGaloisNs502} {φ R S : Type} [CommRing R] [CommRing S] (t : CoreArithmeticNs3828 s φ R)

def schemesCurvesDef_528 (f : R →+* S) : CoreArithmeticNs3828 s φ S where
  scale c i := f (t.scale c i)
  table c η := (t.table c η).schemesCurvesDef_528 f

def ArtinGaloisNs2492 (c : CoreArithmeticStruct222 s φ) (b : CoreArithmeticNs1012 s R) : Prop :=
  ∀ f, ∀ η ∈ c.lines f, (t.table f η).CoreArithmeticNs294 (b.matrixDef_10 (t.scale f) η) s.σ.coreArithmeticDef_362 (s.coreArithmeticDef_238 η)

def core_arithmetic_le_lem_12 (c : CoreArithmeticStruct222 s φ) (b : CoreArithmeticNs1012 s R) (f : φ) : Set R :=
  insert (b.abs_eq_lem_636 ^ c.ε f) (⋃ η ∈ c.lines f, (t.table f η).coeffDef_2)

end CoreArithmeticNs3828

end Arithmetic2.CurveReduction
