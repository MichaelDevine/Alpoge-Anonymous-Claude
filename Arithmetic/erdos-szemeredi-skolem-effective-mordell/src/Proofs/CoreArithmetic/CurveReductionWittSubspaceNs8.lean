module
public import Proofs.CoreArithmetic.CurveReductionPolynomialRingsEq
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

structure WittSubspaceNs8 : Type 1 where
  g : ℕ
  two_le : 2 ≤ g
  Γ : Type
  [val_fld_4558 : Fintype Γ]
  base : Fin 2 → Γ
  CoreArithmeticStepNs2 : Type
  [val_fld_4498 : Fintype CoreArithmeticStepNs2]
  wt : CoreArithmeticStepNs2 → ℕ
  matrix_linear_lt_lem_62 : ∀ s, 0 < wt s
  s : Γ → Fin 3 → CoreArithmeticStepNs2
  prop_fld_1860 : ∀ c j, wt (s c j) = 4
  inf : Fin 2 → CoreArithmeticStepNs2
  prop_fld_1358 : ∀ j, wt (inf j) = 40

attribute [instance] WittSubspaceNs8.val_fld_4558 WittSubspaceNs8.val_fld_4498

namespace WittSubspaceNs8

variable (σ : WittSubspaceNs8)

def coreArithmeticDef_362 : ℕ := 8 * σ.g - 8

abbrev polynomial_rings_eq_lem_6236 : σ.Γ := σ.base 0

section CoreArithmeticNs648

variable {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y])

def coreArithmeticDef_1896 (c : σ.Γ) (d : ℕ) (q : R[X][Y]) : R[X][Y] :=
  coeffNatDegSumDef_20 d q (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))

def derivDef_90 (c : σ.Γ) : R[X][Y] :=
  σ.coreArithmeticDef_1896 N c (σ.coreArithmeticDef_362 - 1) (derivative (G c))

def coreArithmeticDef_2314 (c : σ.Γ) : R[X][Y] :=
  polynomial_rings_eq_lem_1032 (G σ.polynomial_rings_eq_lem_6236) (N (σ.s c 0)) (N (σ.s c 1))

def PolynomialRingsNs66 (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) : Prop :=
  G σ.polynomial_rings_eq_lem_6236 ∣ u * (N (σ.s c 0) ^ (σ.coreArithmeticDef_362 + 2) * σ.derivDef_90 G N c ^ σ.coreArithmeticDef_362) ^ k -
    σ.coreArithmeticDef_1896 N c (k * σ.coreArithmeticDef_362 ^ 2) u' *
      (σ.coreArithmeticDef_2314 G N c * derivative (G σ.polynomial_rings_eq_lem_6236) ^ (σ.coreArithmeticDef_362 - 1)) ^ k

def IsDerivAbsDvdPred : Prop :=
  G σ.polynomial_rings_eq_lem_6236 ∣ N (σ.s (σ.base 1) 0) ^ 19 - (N (σ.inf 0) * N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ 9 +
    N (σ.inf 1) * (N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ 8 * derivative (G σ.polynomial_rings_eq_lem_6236) ^ (4 * σ.coreArithmeticDef_362)))

end CoreArithmeticNs648

inductive AbsVariant6 : Type
  | eqn (c : σ.Γ) (q : CoreArithmeticStruct2 σ.coreArithmeticDef_362)
  | num (c : σ.Γ) (s : σ.CoreArithmeticStepNs2) (q : CoreArithmeticStruct2 (σ.wt s * σ.coreArithmeticDef_362 ^ 2))
  | unit (c : σ.Γ) (q : CoreArithmeticStruct2 (σ.coreArithmeticDef_362 + 8))
  | cover (b : Fin 2) (j : Fin 3) (b' : Fin 2) (q : CoreArithmeticStruct2 (3 * σ.coreArithmeticDef_362 + 1))
  | irred (c : σ.Γ) (a : Fin (σ.coreArithmeticDef_362 + 1) × Fin (σ.coreArithmeticDef_362 - 1)) (q : CoreArithmeticStruct2 (4 * σ.coreArithmeticDef_362))
  | nonzero (c : σ.Γ) (q : CoreArithmeticStruct2 (4 * σ.coreArithmeticDef_362 ^ 3))

instance : Finite σ.AbsVariant6 := by
  have : ∀ d, Finite (CoreArithmeticStruct2 d) := fun _ => inferInstance
  have : Finite σ.Γ := inferInstance
  have : Finite σ.CoreArithmeticStepNs2 := inferInstance
  have : ∀ n, Finite (Fin n) := inferInstance
  refine @Finite.of_equiv _ _ ?_ (proxy_equiv% σ.AbsVariant6)
  infer_instance

variable {σ} {R : Type} [CommRing R] (x : σ.AbsVariant6 → R)

def mvpolyPolyDef_636 (c : σ.Γ) : R[X][Y] := polynomial_rings_eq_lem_2550 fun q => x (.eqn c q)

def coreArithmeticDef_472 (c : σ.Γ) (s : σ.CoreArithmeticStepNs2) : R[X][Y] := polynomial_rings_eq_lem_4146 fun q => x (.num c s q)

abbrev coreArithmeticDef_2572 (s : σ.CoreArithmeticStepNs2) : R[X][Y] := coreArithmeticDef_472 x σ.polynomial_rings_eq_lem_6236 s

abbrev mvpolyPolyDef_326 : R[X][Y] := mvpolyPolyDef_636 x σ.polynomial_rings_eq_lem_6236

def coreArithmeticDef_290 (c : σ.Γ) : R[X][Y] := polynomial_rings_eq_lem_4146 fun q => x (.unit c q)

def coreArithmeticDef_1020 (b : Fin 2) (j : Fin 3) (b' : Fin 2) : R[X][Y] := polynomial_rings_eq_lem_4146 fun q => x (.cover b j b' q)

structure Core : Prop where
  irred : ∀ c, CoreArithmeticNs2890 (fun a q => x (.irred c a q)) fun a =>
    polynomial_rings_eq_lem_1032 (mvpolyPolyDef_636 x c) (derivative (mvpolyPolyDef_636 x c)) (polynomial_rings_prop_lem_984 R σ.coreArithmeticDef_362 a) %ₘ mvpolyPolyDef_636 x c
  unit : ∀ c, mvpolyPolyDef_636 x c ∣
    coreArithmeticDef_472 x c (σ.s c 0) * coreArithmeticDef_290 x c - derivative (mvpolyPolyDef_636 x c) ^ (4 * σ.coreArithmeticDef_362 + 1)
  nonzero : ∀ c, CoreArithmeticNs2890 (fun (_ : Unit) q => x (.nonzero c q)) fun _ =>
    (coreArithmeticDef_2572 x (σ.s c 0) * σ.derivDef_90 (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) %ₘ mvpolyPolyDef_326 x
  val_fld_3562 : mvpolyPolyDef_326 x ∣ coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 1) - C X * coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0)
  zmodDef_402 : mvpolyPolyDef_326 x ∣ coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 2) - Y * coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0)
  eqn : ∀ c, mvpolyPolyDef_326 x ∣ σ.coreArithmeticDef_1896 (coreArithmeticDef_2572 x) c σ.coreArithmeticDef_362 (mvpolyPolyDef_636 x c)
  transition : ∀ c s, σ.PolynomialRingsNs66 (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c (σ.wt s) (coreArithmeticDef_2572 x s) (coreArithmeticDef_472 x c s)
  cover : ∀ b j, mvpolyPolyDef_326 x ∣ coreArithmeticDef_2572 x (σ.s (σ.base b) j) ^ (4 * σ.coreArithmeticDef_362 + 1) -
    ∑ b', σ.coreArithmeticDef_1896 (coreArithmeticDef_2572 x) (σ.base b') (3 * σ.coreArithmeticDef_362 + 1) (coreArithmeticDef_1020 x b j b') *
      (coreArithmeticDef_2572 x (σ.s (σ.base b') 0) * σ.derivDef_90 (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b'))
  inf : σ.IsDerivAbsDvdPred (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x)

def PolynomialRingsNs88 {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.CoreArithmeticStepNs2) (L : α → CoreArithmeticStruct2 d → R) : Prop :=
  CoreArithmeticNs2890 L fun a => coreArithmeticDef_2572 x (f a) %ₘ mvpolyPolyDef_326 x

end WittSubspaceNs8

structure CoreArithmeticNs2576 (σ : WittSubspaceNs8) : Type where
  r : ℕ
  d : ℕ
  d_pos : 0 < d
  m : ℕ
  M : ℕ
  eta : σ.CoreArithmeticStepNs2
  prop_fld_1804 : σ.wt eta + 1 = 4 * m
  top : Fin r → Fin (σ.coreArithmeticDef_362 * d) → σ.CoreArithmeticStepNs2
  bot : Fin r → Fin (σ.coreArithmeticDef_362 * d) → σ.CoreArithmeticStepNs2
  submodule_eq_zero_of_abs_lem : ∀ i e, σ.wt (bot i e) = σ.wt (top i e) + (e.val + 1) * σ.wt eta
  val_fld_4172 : Fin r → σ.CoreArithmeticStepNs2
  prop_fld_124 : ∀ i, σ.wt (val_fld_4172 i) = 4 * M
  val_fld_888 : Fin r → Fin (σ.coreArithmeticDef_362 * d) → σ.CoreArithmeticStepNs2
  prop_fld_14 : ∀ i e, σ.wt (val_fld_888 i e) + σ.wt (top i e) + σ.wt (bot i e) = 4 * M

namespace CoreArithmeticNs2576

variable {σ : WittSubspaceNs8} (β : CoreArithmeticNs2576 σ)

inductive CoeffAbsVariant : Type
  | coeff (j : Fin β.d)
  | value (i : Fin β.r)
  | inverse (i j : Fin β.r)

instance : Finite β.CoeffAbsVariant := Finite.of_equiv _ (proxy_equiv% β.CoeffAbsVariant)

variable {R : Type} [CommRing R]

structure ArtinGaloisHelpersNs (G : R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y]) (π : R[X]) (a : Fin β.r → R) : Prop where
  eta : G ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ β.m -
    N β.eta * (C (derivative π) * derivative G ^ σ.coreArithmeticDef_362)
  factor : ∀ i e, G ∣ C (π - C (a i)) * N (β.bot i e) - N (β.top i e) * N β.eta ^ (e.val + 1)
  artin_galois_eq_lem_1140 : ∀ i, G ∣ N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ β.M -
    (C (π - C (a i)) * N (β.val_fld_4172 i) + ∑ e, N (β.val_fld_888 i e) * (N (β.top i e) * N (β.bot i e)))

variable {β} (y : β.CoeffAbsVariant → R)

def coeffSumDef_10 : R[X] := X ^ β.d + ∑ j : Fin β.d, monomial j.val (y (.coeff j))

def coreArithmeticDef_1636 (i : Fin β.r) : R := y (.value i)

structure MatrixLinearNs118 (x : σ.AbsVariant6 → R) : Prop where
  identities : β.ArtinGaloisHelpersNs (WittSubspaceNs8.mvpolyPolyDef_326 x) (WittSubspaceNs8.coreArithmeticDef_2572 x) (coeffSumDef_10 y) (coreArithmeticDef_1636 y)
  inverse : ∀ i j, i ≠ j → (coreArithmeticDef_1636 y i - coreArithmeticDef_1636 y j) * y (.inverse i j) = 1

end CoreArithmeticNs2576

end Arithmetic2.CurveReduction
