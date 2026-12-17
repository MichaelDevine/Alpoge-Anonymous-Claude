module
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureZmodPrimeNonempty12
public import Proofs.Measure.MeasureIntegrableIntegralDefs14
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasurableMeasureIntegrable176
public import Proofs.ZMod.ZmodPrimeNnrealDefs5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def auxDef_5356 : Prop :=
  (∀ p : ℕ, aux_sym_4249.AuxNs4096.aux_decl_165 p = Set.Ioo 1 (p : ℝ)) ∧
    ∀ (p : ℕ) (η l : ℝ), aux_sym_4249.aux_sym_1256.aux_sym_5591 p η l ↔
      7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 1 ≤ aux_sym_4249.aux_sym_1256.lo η l ∧ aux_sym_4249.aux_sym_1256.aux_sym_231 η l ≤ p

def AuxNs943 (A : aux_sym_279) : Prop :=
  ∀ (P : Nat.Primes) (y z : A.M.F), (Set.range z.step).Finite → (∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) →
    (A.pl P).b y ((A.pl P).aux_sym_344 z) ≤ aux_sym_6129 (A.auxDef_6224 P y).aux_sym_2728 (A.auxDef_6224 P z).aux_sym_2728

def auxDef_3585 (A : aux_sym_279) : Prop :=
  ∀ (ℓ : Nat.Primes), ∀ U ∈ A.aux_decl_72, ∀ U' ∈ A.aux_decl_72, A.aux_sym_2528 ℓ (U ⊔ U') = A.aux_sym_2528 ℓ U ⊔ A.aux_sym_2528 ℓ U'

def aux_sym_23 (p : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (aux_sym_4249.AuxNs4096.aux_decl_165 p).indicator γ

def AuxNs5949 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, Measurable (a m)) ∧ (∃ B : ℝ≥0, ∀ m μ, a m μ ≤ B) ∧ (∀ m μ, a (m + 1) μ ≤ a m μ) ∧
    ∀ m, n ≤ m → a m = 0

def aux_sym_55 (j : ℕ) (I : Set ℝ) : ℕ → ℝ → ℝ≥0 := fun m => if m < j then I.indicator 1 else 0

def zmodPrimeNnrealDef_6 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (E : aux_sym_1797 → ZMod (p ^ n)) : W.M.F :=
  aux_sym_4518 (Finset.range n) fun m => S.G (aux_sym_23 p (a m - a (m + 1))) n (m + 1) E

def aux_decl_32 (Q : ℕ) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := ∑' i : ℤ, γ (μ * (Q : ℝ) ^ i)

def AuxNs2068 {m : ℕ} [NeZero m] (τ : ℝ) (E : aux_sym_1797 → ZMod m) (V : aux_sym_1797 → ℤ) : Prop :=
  AuxNs2909 E ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m V ω) ≤ τ

def primeFinsetDef_14 (x : ℝ) : Finset Nat.Primes := (Finset.range (⌊x⌋₊ + 1)).subtype Nat.Prime

def finsetDef_75 (x y : ℝ) : Finset Nat.Primes := (primeFinsetDef_14 y).filter fun P => x ≤ (P : ℝ)

open Classical in
def AuxNs6862 (x y ε : ℝ) (Q : Nat.Primes → Prop) : Prop :=
  ∑ P ∈ (finsetDef_75 x y).filter (fun P => ¬ Q P), Real.log P ≤ ε * ∑ P ∈ finsetDef_75 x y, Real.log P

def aux_sym_8013 (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m => if m = 0 then γ else 0

structure AuxNs26 where
  S : Finset Nat.Primes
  w : Nat.Primes → ℝ
  Λ : ℝ
  fld_258 : 0 < Λ
  aux_sym_9979 : ∀ P ∈ S, 7 ≤ (P : ℕ)
  nonneg : ∀ P, 0 ≤ w P
  supp : ∀ P ∉ S, w P = 0
  aux_sym_7409 : ∑ P ∈ S, w P = 1
  aux_sym_8096 : ∀ P ∈ S, w P ≤ Real.log P / Λ

namespace AuxNs26

def AuxNs381 (ω : AuxNs26) (lo hi : ℝ) : Prop := ∀ P ∈ ω.S, lo ≤ (P : ℝ) ∧ (P : ℝ) ≤ hi

def AuxNs397 (ω : AuxNs26) (Y : ℕ) (ζ : ℝ) : Prop := ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + ζ)

open Classical in
def AuxNs6603 (ω : AuxNs26) (ε : ℝ) (Q : Nat.Primes → Prop) : Prop := ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε

end AuxNs26

structure AuxNs1686 where
  A : aux_sym_279
  d : AuxNs273 A
  aux_sym_8186 : d.aux_decl_646 2000
  exact : auxDef_3585 A
  aux_sym_545 : auxDef_5356
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, AuxNs413 (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → aux_sym_4249.AuxNs4096.aux_sym_10109 (digits P)

namespace AuxNs1686
variable (w : AuxNs1686)

def aux_decl_194 (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  if h : 7 ≤ (P : ℕ) then (w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P h) n a E) else 0

def aux_sym_2265 (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : aux_sym_1797 → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).aux_decl_62 ((w.digits P).aux_sym_2265 (aux_sym_23 P γ) e)

def aux_sym_49 (x : w.A.M.F) (R B e : ℝ) : Prop := ∃ y, IsRat w.d y R B ∧ dist y x ≤ e

def AuxNs5963 (ω : AuxNs26) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) {q : ℕ} (X : aux_sym_1797 → ZMod q) (x : w.A.M.F) (e τ ε : ℝ) :
    Prop :=
  ω.AuxNs6603 ε fun P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2068 τ E (aux_sym_1850 X) → dist (w.A.auxDef_6224 P x) (w.aux_decl_194 P n a E) ≤ e

structure AuxStruct96 (ω : AuxNs26) (q : ℕ) [NeZero q] (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (aux_sym_1797 → ZMod q) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, AuxNs2909 X → (Y X).aux_sym_181 = 0
  fix : ∀ X, AuxNs2909 X → aux_sym_34 X (Y X)
  approx : ∀ X, AuxNs2909 X → w.aux_sym_49 (Y X) R B e
  names : ∀ X, AuxNs2909 X → w.AuxNs5963 ω n a X (Y X) e τ ε

end AuxNs1686

end aux_sym_9833
