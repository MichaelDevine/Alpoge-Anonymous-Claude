import Proofs.WittSubspace.FixedDegreeMatrixStruct24

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open Arithmetic2.One (lead mvpolyPolyMvpolyDef)
open AbcStatement (ht)
open Fintype (card)

structure WittSubspaceFactorsNs (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → WittSubspaceNs8 (Fin s ⊕ Fin r)

structure WittSubspaceStruct172 (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → WittSubspaceNs8 (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : WittSubspaceNs8 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace WittSubspaceFactorsNs
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : WittSubspaceFactorsNs F s r)

def tensorLiouvilleDef_6 : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def logDef_26 : ℝ := Real.log d.tensorLiouvilleDef_6

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.logDef_26⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.logDef_26⌉₊

def defect (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    defect (j + 1) + (2 * defect (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def IsWittSubspaceLtPred22 (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def IsWittSubspaceLtPred52 (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def power_2 (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.defect j + 3) * d.IsWittSubspaceLtPred22 j -
      d.T * d.IsWittSubspaceLtPred22 j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.defect j * d.IsWittSubspaceLtPred52 j -
      d.defect (j - 1) * d.IsWittSubspaceLtPred52 j

end WittSubspaceFactorsNs

namespace WittSubspaceFactorsNs
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : WittSubspaceFactorsNs F s r) {φ : Type}

def matrixDef_10 (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def computableDef_40 (b : Bool) : F := if b then ((d.tensorLiouvilleDef_6 : ℕ) : F)⁻¹ else 1

def matrixDef_386 (ch : WittSubspaceStruct172 s r φ) (κ : WittSubspaceNs8 (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  finPlaceMatrixDef_2 κ (d.u κ.real) * d.matrixDef_10 (ch.π j) j *
    Matrix.diagonal fun k => d.computableDef_40 κ.real ^ d.size j k
end WittSubspaceFactorsNs

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def PolynomialRingsNs46 (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def MatrixCardStruct (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => PolynomialRingsNs46 M τ p.1 p.2 else (M, 1)

def matrixDef_434 {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace WittSubspaceFactorsNs
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : WittSubspaceFactorsNs F s r) {φ : Type}

def matrixDef_744 (ch : WittSubspaceStruct172 s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  MatrixCardStruct (d.matrixDef_386 ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def sum_exists_of_abs_lem (ch : WittSubspaceStruct172 s r φ) : WittSubspaceNs422 s r φ :=
  ⟨d.first, ch.π, d.size, d.defect, d.power_2, ch.shape, ch.l₁⟩

def mvpolyPolyCoeffDef (ch : WittSubspaceStruct172 s r φ) (e : ℕ) : CoreArithmeticNs64 s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.computableDef_40
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.matrixDef_744 ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.matrixDef_744 ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.matrixDef_744 ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_744 ch f j).2 i i) ^
          (d.T - 2 * d.defect j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).artin_galois_exists_lem_16 d.D d.W *
          d.computableDef_40 (ch.shape f).real ^ d.power_2 j)

def finPlaceInfPlaceDef (ch : WittSubspaceStruct172 s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.inf_place_fld_8 w) fun j => matrixDef_434 w.1 (d.matrixDef_386 ch (d.inf_place_fld_8 w) j)

def finPlaceDef_4 (ch : WittSubspaceStruct172 s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => matrixDef_434 w.1 (d.matrixDef_386 ch (d.κ₁ w) j)
end WittSubspaceFactorsNs
end Arithmetic2.FixedDegree
