module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial

variable {ι : Type*} {B : Type*} [CommRing B]

abbrev matrixLinearDef_856 (ι : Type*) (B : Type*) [CommRing B] := AddMonoidAlgebra B (ι → ℤ)

def matrixLinearDef_472 (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def mvpolyPolyDef_992 (ι : Type*) (B : Type*) [CommRing B] : MvPolynomial ι B →+* matrixLinearDef_856 ι B :=
  AddMonoidAlgebra.mapDomainRingHom B (matrixLinearDef_472 ι)

def ConvexMeasureConeNs26 (J : Finset ι) (f : matrixLinearDef_856 ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∀ i ∉ J, 0 ≤ a i

def IsSuppCoeffSumMemPred [Fintype ι] (m : ℤ) (f : matrixLinearDef_856 ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∑ i, a i = m

structure CoreArithmeticNs2174 {κ : Type*} (n : ℕ) (c : Finset ι → κ → matrixLinearDef_856 ι B) : Prop where
  card_eq : ∀ J, c J ≠ 0 → J.card = n
  convex_measure_prop_lem_1182 : ∀ J l, ConvexMeasureConeNs26 J (c J l)

def CoreArithmeticNs2596 [Fintype ι] {κ : Type*} (μ : κ → ℤ)
    (c : Finset ι → κ → matrixLinearDef_856 ι B) : Prop :=
  ∀ J l, IsSuppCoeffSumMemPred (μ l) (c J l)

def IsCardSumLtPred [LinearOrder ι] {M : Type*} [AddCommGroup M] (c : Finset ι → M) (J : Finset ι) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • c (J.erase j)

structure MatrixLinearNs2248 (ι : Type*) (B : Type*) [CommRing B] where
  rank : ℕ → ℕ
  twist : (j : ℕ) → Fin (rank j) → ℤ
  diff : (j : ℕ) → Matrix (Fin (rank j)) (Fin (rank (j + 1))) (MvPolynomial ι B)
  homogeneous : ∀ j k l, diff j k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = twist (j + 1) l - twist j k ∧ (diff j k l).IsHomogeneous n
  diff_mul_diff : ∀ j, diff j * diff (j + 1) = 0

namespace MatrixLinearNs2248

variable (C : MatrixLinearNs2248 ι B)

def matrixLinearDef_1014 (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B) :
    Finset ι → Fin (C.rank j) → matrixLinearDef_856 ι B :=
  fun J => ((C.diff j).map (mvpolyPolyDef_992 ι B)).mulVec (c J)

def mvpolyPolySubmoduleDef (j : ℕ) (m : ℤ) : Fin (C.rank j) → ℤ := fun l => m - C.twist j l

def abs_exists_lem_108 (j : ℕ) (d : ℤ) : Submodule B (Fin (C.rank j) → MvPolynomial ι B) :=
  Submodule.pi Set.univ fun l =>
    if 0 ≤ d - C.twist j l then homogeneousSubmodule ι B (d - C.twist j l).toNat else ⊥

def injDef {B' : Type*} [CommRing B'] (φ : B →+* B') : MatrixLinearNs2248 ι B' where
  rank := C.rank
  twist := C.twist
  diff j := (C.diff j).map (MvPolynomial.map φ)
  homogeneous j k l h := by
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l (fun h0 => h (by simp [h0]))
    exact ⟨n, hn, hh.map φ⟩
  diff_mul_diff j := by
    rw [← Matrix.map_mul, C.diff_mul_diff, Matrix.map_zero _ (map_zero _)]

def IsMatrixLinearExistsPred138 (j : ℕ) (d₀ : ℤ) : Prop :=
  ∀ d, d₀ ≤ d → ∀ v ∈ C.abs_exists_lem_108 (j + 1) d, (C.diff j).mulVec v = 0 →
    ∃ u, (C.diff (j + 1)).mulVec u = v

abbrev IsMatrixLinearIffPred80 (d : ℤ) : Type _ :=
  C.abs_exists_lem_108 0 d ⧸ (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
    (C.abs_exists_lem_108 0 d).subtype

variable [Fintype ι] [LinearOrder ι]

def IsMatrixLinearExistsPred28 (q n : ℕ) (m : ℤ) : Prop :=
  ∀ (c : Finset ι → Fin (C.rank q) → matrixLinearDef_856 ι B)
    (e : Finset ι → Fin (C.rank (q + 1)) → matrixLinearDef_856 ι B),
    CoreArithmeticNs2174 n c → CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef q m) c → CoreArithmeticNs2174 (n + 1) e →
      IsCardSumLtPred c = C.matrixLinearDef_1014 q e →
      ∃ (b : Finset ι → Fin (C.rank q) → matrixLinearDef_856 ι B)
        (f : Finset ι → Fin (C.rank (q + 1)) → matrixLinearDef_856 ι B),
        CoreArithmeticNs2174 (n - 1) b ∧ CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef q m) b ∧
        CoreArithmeticNs2174 n f ∧ CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef (q + 1) m) f ∧
        c = IsCardSumLtPred b + C.matrixLinearDef_1014 q f

end MatrixLinearNs2248

open Classical in
def IsMatrixLinearExistsPred502 (i₀ : ι) (a : ι → ℤ) : ι :=
  if h : ∃ i, 0 ≤ a i then h.choose else i₀

def matrixLinearDef_1210 [Fintype ι] [LinearOrder ι] {κ : Type*} (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → matrixLinearDef_856 ι B) : Finset ι → κ → matrixLinearDef_856 ι B :=
  fun K l => AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset (Finset.univ.biUnion fun i => (c (insert i K) l).coeff.support)
      (fun a => if vertex a ∈ K then 0 else
        (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a)
      (by
        intro a ha
        by_cases core_arithmetic_eq_lem_15176 : vertex a ∈ K
        · simp [core_arithmetic_eq_lem_15176] at ha
        · simp only [core_arithmetic_eq_lem_15176, ↓reduceIte] at ha
          exact Finset.mem_biUnion.2 ⟨vertex a, Finset.mem_univ _,
            Finsupp.mem_support_iff.2 fun h0 => ha (by simp [h0])⟩)

end Arithmetic2.AbelianHeights.MatrixLinearNs8
