module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial

variable {ι : Type*} {B : Type*} [CommRing B]

abbrev auxDef_7772 (ι : Type*) (B : Type*) [CommRing B] := AddMonoidAlgebra B (ι → ℤ)

def auxDef_4238 (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def mvpolyRingHomDef_11 (ι : Type*) (B : Type*) [CommRing B] : MvPolynomial ι B →+* auxDef_7772 ι B :=
  AddMonoidAlgebra.mapDomainRingHom B (auxDef_4238 ι)

def AuxNs6681 (J : Finset ι) (f : auxDef_7772 ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∀ i ∉ J, 0 ≤ a i

def coeffSumDef_3 [Fintype ι] (m : ℤ) (f : auxDef_7772 ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∑ i, a i = m

structure AuxNs3712 {κ : Type*} (n : ℕ) (c : Finset ι → κ → auxDef_7772 ι B) : Prop where
  card_eq : ∀ J, c J ≠ 0 → J.card = n
  aux_sym_7447 : ∀ J l, AuxNs6681 J (c J l)

def AuxNs4429 [Fintype ι] {κ : Type*} (μ : κ → ℤ)
    (c : Finset ι → κ → auxDef_7772 ι B) : Prop :=
  ∀ J l, coeffSumDef_3 (μ l) (c J l)

def finsetCardSumDef_6 [LinearOrder ι] {M : Type*} [AddCommGroup M] (c : Finset ι → M) (J : Finset ι) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • c (J.erase j)

structure AuxNs5437 (ι : Type*) (B : Type*) [CommRing B] where
  rank : ℕ → ℕ
  twist : (j : ℕ) → Fin (rank j) → ℤ
  diff : (j : ℕ) → Matrix (Fin (rank j)) (Fin (rank (j + 1))) (MvPolynomial ι B)
  homogeneous : ∀ j k l, diff j k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = twist (j + 1) l - twist j k ∧ (diff j k l).IsHomogeneous n
  diff_mul_diff : ∀ j, diff j * diff (j + 1) = 0

namespace AuxNs5437

variable (C : AuxNs5437 ι B)

def matrixFinsetDef_11 (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → auxDef_7772 ι B) :
    Finset ι → Fin (C.rank j) → auxDef_7772 ι B :=
  fun J => ((C.diff j).map (mvpolyRingHomDef_11 ι B)).mulVec (c J)

def aux_decl_169 (j : ℕ) (m : ℤ) : Fin (C.rank j) → ℤ := fun l => m - C.twist j l

def aux_sym_2433 (j : ℕ) (d : ℤ) : Submodule B (Fin (C.rank j) → MvPolynomial ι B) :=
  Submodule.pi Set.univ fun l =>
    if 0 ≤ d - C.twist j l then homogeneousSubmodule ι B (d - C.twist j l).toNat else ⊥

def aux_sym_125 {B' : Type*} [CommRing B'] (φ : B →+* B') : AuxNs5437 ι B' where
  rank := C.rank
  twist := C.twist
  diff j := (C.diff j).map (MvPolynomial.map φ)
  homogeneous j k l h := by
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l (fun h0 => h (by simp [h0]))
    exact ⟨n, hn, hh.map φ⟩
  diff_mul_diff j := by
    rw [← Matrix.map_mul, C.diff_mul_diff, Matrix.map_zero _ (map_zero _)]

def matrixDef_97 (j : ℕ) (d₀ : ℤ) : Prop :=
  ∀ d, d₀ ≤ d → ∀ v ∈ C.aux_sym_2433 (j + 1) d, (C.diff j).mulVec v = 0 →
    ∃ u, (C.diff (j + 1)).mulVec u = v

abbrev aux_sym_6678 (d : ℤ) : Type _ :=
  C.aux_sym_2433 0 d ⧸ (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
    (C.aux_sym_2433 0 d).subtype

variable [Fintype ι] [LinearOrder ι]

def finsetDef_41 (q n : ℕ) (m : ℤ) : Prop :=
  ∀ (c : Finset ι → Fin (C.rank q) → auxDef_7772 ι B)
    (e : Finset ι → Fin (C.rank (q + 1)) → auxDef_7772 ι B),
    AuxNs3712 n c → AuxNs4429 (C.aux_decl_169 q m) c → AuxNs3712 (n + 1) e →
      finsetCardSumDef_6 c = C.matrixFinsetDef_11 q e →
      ∃ (b : Finset ι → Fin (C.rank q) → auxDef_7772 ι B)
        (f : Finset ι → Fin (C.rank (q + 1)) → auxDef_7772 ι B),
        AuxNs3712 (n - 1) b ∧ AuxNs4429 (C.aux_decl_169 q m) b ∧
        AuxNs3712 n f ∧ AuxNs4429 (C.aux_decl_169 (q + 1) m) f ∧
        c = finsetCardSumDef_6 b + C.matrixFinsetDef_11 q f

end AuxNs5437

open Classical in
def auxDef_11437 (i₀ : ι) (a : ι → ℤ) : ι :=
  if h : ∃ i, 0 ≤ a i then h.choose else i₀

def finsetCardCoeffDef [Fintype ι] [LinearOrder ι] {κ : Type*} (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → auxDef_7772 ι B) : Finset ι → κ → auxDef_7772 ι B :=
  fun K l => AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset (Finset.univ.biUnion fun i => (c (insert i K) l).coeff.support)
      (fun a => if vertex a ∈ K then 0 else
        (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a)
      (by
        intro a ha
        by_cases aux_sym_6589 : vertex a ∈ K
        · simp [aux_sym_6589] at ha
        · simp only [aux_sym_6589, ↓reduceIte] at ha
          exact Finset.mem_biUnion.2 ⟨vertex a, Finset.mem_univ _,
            Finsupp.mem_support_iff.2 fun h0 => ha (by simp [h0])⟩)

end aux_sym_5167.aux_sym_6953.AuxNs41
