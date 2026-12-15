module
public import Proofs.MatrixLinear.MatrixLinearNs8MatrixLinear856
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

noncomputable section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial TensorProduct MatrixLinearNs2248

def PolynomialRingsStruct128 : Prop :=
  ∀ (ι : Type u) [LinearOrder ι] (M : Type u) [AddCommGroup M] (c : Finset ι → M),
    IsCardSumLtPred (IsCardSumLtPred c) = 0

def IsPolynomialRingsEqPred948 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → matrixLinearDef_856 ι B),
    (CoreArithmeticNs2174 n c → CoreArithmeticNs2174 (n + 1) (IsCardSumLtPred c)) ∧
    (CoreArithmeticNs2596 μ c → CoreArithmeticNs2596 μ (IsCardSumLtPred c))

def PolynomialRingsStruct132 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : MatrixLinearNs2248 ι B)
    (j n : ℕ) (m : ℤ) (c : Finset ι → Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B),
    (CoreArithmeticNs2174 n c → CoreArithmeticNs2174 n (C.matrixLinearDef_1014 j c)) ∧
    (CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef (j + 1) m) c →
      CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef j m) (C.matrixLinearDef_1014 j c))

def PolynomialRingsStruct78 : Prop :=
  ∀ (ι B : Type u) [LinearOrder ι] [CommRing B] (C : MatrixLinearNs2248 ι B) (j : ℕ),
    (∀ c : Finset ι → Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B,
      C.matrixLinearDef_1014 j (IsCardSumLtPred c) = IsCardSumLtPred (C.matrixLinearDef_1014 j c)) ∧
    (∀ c : Finset ι → Fin (C.rank (j + 2)) → matrixLinearDef_856 ι B, C.matrixLinearDef_1014 j (C.matrixLinearDef_1014 (j + 1) c) = 0) ∧
    (∀ c c' : Finset ι → Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B,
      C.matrixLinearDef_1014 j (c + c') = C.matrixLinearDef_1014 j c + C.matrixLinearDef_1014 j c')

def IsPolynomialRingsEqPred518 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → matrixLinearDef_856 ι B),
    IsCardSumLtPred (matrixLinearDef_1210 vertex c) + matrixLinearDef_1210 vertex (IsCardSumLtPred c) = c

def IsSuppCoeffExistsPred : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → matrixLinearDef_856 ι B),
    CoreArithmeticNs2174 n c → CoreArithmeticNs2596 μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    CoreArithmeticNs2174 (n - 1) (matrixLinearDef_1210 (IsMatrixLinearExistsPred502 i₀) c) ∧
      CoreArithmeticNs2596 μ (matrixLinearDef_1210 (IsMatrixLinearExistsPred502 i₀) c)

def IsCardExistsPred30 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → matrixLinearDef_856 ι B),
    CoreArithmeticNs2174 n c → CoreArithmeticNs2596 μ c → IsCardSumLtPred c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, CoreArithmeticNs2174 (n - 1) b ∧ CoreArithmeticNs2596 μ b ∧ IsCardSumLtPred b = c

def IsPolynomialRingsEqPred670 : Prop :=
  IsPolynomialRingsEqPred518.{u} → IsSuppCoeffExistsPred.{u} → IsCardExistsPred30.{u}

def PolynomialRingsStruct112 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : MatrixLinearNs2248 ι B) (j : ℕ)
    (J : Finset ι) (m : ℤ) (u : Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B),
    (∀ l, ConvexMeasureConeNs26 J (u l)) →
    (∀ k, IsSuppCoeffSumMemPred (C.mvpolyPolySubmoduleDef j m k) (((C.diff j).map (mvpolyPolyDef_992 ι B)).mulVec u k)) →
    ∃ u' : Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B, (∀ l, ConvexMeasureConeNs26 J (u' l)) ∧
      (∀ l, IsSuppCoeffSumMemPred (C.mvpolyPolySubmoduleDef (j + 1) m l) (u' l)) ∧
      ((C.diff j).map (mvpolyPolyDef_992 ι B)).mulVec u' = ((C.diff j).map (mvpolyPolyDef_992 ι B)).mulVec u

def PolynomialRingsStruct38 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : MatrixLinearNs2248 ι B) (j : ℕ) (d₀ : ℤ),
    C.IsMatrixLinearExistsPred138 j d₀ → ∀ (J : Finset ι), J.Nonempty → ∀ (m : ℤ)
    (w : Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B), (∀ l, ConvexMeasureConeNs26 J (w l)) →
    (∀ l, IsSuppCoeffSumMemPred (C.mvpolyPolySubmoduleDef (j + 1) m l) (w l)) →
    ((C.diff j).map (mvpolyPolyDef_992 ι B)).mulVec w = 0 →
    ∃ u : Fin (C.rank (j + 2)) → matrixLinearDef_856 ι B, (∀ l, ConvexMeasureConeNs26 J (u l)) ∧
      ((C.diff (j + 1)).map (mvpolyPolyDef_992 ι B)).mulVec u = w

def PolynomialRingsStruct280 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : MatrixLinearNs2248 ι B)
    (j n : ℕ) (m : ℤ) (e : Finset ι → Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B),
    CoreArithmeticNs2174 n e → CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef j m) (C.matrixLinearDef_1014 j e) →
    ∃ e', CoreArithmeticNs2174 n e' ∧ CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef (j + 1) m) e' ∧
      C.matrixLinearDef_1014 j e' = C.matrixLinearDef_1014 j e

def IsPolynomialRingsEqPred672 : Prop := PolynomialRingsStruct112.{u} → PolynomialRingsStruct280.{u}

def PolynomialRingsStruct380 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : MatrixLinearNs2248 ι B)
    (j : ℕ) (d₀ : ℤ), C.IsMatrixLinearExistsPred138 j d₀ → ∀ (n : ℕ) (m : ℤ)
    (w : Finset ι → Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B), 1 ≤ n → CoreArithmeticNs2174 n w →
    CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef (j + 1) m) w → C.matrixLinearDef_1014 j w = 0 →
    ∃ u, CoreArithmeticNs2174 n u ∧ CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef (j + 2) m) u ∧ C.matrixLinearDef_1014 (j + 1) u = w

def IsPolynomialRingsEqPred570 : Prop :=
  PolynomialRingsStruct38.{u} → PolynomialRingsStruct112.{u} → PolynomialRingsStruct380.{u}

def CardStruct16 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : MatrixLinearNs2248 ι B) (q n : ℕ) (m d₀ : ℤ), n + 1 ≤ Fintype.card ι →
    (n + 2 ≤ Fintype.card ι → C.IsMatrixLinearExistsPred138 q d₀) →
    C.IsMatrixLinearExistsPred28 (q + 1) (n + 1) m → C.IsMatrixLinearExistsPred28 q n m

def IsPolynomialRingsEqPred444 : Prop :=
  PolynomialRingsStruct128.{u} → IsPolynomialRingsEqPred948.{u} → PolynomialRingsStruct132.{u} → PolynomialRingsStruct78.{u} →
    PolynomialRingsStruct280.{u} → PolynomialRingsStruct380.{u} → IsCardExistsPred30.{u} → CardStruct16.{u}

def CardStruct58 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : MatrixLinearNs2248 ι B) (n : ℕ) (m d₀ : ℤ), n ≤ Fintype.card ι →
    (∀ j, j + n + 2 ≤ Fintype.card ι → C.IsMatrixLinearExistsPred138 j d₀) →
    (∀ l, C.twist (Fintype.card ι - n) l < m + Fintype.card ι) →
    C.IsMatrixLinearExistsPred28 0 n m

def CardStruct36 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : MatrixLinearNs2248 ι B) (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → C.IsMatrixLinearExistsPred138 j d₀) →
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, C.IsMatrixLinearExistsPred28 0 n m

def CardStruct62 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : MatrixLinearNs2248 ι B), ∃ n₀ : ℤ, ∀ (B' : Type u) [CommRing B'] (φ : B →+* B') (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → (C.injDef φ).IsMatrixLinearExistsPred138 j d₀) →
    ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, (C.injDef φ).IsMatrixLinearExistsPred28 0 n m

def PolynomialRingsStruct20 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : MatrixLinearNs2248 ι B) (j : ℕ) (d : ℤ),
    Module.Free B (C.abs_exists_lem_108 j d) ∧ Module.Finite B (C.abs_exists_lem_108 j d)

def IsMvpolyPolyExistsPred162 : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : MatrixLinearNs2248 ι B)
    (j : ℕ) (d : ℤ), ∃ e : B' ⊗[B] C.abs_exists_lem_108 j d ≃ₗ[B'] (C.injDef (algebraMap B B')).abs_exists_lem_108 j d,
    ∀ (x : C.abs_exists_lem_108 j d) (l : Fin (C.rank j)),
      (e (1 ⊗ₜ x)).1 l = MvPolynomial.map (algebraMap B B') (x.1 l)

def PolynomialRingsStruct216 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : MatrixLinearNs2248 ι B) (j : ℕ),
    (∀ d, ∀ v ∈ C.abs_exists_lem_108 (j + 1) d, (C.diff j).mulVec v ∈ C.abs_exists_lem_108 j d) ∧
    ∀ d₀, C.IsMatrixLinearExistsPred138 j d₀ ↔ ∀ d, d₀ ≤ d → ∀ v ∈ C.abs_exists_lem_108 (j + 1) d, (C.diff j).mulVec v = 0 →
      ∃ u ∈ C.abs_exists_lem_108 (j + 2) d, (C.diff (j + 1)).mulVec u = v

def IsPolynomialRingsEqPred526 : Prop :=
  ∀ (B P Q R : Type u) [CommRing B] [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    [AddCommGroup R] [Module B R] (f : P →ₗ[B] Q) (g : Q →ₗ[B] R),
    LinearMap.range f = LinearMap.ker g → Module.Flat B Q → Module.Flat B R →
    Module.Flat B (R ⧸ LinearMap.range g) →
    Module.Flat B (Q ⧸ LinearMap.range f) ∧
      ∀ (B' : Type u) [CommRing B'] [Algebra B B'],
        LinearMap.range (f.baseChange B') = LinearMap.ker (g.baseChange B')

def IsPolynomialRingsLePred80 : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B']
    (C : MatrixLinearNs2248 ι B) (d₀ : ℤ) (k : ℕ), (∀ j < k, C.IsMatrixLinearExistsPred138 j d₀) →
    (∀ d, d₀ ≤ d → Module.Flat B (C.IsMatrixLinearIffPred80 d)) →
    ∀ j < k, (C.injDef (algebraMap B B')).IsMatrixLinearExistsPred138 j d₀

def IsPolynomialRingsEqPred1646 : Prop :=
  PolynomialRingsStruct20.{u} → IsMvpolyPolyExistsPred162.{u} → PolynomialRingsStruct216.{u} → IsPolynomialRingsEqPred526.{u} →
    IsPolynomialRingsLePred80.{u}

def IsPolynomialRingsEqPred306 : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B'] [Module.Flat B B']
    (C : MatrixLinearNs2248 ι B) (j : ℕ) (d₀ : ℤ), C.IsMatrixLinearExistsPred138 j d₀ →
    (C.injDef (algebraMap B B')).IsMatrixLinearExistsPred138 j d₀

def IsPolynomialRingsEqPred286 : Prop :=
  IsMvpolyPolyExistsPred162.{u} → PolynomialRingsStruct216.{u} → IsPolynomialRingsEqPred306.{u}

def IdealStruct10 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : MatrixLinearNs2248 ι B) (x : B) (d₀ : ℤ) (k : ℕ),
    x ∈ nonZeroDivisors B → (∀ d, d₀ ≤ d → ∀ y : C.IsMatrixLinearIffPred80 d, x • y = 0 → y = 0) →
    (∀ j < k, C.IsMatrixLinearExistsPred138 j d₀) →
    ∀ j < k, (C.injDef (Ideal.Quotient.mk (Ideal.span {x}))).IsMatrixLinearExistsPred138 j d₀

def IsPolynomialRingsEqPred1148 : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : MatrixLinearNs2248 ι B)
    (d : ℤ), Nonempty ((C.injDef (algebraMap B B')).IsMatrixLinearIffPred80 d ≃ₗ[B'] B' ⊗[B] C.IsMatrixLinearIffPred80 d)

def IsPolynomialRingsEqPred1634 : Prop :=
  IsMvpolyPolyExistsPred162.{u} → PolynomialRingsStruct216.{u} → IsPolynomialRingsEqPred1148.{u}

def PolynomialRingsStruct218 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (C : MatrixLinearNs2248 ι B)
    (d : ℤ), Module.Flat B (C.IsMatrixLinearIffPred80 d) →
    Module.Projective B (C.IsMatrixLinearIffPred80 d) ∧ Module.Finite B (C.IsMatrixLinearIffPred80 d)

def IsPolynomialRingsEqPred1288 : Prop := PolynomialRingsStruct20.{u} → PolynomialRingsStruct218.{u}

def MvpolyPolyMatrixStruct50 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (c : ℕ) (prod_eq_of_matrix_sum_lem : Fin c → ℤ) (D' : Matrix (Fin b) (Fin c) (MvPolynomial ι B)),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = prod_eq_of_matrix_sum_lem l - tb k ∧ (D' k l).IsHomogeneous n) ∧
      D * D' = 0 ∧ ∀ v, D.mulVec v = 0 → ∃ u, D'.mulVec u = v

def MvpolyPolyMatrixStruct58 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (C : MatrixLinearNs2248 ι B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
      (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧ (∀ l, C.twist 1 l = tb (Fin.cast h₁ l)) ∧
      (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧ ∀ j d₀, C.IsMatrixLinearExistsPred138 j d₀

def IsPolynomialRingsEqPred1138 : Prop := MvpolyPolyMatrixStruct50.{u} → MvpolyPolyMatrixStruct58.{u}

end Arithmetic2.AbelianHeights.MatrixLinearNs8
