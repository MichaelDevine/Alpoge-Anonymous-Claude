import Proofs.ArtinGalois.CoreArithmeticNs3662ExtMatrixLinearNs232

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical
open Polynomial

def SchemesCurvesNs8.artinGaloisDef_748 {k F : Type} [Field k] [Field F] [Algebra k F] (D : SchemesCurvesNs8 k F) : ℤ :=
  D.sum fun _ n => max 0 (-n)

def CoreArithmeticValuesNs2.artinGaloisDef_32 {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] (σ : E ≃ₐ[F] E) : CoreArithmeticValuesNs2 k E E where
  σ := σ.toRingEquiv
  τ := RingEquiv.refl k
  comm c := by
    simp only [AlgEquiv.coe_ringEquiv, RingEquiv.refl_apply]
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]

def IsArtinGaloisPropPred114 (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F']
    [IsScalarTower k F F'] : Prop :=
  IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ ∧
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))

def ArtinGaloisStruct316 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F) (a b : F), a ≠ 0 → b ≠ 0 → P.nat_deg_exists_lem (a * b) = P.nat_deg_exists_lem a + P.nat_deg_exists_lem b

def ArtinGaloisStruct216 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F) (n : ℤ) (a b : F), P.suppSumProdDef n a → P.suppSumProdDef n b → P.suppSumProdDef n (a + b)

def ArtinGaloisStruct412 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F) (c : k), c ≠ 0 → P.nat_deg_exists_lem (algebraMap k F c) = 0

def ArtinGaloisStruct296 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F) (a : F), a ∈ P.R ↔ P.suppSumProdDef 0 a

def ArtinGaloisStruct334 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F), ∃ z : F, P.nat_deg_exists_lem z = 1

def ArtinGaloisStruct298 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F) (a : F), P.suppSumProdDef 0 a → P.suppSumProdDef 1 (a - algebraMap k F (P.val a))

def AbsStruct76 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (a : F), a ≠ 0 → {P : Place k F | P.nat_deg_exists_lem a ≠ 0}.Finite

def ArtinGaloisStruct318 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (a : F), a ≠ 0 → (core_arithmetic_eq_lem_300 k a).deg_ne_lem = 0

def ArtinGaloisStruct446 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (a : F), (∀ P : Place k F, P.suppSumProdDef 0 a) → ∃ c : k, a = algebraMap k F c

def ArtinGaloisStruct294 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F],
  Infinite (Place k F)

def FinrankStruct102 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) →
    FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
    (core_arithmetic_eq_lem_300 k x).artinGaloisDef_748 = (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def IsLinearRecurrenceLtPred6 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) → ∃ D : Derivation k F F, D x = 1

def ArtinGaloisStruct190 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (D D' : Derivation k F F) (x : F), D x = 1 → D' = D' x • D

def ArtinGaloisStruct182 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (E : SchemesCurvesNs8 k F), FiniteDimensional k (matrixDef_200 k E)

def ArtinGaloisStruct230 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (E : SchemesCurvesNs8 k F) (f : F), f ∈ matrixDef_200 k E ↔ ∀ P : Place k F, P.suppSumProdDef (-(E P)) f

def FinrankStruct134 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (E : SchemesCurvesNs8 k F),
    (Module.finrank k (matrixDef_200 k E) : ℤ) - Module.finrank k (matrixDef_200 k (Φ.K - E)) = E.deg_ne_lem + 1 - genus k F

def ArtinGaloisStruct278 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F), Φ.K.deg_ne_lem = 2 * (genus k F : ℤ) - 2

def ArtinGaloisStruct346 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  MatrixLinearNs232 k (RatFunc k) ∧ genus k (RatFunc k) = 0

def ArtinGaloisStruct488 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  (∀ P : Place k (RatFunc k),
    (∃ a : k, P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∨ P.nat_deg_exists_lem RatFunc.X = -1) ∧
  (∀ a : k, ∃! P : Place k (RatFunc k), P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∧
  (∃! P : Place k (RatFunc k), P.nat_deg_exists_lem RatFunc.X = -1)

def ArtinGaloisStruct354 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F) (z : F), P.nat_deg_exists_lem z = 1 →
    ∃ φ : F →ₐ[k] LaurentSeries k, (∀ f, φ f = P.sum_exists_lem_8 z f) ∧
      φ z = HahnSeries.single (1 : ℤ) (1 : k)

def ArtinGaloisStruct274 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F) (z f : F), P.nat_deg_exists_lem z = 1 → f ≠ 0 →
    (∀ i < P.nat_deg_exists_lem f, P.mvpoly_poly_tot_deg_exists_lem z i f = 0) ∧ P.mvpoly_poly_tot_deg_exists_lem z (P.nat_deg_exists_lem f) f ≠ 0

def SumStruct102 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F) (z f g : F) (m N : ℤ) (c : ℤ → k), P.nat_deg_exists_lem z = 1 → P.suppSumProdDef 0 g → m ≤ N →
    f = (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g →
    (∀ i < m, P.mvpoly_poly_tot_deg_exists_lem z i f = 0) ∧ ∀ i ∈ Finset.Ico m N, P.mvpoly_poly_tot_deg_exists_lem z i f = c i

def SumStruct90 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P : Place k F) (z : F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    P.nat_deg_exists_lem z = 1 → (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ((∀ f ∈ P.R, a f ∈ P.R) ↔ a z ∈ P.R) ∧
    ∀ (f : F) (i : ℤ), P.mvpoly_poly_tot_deg_exists_lem z i (a f) = b (P.mvpoly_poly_tot_deg_exists_lem z i f) +
      ∑ j ∈ Finset.Icc (P.nat_deg_exists_lem (a z)) (i + 1 - P.nat_deg_exists_lem f),
        P.mvpoly_poly_tot_deg_exists_lem z j (a z) * ((i - j + 1 : ℤ) : k) * P.mvpoly_poly_tot_deg_exists_lem z (i - j + 1) f

def ArtinGaloisStruct48 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (P : Place k F) (z z' f : F), P.nat_deg_exists_lem z = 1 → P.nat_deg_exists_lem z' = 1 →
    P.mvpoly_poly_tot_deg_exists_lem z (-1) (f / Φ.D z) = P.mvpoly_poly_tot_deg_exists_lem z' (-1) (f / Φ.D z')

def ArtinGaloisStruct312 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ Ψ : Frame k F) (P : Place k F) (f : F), Φ.tensor_liouville_le_lem_2 P f = Ψ.tensor_liouville_le_lem_2 P (f * Ψ.D Φ.x)

def SumStruct20 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (f : F), ∃ S : Finset (Place k F),
    (∀ P ∉ S, Φ.tensor_liouville_le_lem_2 P f = 0) ∧ ∑ P ∈ S, Φ.tensor_liouville_le_lem_2 P f = 0

def ArtinGaloisStruct366 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (P : Place k F) (g : F), g ≠ 0 → Φ.tensor_liouville_le_lem_2 P (Φ.D g / g) = (P.nat_deg_exists_lem g : k)

def ArtinGaloisNs52 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (E : SchemesCurvesNs8 k F) (S : Finset (Place k F)) (h : Place k F → F),
    (∃ f : F, (∀ P ∈ S, P.suppSumProdDef (-(E P)) (f - h P)) ∧ ∀ P ∉ S, P.suppSumProdDef (-(E P)) f) ↔
      ∀ q ∈ Φ.R 1 (-E), ∑ P ∈ S, Φ.tensor_liouville_le_lem_2 P (h P * q) = 0

def ArtinGaloisStruct22 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (S : Finset (Place k F)) (h : Place k F → F) (n : Place k F → ℤ),
    ∃ f : F, ∀ P ∈ S, P.suppSumProdDef (n P) (f - h P)

def ArtinGaloisStruct50 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (S : Finset (Place k F)) (Q : Place k F) (h : Place k F → F) (n : Place k F → ℤ), Q ∉ S →
    ∃ f : F, (∀ P ∈ S, P.suppSumProdDef (n P) (f - h P)) ∧ ∀ P ∉ S, P ≠ Q → P.suppSumProdDef 0 f

def FinrankSumStruct18 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F] [MatrixLinearNs232 k E]
  (P : Place k F), ∃ S : Finset (Place k E), (∀ Q, Q.IsPolynomialRingsLePred F = P ↔ Q ∈ S) ∧
    ∑ Q ∈ S, Q.matrix_linear_ne_zero_lem_412 F = Module.finrank F E

def ArtinGaloisStruct600 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F] [MatrixLinearNs232 k E]
  (Q : Place k E) (f : F), f ≠ 0 → Q.nat_deg_exists_lem (algebraMap F E f) = Q.matrix_linear_ne_zero_lem_412 F * (Q.IsPolynomialRingsLePred F).nat_deg_exists_lem f

def IsTendstoNeZeroPred4 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F] [MatrixLinearNs232 k E],
  ∃ S : Finset (Place k E), (∀ Q ∉ S, Q.matrix_linear_ne_zero_lem_412 F = 1) ∧
    2 * (genus k E : ℤ) - 2 = Module.finrank F E * (2 * (genus k F : ℤ) - 2) +
      ∑ Q ∈ S, ((Q.matrix_linear_ne_zero_lem_412 F : ℤ) - 1)

def SumStruct50 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F] [MatrixLinearNs232 k E]
  (P : Place k F) (f : E), f ≠ 0 → ∃ S : Finset (Place k E), (∀ Q, Q.IsPolynomialRingsLePred F = P ↔ Q ∈ S) ∧
    P.nat_deg_exists_lem (Algebra.norm F f) = ∑ Q ∈ S, Q.nat_deg_exists_lem f

def CoeffNatDegSumStruct : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F]
  [MatrixLinearNs232 k E] (P : Place k F) (f : E), (∀ Q : Place k E, Q.IsPolynomialRingsLePred F = P → Q.suppSumProdDef 0 f) →
    ∃ S : Finset (Place k E), (∀ Q, Q.IsPolynomialRingsLePred F = P ↔ Q ∈ S) ∧
      (∀ i, P.suppSumProdDef 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.matrix_linear_ne_zero_lem_412 F

def GaloisStruct2 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [MatrixLinearNs232 k F] [MatrixLinearNs232 k E] (Q Q' : Place k E), Q.IsPolynomialRingsLePred F = Q'.IsPolynomialRingsLePred F →
    ∃ σ : E ≃ₐ[F] E, Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) = Q'

def IsArtinGaloisLePred4 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [MatrixLinearNs232 k F] [MatrixLinearNs232 k E] (Q : Place k E) (z : E), Q.nat_deg_exists_lem z = 1 →
    Nat.card {σ : E ≃ₐ[F] E // Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) = Q} = Q.matrix_linear_ne_zero_lem_412 F ∧
    ∀ σ τ : E ≃ₐ[F] E, Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) = Q →
      Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 τ) = Q → Q.val (σ z / z) = Q.val (τ z / z) → σ = τ

def ArtinGaloisStruct410 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (f g : F), (∀ c : k, f ≠ algebraMap k F c) →
    (g ∈ integralClosure (Algebra.adjoin k {f}) F ↔ ∀ P : Place k F, P.suppSumProdDef 0 f → P.suppSumProdDef 0 g)

def ArtinGaloisStruct368 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (A B : SchemesCurvesNs8 k F) (s t u v : F), s ∈ matrixDef_200 k A → t ∈ matrixDef_200 k A → s ≠ 0 → t ≠ 0 →
    (∀ P : Place k F, P.nat_deg_exists_lem s + A P = 0 ∨ P.nat_deg_exists_lem t + A P = 0) →
    u ∈ matrixDef_200 k B → v ∈ matrixDef_200 k B → s * u + t * v = 0 →
    ∃ w ∈ matrixDef_200 k (B - A), u = t * w ∧ v = -(s * w)

def AbsStruct62 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (n : ℤ), (n = 2 ∧ 3 ≤ genus k F) ∨ (n = 3 ∧ 2 ≤ genus k F) →
    IntermediateField.adjoin k {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'} = ⊤

def ArtinGaloisStruct350 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (k' : Type) [Field k'] [Algebra k k'] [IsAlgClosed k'],
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : Algebra k' F') (_ : Algebra F F')
    (_ : IsScalarTower k k' F') (_ : IsScalarTower k F F'), MatrixLinearNs232 k' F' ∧ IsArtinGaloisPropPred114 k F k' F'

def ArtinGaloisNs2936 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F],
  IsDomain (TensorProduct k F F)

def IsArtinGaloisPropPred18 (Stmt : ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'], Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'],
    MatrixLinearNs232 k F → MatrixLinearNs232 k' F' → IsArtinGaloisPropPred114 k F k' F' → Stmt k F k' F'

def IsArtinGaloisEqPred1476 : Prop := IsArtinGaloisPropPred18 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  genus k' F' = genus k F

def IsArtinGaloisExistsPred152 : Prop := IsArtinGaloisPropPred18 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ P' : Place k' F', (∃ P : Place k F, P'.R.comap (algebraMap F F') = P.R ∧
      ∀ f : F, P'.nat_deg_exists_lem (algebraMap F F' f) = P.nat_deg_exists_lem f) ∨
    ∀ f : F, P'.suppSumProdDef 0 (algebraMap F F' f)) ∧
  ∀ P : Place k F, ∃! P' : Place k' F', P'.R.comap (algebraMap F F') = P.R

def IsFinrankEqZeroPred6 : Prop := IsArtinGaloisPropPred18 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  ∀ (E : SchemesCurvesNs8 k F) (E' : SchemesCurvesNs8 k' F'),
    (∀ (P : Place k F) (P' : Place k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P) →
    (∀ P' : Place k' F', (∀ P : Place k F, P'.R.comap (algebraMap F F') ≠ P.R) → E' P' = 0) →
    Module.finrank k' (matrixDef_200 k' E') = Module.finrank k (matrixDef_200 k E)

def IsArtinGaloisExistsPred584 : Prop := IsArtinGaloisPropPred18 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ D : Derivation k F F, ∃ D' : Derivation k' F' F',
      ∀ f, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
  ∀ (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    (∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) →
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c)

def ArtinGaloisStruct262 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [MatrixLinearNs232 k F] (φ : CoreArithmeticValuesNs2 k F F') (P : Place k F) (f : F),
    (P.convex_measure_le_lem_14 φ).nat_deg_exists_lem (φ.σ f) = P.nat_deg_exists_lem f ∧ (P.convex_measure_le_lem_14 φ).val (φ.σ f) = φ.τ (P.val f)

def ArtinGaloisStruct542 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [MatrixLinearNs232 k F], CoreArithmeticValuesNs2 k F F' → MatrixLinearNs232 k F' ∧ genus k F' = genus k F


def ArtinGaloisStruct500 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (P : Place k F) (z : F), P.nat_deg_exists_lem z = 1 → Φ.K P = -P.nat_deg_exists_lem (Φ.D z)

def ArtinGaloisStruct234 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F],
  MatrixLinearNs232 k E

def ArtinGaloisStruct678 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (L : IntermediateField k F), L ≠ ⊥ → MatrixLinearNs232 k L ∧ FiniteDimensional L F

def ArtinGaloisStruct480 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (P : Place k F) (f g : F) (c : k),
    Φ.tensor_liouville_le_lem_2 P (f + g) = Φ.tensor_liouville_le_lem_2 P f + Φ.tensor_liouville_le_lem_2 P g ∧ Φ.tensor_liouville_le_lem_2 P (algebraMap k F c * f) = c * Φ.tensor_liouville_le_lem_2 P f

def ArtinGaloisStruct404 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (P : Place k F) (f : F), P.suppSumProdDef (-(Φ.K P)) f → Φ.tensor_liouville_le_lem_2 P f = 0

def ArtinGaloisStruct148 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (Φ : Frame k F) (P : Place k F) (z f : F), P.nat_deg_exists_lem z = 1 → P.suppSumProdDef (-(Φ.K P) - 1) f →
    Φ.tensor_liouville_le_lem_2 P f = P.val (f * z / Φ.D z)

def ArtinGaloisStruct602 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (E : SchemesCurvesNs8 k F), E.deg_ne_lem < 0 → matrixDef_200 k E = ⊥

def FinrankStruct84 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (E : SchemesCurvesNs8 k F), 2 * (genus k F : ℤ) - 2 < E.deg_ne_lem →
    (Module.finrank k (matrixDef_200 k E) : ℤ) = E.deg_ne_lem + 1 - genus k F

def FinrankStruct118 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (E : SchemesCurvesNs8 k F) (P : Place k F), 2 * (genus k F : ℤ) ≤ E.deg_ne_lem →
    Module.finrank k (matrixDef_200 k (E - Finsupp.single P 1)) + 1 = Module.finrank k (matrixDef_200 k E)

def FinrankStruct114 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (E : SchemesCurvesNs8 k F), 0 ≤ E.deg_ne_lem → (Module.finrank k (matrixDef_200 k E) : ℤ) ≤ E.deg_ne_lem + 1

def ArtinGaloisStruct268 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (P Q : Place k F), genus k F = 0 → P ≠ Q →
    ∃ x : F, P.nat_deg_exists_lem x = 1 ∧ Q.nat_deg_exists_lem x = -1 ∧ (∀ R : Place k F, R ≠ P → R ≠ Q → R.nat_deg_exists_lem x = 0) ∧
      IntermediateField.adjoin k {x} = ⊤

def ArtinGaloisStruct108 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (A B : SchemesCurvesNs8 k F) (s t : F), s ∈ matrixDef_200 k A → t ∈ matrixDef_200 k A → s ≠ 0 → t ≠ 0 →
    (∀ P : Place k F, P.nat_deg_exists_lem s + A P = 0 ∨ P.nat_deg_exists_lem t + A P = 0) →
    2 * (genus k F : ℤ) - 2 < (B - A).deg_ne_lem →
    ∀ f ∈ matrixDef_200 k (A + B), ∃ u ∈ matrixDef_200 k B, ∃ v ∈ matrixDef_200 k B, f = s * u + t * v

def ArtinGaloisStruct540 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F]
  [MatrixLinearNs232 k E] (D : SchemesCurvesNs8 k F) (D' : SchemesCurvesNs8 k E),
    (∀ Q : Place k E, D' Q = (Q.matrix_linear_ne_zero_lem_412 F : ℤ) * D (Q.IsPolynomialRingsLePred F)) →
    ∀ f : F, algebraMap F E f ∈ matrixDef_200 k D' ↔ f ∈ matrixDef_200 k D

def ArtinGaloisStruct30 : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
  [Algebra.IsAlgebraic K L] (a : Derivation ℤ K K),
    ∃! A : Derivation ℤ L L, ∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)

def ArtinGaloisStruct526 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (x : L),
  Transcendental K x → IntermediateField.adjoin K {x} = ⊤ →
    ∀ (a : Derivation ℤ K K) (y : L), ∃ A : Derivation ℤ L L,
      (∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)) ∧ A x = y

structure LinearRecurrenceNs64 : Prop where
  val_eq_lem_308 : ArtinGaloisStruct316
  artinGaloisDef_482 : ArtinGaloisStruct216
  val_fld_270 : ArtinGaloisStruct412
  val_fld_892 : ArtinGaloisStruct296
  val_fld_3306 : ArtinGaloisStruct334
  val_fld_4816 : ArtinGaloisStruct298
  val_fld_6160 : AbsStruct76
  val_fld_6542 : ArtinGaloisStruct318
  val_fld_4084 : ArtinGaloisStruct446
  val_fld_5518 : ArtinGaloisStruct294
  artinGaloisDef_748 : FinrankStruct102
  val_fld_2444 : IsLinearRecurrenceLtPred6
  val_fld_2134 : ArtinGaloisStruct190
  val_fld_3990 : ArtinGaloisStruct182
  val_fld_2362 : ArtinGaloisStruct230
  val_fld_1850 : FinrankStruct134
  val_fld_2456 : ArtinGaloisStruct278
  val_fld_5754 : ArtinGaloisStruct346
  val_fld_166 : ArtinGaloisStruct488
  val_fld_4782 : ArtinGaloisStruct354
  val_fld_4136 : ArtinGaloisStruct274
  val_fld_2580 : SumStruct102
  val_fld_568 : SumStruct90
  val_fld_1764 : ArtinGaloisStruct48
  val_fld_1088 : ArtinGaloisStruct312
  val_fld_2920 : SumStruct20
  val_fld_2478 : ArtinGaloisStruct366
  core_arithmetic_eq_lem_1738 : ArtinGaloisNs52
  val_fld_1120 : ArtinGaloisStruct22
  val_fld_5480 : ArtinGaloisStruct50
  val_fld_6272 : FinrankSumStruct18
  val_fld_3882 : ArtinGaloisStruct600
  sum_le_lem_252 : IsTendstoNeZeroPred4
  val_fld_1322 : SumStruct50
  val_fld_3166 : CoeffNatDegSumStruct
  val_fld_4840 : GaloisStruct2
  inertia : IsArtinGaloisLePred4
  val_fld_2892 : ArtinGaloisStruct410
  poly_exists_lem_16 : ArtinGaloisStruct368
  val_fld_4056 : AbsStruct62
  val_fld_3606 : ArtinGaloisStruct350
  artin_galois_eq_lem_2612 : ArtinGaloisNs2936
  val_fld_4672 : IsArtinGaloisEqPred1476
  val_fld_2250 : IsArtinGaloisExistsPred152
  val_fld_6286 : IsFinrankEqZeroPred6
  val_fld_2410 : IsArtinGaloisExistsPred584
  val_fld_4910 : ArtinGaloisStruct262
  val_fld_2928 : ArtinGaloisStruct542
  val_fld_2682 : ArtinGaloisStruct500
  val_fld_6360 : ArtinGaloisStruct234
  val_fld_4124 : ArtinGaloisStruct678
  val_fld_5768 : ArtinGaloisStruct480
  val_fld_6264 : ArtinGaloisStruct404
  val_fld_2530 : ArtinGaloisStruct148
  val_fld_1184 : ArtinGaloisStruct602
  val_fld_3828 : FinrankStruct84
  val_fld_6142 : FinrankStruct118
  val_fld_3262 : FinrankStruct114
  val_fld_4380 : ArtinGaloisStruct268
  val_fld_6484 : ArtinGaloisStruct108
  val_fld_5174 : ArtinGaloisStruct540
  val_fld_6060 : ArtinGaloisStruct30
  val_fld_4538 : ArtinGaloisStruct526

end Arithmetic2.CoreArithmeticNs3662
