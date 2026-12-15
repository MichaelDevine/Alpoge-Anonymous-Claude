import Mathlib
import Proofs.ArtinGalois.MRingMatrix336
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.MatrixLinear.IMatrixLinear730
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.S

noncomputable section

def matrix_linear_le_of_matrix_lem_2 {R : Type} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R :=
  ![p 0 * q 1 - p 1 * q 0, 2 * (p 0 * q 2 - p 2 * q 0), p 1 * q 2 - p 2 * q 1]

def matrixDef_452 {R ι : Type} [CommRing R] (u v : ι → Fin 3 → R) : ι → Fin 3 → R :=
  fun i => matrix_linear_le_of_matrix_lem_2 (u i) (v i)

def matrixDef_764 {R : Type} [CommRing R] (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun j m => matrix_linear_le_of_matrix_lem_2 p (Pi.single m 1) j

def omega {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K) : Fin 3 → K :=
  ![(δ t - AbelianHeightsNs446.a l * s * δ l) - (δ s + 2 * AbelianHeightsNs446.a l * r * s * δ l) / s * t +
      (-(δ r + (1 / 2 + AbelianHeightsNs446.a l * r ^ 2) * δ l) / s) * t ^ 2,
    (δ s + 2 * AbelianHeightsNs446.a l * r * s * δ l) / s - 2 * (-(δ r + (1 / 2 + AbelianHeightsNs446.a l * r ^ 2) * δ l) / s) * t,
    -(δ r + (1 / 2 + AbelianHeightsNs446.a l * r ^ 2) * δ l) / s]

def artinGaloisDef_1074 {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : ι → K)
    (δ : Derivation C K K) : ι → Fin 3 → K :=
  fun i => omega (t i) (l i) (s i) (r i) δ

def submoduleDef_30 (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule K (ι → Fin 3 → K) :=
  Submodule.span K (Set.range (artinGaloisDef_1074 (C := C) t l s r))

def IsCoreArithmeticEqPred10 (C K ι : Type) [Field C] [Field K] [Algebra C K] : (ι → Fin 3 → C) →ₗ[C] (ι → Fin 3 → K) :=
  ((Algebra.linearMap C K).compLeft (Fin 3)).compLeft ι

def submoduleDef (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule C (ι → Fin 3 → C) :=
  ((submoduleDef_30 C t l s r).restrictScalars C).comap (IsCoreArithmeticEqPred10 C K ι)

def matrixDef_380 {K : Type} [Field K] (t s r : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1 / s, t / s, t ^ 2 / s;
     r / s, r * t / s + 1 / 2, r * t ^ 2 / s + t;
     r ^ 2 / s, r ^ 2 * t / s + r, r ^ 2 * t ^ 2 / s + 2 * r * t + s]

def artinGaloisDef_580 {K : Type} [Field K] (t s r : K) (q : Fin 3 → K) : Fin 3 → K := (matrixDef_380 t s r).mulVec q

def artinGaloisDef_220 {F : Type} [Field F] (e0 e1 : F) : F := 1 / (e1 - e0)

def artinGaloisDef_1544 {F : Type} [Field F] (e0 e1 e2 : F) : F := artinGaloisDef_220 e0 e1 * (e2 - e0)

def artinGaloisDef_826 {F : Type} [Field F] (P e0 e1 e2 : F) : F := artinGaloisDef_220 e0 e1 * P - (2 * artinGaloisDef_1544 e0 e1 e2 - 1) / 3

def matrix_det_prod_ne_zero_lem {F : Type} [Field F] (l : F) : F := 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)

def artinGaloisDef_466 {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) : Derivation C L L :=
  lam.compDer (D.compAlgebraMap L)

structure Std (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (ι : Type)
    (t l s r : ι → K) (CoreArithmeticNs3580 : Set (Derivation C K K)) : Prop where
  artin_galois_ne_zero_lem_200 : ∀ i, s i ≠ 0
  prop_fld_2274 : ∀ i, l i ≠ 0
  prop_fld_1308 : ∀ i, l i ≠ 1
  prop_fld_2138 : ∀ i, Transcendental C (t i)
  prop_fld_1898 : ∀ i, Transcendental C (l i)
  fg : (⊤ : IntermediateField C K).FG
  mvpoly_poly_exists_lem_76 : ∀ D ∈ CoreArithmeticNs3580, ∀ i, D (t i) = AbelianHeightsNs446.a (l i) * s i * D (l i) ∧
    D (s i) = -2 * AbelianHeightsNs446.a (l i) * r i * s i * D (l i) ∧
    D (r i) = -(1 / 2 + AbelianHeightsNs446.a (l i) * r i ^ 2) * D (l i)
  ne : ∃ D ∈ CoreArithmeticNs3580, D ≠ 0
  ker : ∀ f : K, (∀ D ∈ CoreArithmeticNs3580, D f = 0) → ∃ c : C, algebraMap C K c = f

def ArtinGaloisStruct486 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F), artinGaloisDef_56 C (A ∪ B) ≤ artinGaloisDef_56 C A + artinGaloisDef_56 C B

def ArtinGaloisStruct204 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin C B) a) → artinGaloisDef_56 C (A ∪ B) = artinGaloisDef_56 C B

def ArtinGaloisStruct516 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    artinGaloisDef_56 C (A ∪ B) = artinGaloisDef_56 C B + artinGaloisDef_56 (IntermediateField.adjoin C B) A

def IsArtinGaloisLePred54 : Prop :=
  ∀ (C C' F : Type) [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F] [Algebra C F]
    [IsScalarTower C C' F] (A : Set F), artinGaloisDef_56 C' A ≤ artinGaloisDef_56 C A

def IsMvpolyPolyIffPred16 : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [Algebra C F] [Algebra C F'] (ι : Type)
    (x : ι → F) (y : ι → F'),
    (∀ p : MvPolynomial ι C, MvPolynomial.aeval x p = 0 ↔ MvPolynomial.aeval y p = 0) →
      ∀ S : Set ι, artinGaloisDef_56 C (x '' S) = artinGaloisDef_56 C (y '' S)

def IsMvpolyPolyIdealEqPred20 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime],
    ((mvpolyPolyMvpolyDef_206 q : ℕ) : ℕ∞) = artinGaloisDef_56 ℂ (Set.range fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q (MvPolynomial.X i)))

def ArtinGaloisStruct136 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    ∀ y : F, Transcendental K y → ∃ δ : Derivation K F F, δ y = 1

def ArtinGaloisStruct612 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F] (δ : Derivation K F F) (y : F),
    IsAlgebraic K y → δ y = 0

def FinrankStruct8 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    Module.Finite F (Derivation K F F) ∧
      (Module.finrank F (Derivation K F F) : ℕ∞) ≤ artinGaloisDef_56 K (Set.univ : Set F)

def ArtinGaloisStruct246 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (δ : Derivation C F F) (S : Set F),
    (∀ y ∈ S, δ y ∈ IntermediateField.adjoin C S) →
      ∃ δ' : Derivation C (IntermediateField.adjoin C S) (IntermediateField.adjoin C S),
        ∀ f : IntermediateField.adjoin C S, (δ' f : F) = δ f

def ArtinGaloisStruct88 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (δ : Derivation C F F)
    (L : IntermediateField C F), (∀ f ∈ L, δ f ∈ L) →
      ∀ y : F, IsAlgebraic L y → δ y ∈ IntermediateField.adjoin L {y}

def IsArtinGaloisExistsPred298 : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [IsAlgClosed C] [CharZero C] [Algebra C F]
    [Algebra C F'] [Algebra F F'] [IsScalarTower C F F'] [FiniteDimensional F F']
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∃ D' : Derivation C F' F', (∀ f : F, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
        ∀ f' : F', D' f' = 0 → ∃ c : C, algebraMap C F' c = f'

def ArtinGaloisStruct534 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) → D Q = D t * (4 * (P * Q - R)) →
      D R = D t * (6 * (P * R - Q ^ 2)) → e ^ 3 - 3 * Q * e + 2 * R = 0 →
        D e = D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)

def ArtinGaloisStruct238 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e0 e1 e2 : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) →
      D Q = D t * (4 * (P * Q - R)) → D R = D t * (6 * (P * R - Q ^ 2)) →
      e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 → e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 →
      e2 ^ 3 - 3 * Q * e2 + 2 * R = 0 → e0 ≠ e1 → e0 ≠ e2 → e1 ≠ e2 →
        artinGaloisDef_220 e0 e1 ≠ 0 ∧ artinGaloisDef_1544 e0 e1 e2 ≠ 0 ∧ artinGaloisDef_1544 e0 e1 e2 ≠ 1 ∧
        D t = AbelianHeightsNs446.a (artinGaloisDef_1544 e0 e1 e2) * artinGaloisDef_220 e0 e1 * D (artinGaloisDef_1544 e0 e1 e2) ∧
        D (artinGaloisDef_220 e0 e1) =
          -2 * AbelianHeightsNs446.a (artinGaloisDef_1544 e0 e1 e2) * artinGaloisDef_826 P e0 e1 e2 * artinGaloisDef_220 e0 e1 * D (artinGaloisDef_1544 e0 e1 e2) ∧
        D (artinGaloisDef_826 P e0 e1 e2) =
          -(1 / 2 + AbelianHeightsNs446.a (artinGaloisDef_1544 e0 e1 e2) * artinGaloisDef_826 P e0 e1 e2 ^ 2) * D (artinGaloisDef_1544 e0 e1 e2) ∧
        1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = matrix_det_prod_ne_zero_lem (artinGaloisDef_1544 e0 e1 e2)

def CardStruct52 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (ι : Type) [Fintype ι]
    (t l s r x : ι → F), (∀ i, l i ≠ 0) → (∀ i, l i ≠ 1) → (∀ i, x i = matrix_det_prod_ne_zero_lem (l i)) →
      artinGaloisDef_56 C (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r) ≤
        artinGaloisDef_56 C (Set.range t) + artinGaloisDef_56 C (Set.range x) + 2 * (Fintype.card ι : ℕ∞)

def ArtinGaloisStruct156 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) → ∀ L : IntermediateField C F,
      (∃ f ∈ L, D f ≠ 0) →
        (∃ lam : F →ₗ[L] L, artinGaloisDef_466 D L lam ≠ 0) ∧
          ∀ f : L, (∀ lam : F →ₗ[L] L, artinGaloisDef_466 D L lam f = 0) → ∃ c : C, algebraMap C L c = f

def ArtinGaloisStruct76 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra C K) (t' l s r : ι → K)
        (CoreArithmeticNs3580 : Set (Derivation C K K)),
        Std C K ι t' l s r CoreArithmeticNs3580 ∧
        artinGaloisDef_56 C (Set.univ : Set K) ≤
          artinGaloisDef_56 C (Set.range t) + artinGaloisDef_56 C (Set.range (mvpolyPolyDef_302 Q R)) + 2 * (Fintype.card ι : ℕ∞) ∧
        (∀ i k : ι, artinGaloisDef_56 C ({t' i, t' k} : Set K) = artinGaloisDef_56 C ({t i, t k} : Set F)) ∧
        (∀ i k : ι, artinGaloisDef_56 C ({mvpolyPolyDef_302 Q R i, mvpolyPolyDef_302 Q R k} : Set F) ≤ artinGaloisDef_56 C ({l i, l k} : Set K))

def ArtinGaloisStruct122 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → δ t = AbelianHeightsNs446.a l * s * δ l →
      δ s = -2 * AbelianHeightsNs446.a l * r * s * δ l → δ r = -(1 / 2 + AbelianHeightsNs446.a l * r ^ 2) * δ l →
        omega t l s r δ = 0

def ArtinGaloisStruct90 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ δ' : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      omega t l s r ⁅δ, δ'⁆ = (fun j => δ (omega t l s r δ' j)) - (fun j => δ' (omega t l s r δ j)) +
        matrix_linear_le_of_matrix_lem_2 (omega t l s r δ) (omega t l s r δ')

def DetStruct2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → (matrixDef_380 t s r).det = 1 / 2

def ArtinGaloisStruct522 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → artinGaloisDef_580 t s r ![t ^ 2, -2 * t, 1] = ![0, 0, s]

def ArtinGaloisStruct220 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      (matrixDef_380 t s r).map δ = δ l • (AbelianHeightsNs446.M.matrixDef_876 l * matrixDef_380 t s r) + matrixDef_380 t s r * matrixDef_764 (omega t l s r δ)

def ArtinGaloisStruct474 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K) (f : K)
    (δ δ' : Derivation C K K), omega t l s r (f • δ + δ') = f • omega t l s r δ + omega t l s r δ'

def CardStruct122 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (CoreArithmeticNs3580 : Set (Derivation C K K)),
    Std C K ι t l s r CoreArithmeticNs3580 → artinGaloisDef_56 C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      submoduleDef_30 C t l s r ≠ ⊤

def SubmoduleStruct58 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (CoreArithmeticNs3580 : Set (Derivation C K K)),
    Std C K ι t l s r CoreArithmeticNs3580 →
      submoduleDef_30 C t l s r = Submodule.span K (IsCoreArithmeticEqPred10 C K ι '' (submoduleDef C t l s r : Set (ι → Fin 3 → C)))

def ArtinGaloisStruct604 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (CoreArithmeticNs3580 : Set (Derivation C K K)),
    Std C K ι t l s r CoreArithmeticNs3580 → ∀ u ∈ submoduleDef C t l s r, ∀ v ∈ submoduleDef C t l s r, matrixDef_452 u v ∈ submoduleDef C t l s r

def CardStruct154 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (CoreArithmeticNs3580 : Set (Derivation C K K)),
    Std C K ι t l s r CoreArithmeticNs3580 → artinGaloisDef_56 C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      submoduleDef C t l s r ≠ ⊤

def MatrixLinearNs1934 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (CoreArithmeticNs3580 : Set (Derivation C K K)),
    Std C K ι t l s r CoreArithmeticNs3580 →
    submoduleDef_30 C t l s r = Submodule.span K (IsCoreArithmeticEqPred10 C K ι '' (submoduleDef C t l s r : Set (ι → Fin 3 → C))) →
      ∀ (i : ι) (q : Fin 3 → C), ∃ h ∈ submoduleDef C t l s r, h i = q

def ArtinGaloisNs2390 : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (ι : Type) [Fintype ι] (h : Submodule C (ι → Fin 3 → C)),
    (∀ u ∈ h, ∀ v ∈ h, matrixDef_452 u v ∈ h) → h ≠ ⊤ → (∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) →
      ∃ i k : ι, i ≠ k ∧ ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (matrix_linear_le_of_matrix_lem_2 p q) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i)

def PolynomialRingsNs1328 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (CoreArithmeticNs3580 : Set (Derivation C K K)),
    Std C K ι t l s r CoreArithmeticNs3580 →
    submoduleDef_30 C t l s r = Submodule.span K (IsCoreArithmeticEqPred10 C K ι '' (submoduleDef C t l s r : Set (ι → Fin 3 → C))) →
      ∀ i k : ι, i ≠ k → ∀ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (matrix_linear_le_of_matrix_lem_2 p q) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ q)) → (∀ u ∈ submoduleDef C t l s r, u k = θ (u i)) →
          artinGaloisDef_56 C ({t i, t k} : Set K) ≤ 1 ∧ artinGaloisDef_56 C ({l i, l k} : Set K) ≤ 1

def WittSubspaceWeightNs6 : Prop :=
  ArtinGaloisStruct486 → ArtinGaloisStruct204 → ArtinGaloisStruct516 → IsArtinGaloisLePred54 → IsMvpolyPolyIffPred16 → IsMvpolyPolyIdealEqPred20 → ArtinGaloisStruct136 → ArtinGaloisStruct612 → FinrankStruct8 → ArtinGaloisStruct246 → ArtinGaloisStruct88 → IsArtinGaloisExistsPred298 →
    ArtinGaloisStruct534 → ArtinGaloisStruct238 → CardStruct52 → ArtinGaloisStruct156 → ArtinGaloisStruct76 → ArtinGaloisStruct122 → ArtinGaloisStruct90 → DetStruct2 → ArtinGaloisStruct522 → ArtinGaloisStruct220 → ArtinGaloisStruct474 →
      CardStruct122 → SubmoduleStruct58 → ArtinGaloisStruct604 → CardStruct154 → MatrixLinearNs1934 → ArtinGaloisNs2390 → PolynomialRingsNs1328 → TensorLiouvilleNs66.ComplexAnalyticStruct14

theorem artin_galois_eq_lem_1670 (p q : Fin 3 → ℚ) : matrix_linear_le_of_matrix_lem_2 p q = PolynomialRingsNs360.I.matrix_linear_le_of_matrix_lem_2 p q := rfl

theorem artin_galois_eq_lem_1878 : matrix_linear_le_of_matrix_lem_2 (![1, 0, 0] : Fin 3 → ℚ) ![0, 1, 0] = ![1, 0, 0] ∧
    matrix_linear_le_of_matrix_lem_2 (![1, 0, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 2, 0] ∧
    matrix_linear_le_of_matrix_lem_2 (![0, 1, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

example : Prop := AbelianHeightsNs446.M.CoreArithmeticNs180 ∧ AbelianHeightsNs446.M.LinearRecurrenceNs110 ∧ AbelianHeightsNs446.G.IsWittSubspaceExistsPred164 ∧ AbelianHeightsNs446.G.IsWittSubspaceExistsPred158

end

end TensorLiouvilleNs66.S
