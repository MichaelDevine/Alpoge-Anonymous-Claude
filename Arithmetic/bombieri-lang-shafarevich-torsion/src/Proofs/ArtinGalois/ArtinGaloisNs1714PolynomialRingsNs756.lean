import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714MvpolyPolyAbs
import Proofs.PolynomialRings.MatrixLinearNs610ArtinGaloisNs220
import Proofs.ArtinGalois.ZHyp
import Proofs.ArtinGalois.PolynomialRingsNs1492MvpolyPolySum
import Proofs.CoreArithmetic.KSqrt2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714

open PolynomialRingsNs360 TensorLiouvilleNs66 MatrixLinearNs610 MvPolynomial Filter Topology
open TensorLiouvilleNs66.Z (IsArtinGaloisEqPred1350 WittSubspaceNs8 mvpolyPolyMvpolyDef_328)
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142)

noncomputable section

section
variable (K : Type) {F F' ι I : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
def PolynomialRingsNs756 (δ : ℕ) (y : ι → F) (S : Finset ι) : Prop :=
  ∃ G : MvPolynomial ι K, G ≠ 0 ∧ G.totalDegree ≤ δ ∧ (∀ i ∈ G.vars, i ∈ S) ∧ aeval y G = 0
def AbelianHeightsNs16 (δ z : ℕ) (y : ι → F) : Prop := ∀ S : Finset ι, S.card = z + 1 → PolynomialRingsNs756 K δ y S
def IsMvpolyPolyTotDegEqZeroPred4 (δ e : ℕ) (η : ι → F) (y : ι → F') : Prop :=
  (∀ G : MvPolynomial ι K, aeval η G = 0 → aeval y G = 0) ∧
  (∀ G : MvPolynomial ι K, G.totalDegree ≤ e → aeval y G = 0 → aeval η G = 0) ∧
  ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ PolynomialRingsNs756 K δ η S
variable {K}
def mvpolyPolyMvpolyDef_164 (t : I → F) (u : F) (m : Polynomial (MvPolynomial I K)) : F :=
  Polynomial.eval₂ (aeval t : MvPolynomial I K →ₐ[K] F).toRingHom u m
end

def MvpolyPolyStruct108 : Prop :=
  ∀ (K F I ι : Type) [Field K] [Field F] [Algebra K F] [Fintype I] [Fintype ι] (M δ : ℕ) (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I K)) (G : MvPolynomial ι K), Fintype.card I ≤ M → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → (∀ j, (m j).natDegree ≤ δ ∧ (∀ k, ((m j).coeff k).totalDegree ≤ δ) ∧ aeval t (m j).leadingCoeff ≠ 0 ∧
      mvpolyPolyMvpolyDef_164 t (η j) (m j) = 0) → G.totalDegree ≤ δ → aeval η G ≠ 0 → ∃ R : Polynomial (MvPolynomial I K),
        R.coeff 0 ≠ 0 ∧ (R.coeff 0).totalDegree ≤ δ ^ (2 * M + 4) ∧ mvpolyPolyMvpolyDef_164 t (aeval η G) R = 0

def IsCoreArithmeticExistsPred514 : Prop :=
  ∀ (K Ω F I ι : Type) [Field K] [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra K Ω] [Algebra K F] [Fintype ι]
    (t : I → Ω) (z : I → F) (y : ι → F) (m : ι → Polynomial (MvPolynomial I K)), AlgebraicIndependent K t →
    (∀ j, aeval z (m j).leadingCoeff ≠ 0 ∧ mvpolyPolyMvpolyDef_164 z (y j) (m j) = 0) → ∃ η : ι → Ω, (∀ j, mvpolyPolyMvpolyDef_164 t (η j) (m j) = 0) ∧
      ∀ G : MvPolynomial (I ⊕ ι) K, aeval (Sum.elim t η) G = 0 → aeval (Sum.elim z y) G = 0

def IsCardExistsPred114 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ), Countable K → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → ∃ (h_step_hyp_59176 : ℕ) (η : ι → ℂ), δ ≤ h_step_hyp_59176 ∧ h_step_hyp_59176 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ IsMvpolyPolyTotDegEqZeroPred4 K h_step_hyp_59176 (h_step_hyp_59176 ^ 2) η y

def IsMvpolyPolyAbsExistsPred4 : Prop :=
  ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [Algebra K F] [Fintype ι] (δ : ℕ) (η l : ι → F),
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ PolynomialRingsNs756 K δ η S) → (∀ G : MvPolynomial ι K, G.totalDegree ≤ δ →
      aeval η G = 0 → ∑ j, aeval η (pderiv j G) * l j = 0) → ∃ D : Derivation K F F, ∀ j, D (η j) = l j

def ArtinGaloisStruct224 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (F ι κ : Type) [Field F] [Algebra K F] [Fintype ι] [Fintype κ] (y l : ι → F) (w : κ → F),
    Countable K → (∀ G : MvPolynomial ι K, aeval y G = 0 → ∑ j, aeval y (pderiv j G) * l j = 0) →
    ∃ (E : IntermediateField K F) (φ : E →ₐ[K] ℂ) (D : Derivation K ℂ ℂ) (y' l' : ι → E) (w' : κ → E),
      (∀ j, y' j = y j ∧ l' j = l j ∧ D (φ (y' j)) = φ (l' j)) ∧ ∀ k, w' k = w k

def IsCardExistsPred80 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ) (D : Derivation K ℂ ℂ), Countable K →
    2 * Fintype.card ι ≤ M → M ≤ δ → 2 ≤ δ → ∃ (h_step_hyp_59176 : ℕ) (η : ι → ℂ) (D' : Derivation K ℂ ℂ), δ ≤ h_step_hyp_59176 ∧
      h_step_hyp_59176 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ IsMvpolyPolyTotDegEqZeroPred4 K h_step_hyp_59176 h_step_hyp_59176 (Sum.elim η fun i => D' (η i)) (Sum.elim y fun i => D (y i))

def IsArtinGaloisEqPred166 (D : ℂ → ℂ) (t P Q R : ℂ) : Prop :=
  Q ^ 3 ≠ R ^ 2 ∧ D P = D t * (P ^ 2 - Q) ∧ D Q = D t * (4 * (P * Q - R)) ∧ D R = D t * (6 * (P * R - Q ^ 2))

def IsSumIffPred26 : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (ι : Type) (f : ι → ℂ → ℂ) (A B : ι → MvPolynomial ι C),
    (∀ i, AnalyticAt ℂ (f i) 0 ∧ aeval (fun k => f k 0) (B i) ≠ 0 ∧ D (f i 0) = deriv (f i) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), deriv (f i) s * aeval (fun k => f k s) (B i) = aeval (fun k => f k s) (A i)) →
    ∀ H : MvPolynomial ι C, aeval (fun k => f k 0) H = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (fun k => f k s) H = 0

def MvpolyPolyAnalyticStruct4 : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C),
    (∀ i, D (t i) ≠ 0 ∧ IsArtinGaloisEqPred166 D (t i) (P i) (Q i) (R i)) → H ≠ 0 → G ≠ 0 → aeval t H = 0 → aeval (mvpolyPolyDef_302 Q R) G = 0 →
      ∃ N ≤ G.totalDegree, IsPolynomialRingsExistsPred266 N (mvpolyPolyDef_302 Q R 0) (mvpolyPolyDef_302 Q R 1)

structure MatrixLinearProductsNs {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)) : Prop where
  card_le_of_mvpoly_poly_lem_20 : Countable k
  artin_galois_exists_lem_488 : algebraicClosure ℚ ℂ ≤ k
  mem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i)
  sub : I ⊆ T1
  ne : I.Nonempty
  ind : AlgebraicIndependent k fun i : I => x i
  alg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (x '' (I : Set (Fin n)))) (x i)
  core_arithmetic_eq_lem_14846 : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, IsPolynomialRingsExistsPred266 N (x i) (x a)

def IsPolynomialRingsEqPred1598 : Prop :=
  ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), MatrixLinearProductsNs k x J T1 I →
    ∃ (D : Derivation k ℂ ℂ) (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n))
      (g : Fin n → Fin 4 → ℂ), (∀ G : MvPolynomial (Fin n) k, aeval (mvpolyPolyDef_302 Q R) G = 0 ↔ aeval x G = 0) ∧
      ∀ i, IsArtinGaloisEqPred166 D (t i) (P i) (Q i) (R i) ∧ (D (t i) = 0 ↔ i ∈ J) ∧ (∀ e, D (g i e) = 0) ∧ (i ∉ J →
        (∀ b, a i = some b → b ∈ T1 \ I) ∧ g i 2 * w (a i) + g i 3 ≠ 0 ∧
          t i * (g i 2 * w (a i) + g i 3) = g i 0 * w (a i) + g i 1)

def IsMvpolyPolyIffPred12 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : MvPolynomial (Fin 2) ℚ, Φ.totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] Φ = 0 ↔ IsPolynomialRingsExistsPred266 N x y

def IsDisjointCardExistsPred : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k → MatrixLinearProductsNs k x J T1 I → 2 ≤ δ →
    ∃ ξ : Fin n → ℂ, IsMvpolyPolyTotDegEqZeroPred4 K (δ ^ ex n) δ ξ x ∧ (∀ i a N, i ∉ J → IsPolynomialRingsExistsPred266 N (ξ i) (ξ a) → N ≤ δ ^ ex n) ∧
      ∀ S : Finset (Fin n), Disjoint S J → (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ IsPolynomialRingsExistsPred266 N (ξ i) (ξ a)) →
        S.card + mvpolyPolyIdealDef_142 K (fun i : J => ξ i) + I.card ≤ T1.card + mvpolyPolyIdealDef_142 K ξ

def FinitelyGeneratedOfDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (PolynomialRingsNs360.C.MatrixLinearNs972 t) ℂ), AlgebraicIndependent ℚ t ∧
    FiniteDimensional (PolynomialRingsNs360.C.MatrixLinearNs972 t) K₀ ∧ Module.finrank (PolynomialRingsNs360.C.MatrixLinearNs972 t) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def IsPolyMatrixDetFrequentlyPred {n : ℕ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (CoreArithmeticNs782 : Finset (Fin n)) (p : Fin n → ℂ) : Prop :=
  ∃ H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ), ∃ᶠ z in 𝓝[≠] p, TensorLiouvilleNs66.artinGaloisDef_534 z ∈ TensorLiouvilleNs66.IsMvpolyPolyAbsEqZeroPred2 PolynomialRingsNs1066 ∧
    ∃ (g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ), ∀ i, (g i).det ≠ 0 ∧
      g i 0 0 * z (a i) + g i 0 1 = z i * (g i 1 0 * z (a i) + g i 1 1) ∧ (i ∈ CoreArithmeticNs782 → g i 1 0 ≠ 0) ∧
      ∀ r s, (H i r s).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H i r s).evalEval t (g i r s) = 0

def IsMvpolyPolyMatrixExistsPred76 (ν : ℕ → ℕ) (h n₀ : ℕ) : Prop :=
  ∀ n ≤ n₀, ∀ (δ : ℕ) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (CoreArithmeticNs782 : Finset (Fin n)) (T : ℝ)
    (MatrixLinearNs1282 : Finset (Fin n → ℂ)), (∀ G ∈ PolynomialRingsNs1066, G.totalDegree ≤ δ) → 1 ≤ T →
    (∀ z ∈ MatrixLinearNs1282, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ IsMvpolyPolyPropPred20 PolynomialRingsNs1066 a CoreArithmeticNs782 g z) →
    (ν δ : ℝ) * T ^ ((1 : ℝ) / h) < (MatrixLinearNs1282.card : ℝ) → ∃ p ∈ MatrixLinearNs1282, IsPolyMatrixDetFrequentlyPred PolynomialRingsNs1066 a CoreArithmeticNs782 p

def artinGaloisDef_864 (z : ℂ) : Fin 4 → ℂ := ![2 * Real.pi * Complex.I * z / 12, EisensteinSeries.E2 (UpperHalfPlane.ofComplex z),
  ModularForm.E₄ (UpperHalfPlane.ofComplex z), ModularForm.E₆ (UpperHalfPlane.ofComplex z)]
def IsMatrixDetNeZeroPred8 {F : Type} [CommRing F] (y : Fin 4 → F) : Fin 4 → F :=
  ![1, y 1 ^ 2 - y 2, 4 * (y 1 * y 2 - y 3), 6 * (y 1 * y 3 - y 2 ^ 2)]

def IsMvpolyPolyMatrixEventuallyPred : Prop :=
  ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n × Fin 4) ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) → ∀ᶠ z in 𝓝[≠] p,
    (∀ j, eval (fun k => artinGaloisDef_864 (z k.1) k.2) (F j) = 0) → (Matrix.of fun j i => ∑ e,
      eval (fun k => artinGaloisDef_864 (z k.1) k.2) (pderiv (i, e) (F j)) * IsMatrixDetNeZeroPred8 (artinGaloisDef_864 (z i)) e).det = 0

def IsPolyEventuallyPred4 {ι : Type} [Fintype ι] (g : MatrixLinearNs2726.CoreArithmeticNs2252 ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → Polynomial (Polynomial ℝ), ∀ᶠ x in 𝓝 p, g x = 0 → (∃ t, ∀ l ∈ Λ,
    (H l).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H l).evalEval t (x l) = 0) → ∀ i, i ∉ Λ → x i = p i

def ArtinGaloisNs2300 {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} (K : MatrixLinearNs2726.ArtinGaloisNs950 c) (S : ℕ) (L : List (MatrixLinearNs2726.CoreArithmeticNs2252 ι)) (g : MatrixLinearNs2726.CoreArithmeticNs2252 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)) : Prop :=
  K.ok S L ∧ g ∈ MatrixLinearNs2726.W L ^ S ∧ 1 ≤ T ∧
    (∀ p, ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ S ∧ ∀ x, eval x F = g (Λ.piecewise x p)) ∧
    ∀ p ∈ P, g p = 0 ∧ (∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) ∧ ∀ p' ∈ P,
      (g (Λ.piecewise p' p) = 0 → IsPolyEventuallyPred4 g Λ (Λ.piecewise p' p)) ∧ ((∀ i, i ∉ Λ → p i = p' i) → p = p')

def IsCardEqZeroPred2 : Prop :=
  ∀ (c : ℕ) (K : MatrixLinearNs2726.ArtinGaloisNs950 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (MatrixLinearNs2726.CoreArithmeticNs2252 ι)) (g : MatrixLinearNs2726.CoreArithmeticNs2252 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), ArtinGaloisNs2300 K S L g Λ T P → ∀ p' ∈ P, (∀ p ∈ P, g (Λ.piecewise p' p) = 0) →
      P.card ≤ MatrixLinearNs2726.absDef_436 (c + 1) S

def IsMatrixLinearLePred112 : Prop :=
  ∀ (c : ℕ) (K : MatrixLinearNs2726.ArtinGaloisNs950 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (MatrixLinearNs2726.CoreArithmeticNs2252 ι)) (g : MatrixLinearNs2726.CoreArithmeticNs2252 ι)
    (Λ J : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), ArtinGaloisNs2300 K S L g Λ T P → S ≤ e → e ≤ 2 ^ (2 * S) → J ⊆ Λ →
    (∀ j ∈ Λ, j ∉ J → MatrixLinearNs2726.IsMvpolyPolyTotDegExistsPred24 ((2 * e) ^ S) (insert j J) P) → P.Nonempty →
      ∃ P', MatrixLinearNs2726.CoreArithmeticNs230 (MatrixLinearNs2726.absDef_436 (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P P' ∧
        (MatrixLinearNs2726.IsMvpolyPolyTotDegExistsPred24 ((2 * e) ^ S) J P' ∨ ∃ p' ∈ P', ∀ p ∈ P', g (Λ.piecewise p' p) = 0)

def IsCardLePred72 : Prop :=
  ∀ (c : ℕ) (K : MatrixLinearNs2726.ArtinGaloisNs950 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (MatrixLinearNs2726.CoreArithmeticNs2252 ι)) (g : MatrixLinearNs2726.CoreArithmeticNs2252 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), ArtinGaloisNs2300 K S L g Λ T P →
      (P.card : ℝ) ≤ MatrixLinearNs2726.absDef_436 (Λ.card + c + 11) S * T ^ (1 / (S : ℝ))

def nu_2 (n h δ : ℕ) : ℕ := absDef_436 (4 * n + 19) (8 * δ + h + 6 * n + 16)
def ArtinGaloisNs444 : Prop := ∀ n h : ℕ, 1 ≤ h → IsMvpolyPolyMatrixExistsPred76 (nu_2 n h) h n

def IsMvpolyPolyCardExistsPred6 : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ ℂ) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K)) (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n)
    (p : Fin n → ℂ), Countable K → (∀ i, 0 < (p i).im) → (∀ i ∈ CoreArithmeticNs782, a i = i) → (∀ i, i ∉ CoreArithmeticNs782 → a i ∈ T) →
    IsPolyMatrixDetFrequentlyPred (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 p → ∃ (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k ∧
      MatrixLinearProductsNs k x J T1 I ∧ T1.card + ((J \ CoreArithmeticNs782).image a).card ≤ I.card + T.card ∧ (∀ G ∈ PolynomialRingsNs1066, aeval x G = 0) ∧
      ∀ G : MvPolynomial (Fin n) K, aeval x G = 0 → aeval (TensorLiouvilleNs66.artinGaloisDef_534 p) G = 0

structure MatrixLinearNs104 (A B : ℕ) (ν : ℕ → ℕ) (n : ℕ) : Prop where
  one : 1 ≤ A
  abc : AbelianHeightsNs446.FinrankStruct54 A B
  mono : Monotone ν
  le : ∀ x, x ≤ ν x
  tensorPower : IsMvpolyPolyMatrixExistsPred76 ν (4 * ackermannBound B) n

def artinGaloisDef_1172 (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (2 * ackermannBound B)
def IsFinrankEqPred22 {n : ℕ} (X : ℕ) (x : Fin n → ℂ) : Prop := ∃ i k, ∃ N ≤ X, PolynomialRingsNs360.MatrixLinearNs100 N x i k

def CoreArithmeticNs234 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K)),
    MatrixLinearNs104 A B ν n → FinitelyGeneratedOfDegree D K → 2 ≤ δ → (∀ i, IsAlgebraic K (x i)) → IsArtinGaloisEqPred1350 x r → r < n →
    (∀ G ∈ PolynomialRingsNs1066, G.totalDegree ≤ δ ∧ aeval x G = 0) → IsFinrankEqPred22 ((4 * A * D * ν δ) ^ (2 * ackermannBound B)) x ∨
      ∃ (σ : ℂ →ₐ[K] ℂ) (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n) (p : Fin n → ℂ), T.card ≤ r ∧ WittSubspaceNs8 T CoreArithmeticNs782 a x ∧
        (∀ i, 0 < (p i).im) ∧ IsPolyMatrixDetFrequentlyPred (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 p ∧ TensorLiouvilleNs66.artinGaloisDef_534 p = fun i => σ (x i)

def Core (al : Prop) : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r v : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ), MatrixLinearNs104 A B ν n → FinitelyGeneratedOfDegree D K → 2 ≤ δ →
    (al → ∀ i, IsAlgebraic K (x i)) → AbelianHeightsNs16 K δ v x → IsArtinGaloisEqPred1350 x r → r + v < n + mvpolyPolyIdealDef_142 K x → IsFinrankEqPred22 (artinGaloisDef_1172 ν A B D n δ) x

def IsMvpolyPolyIdealExistsPred44 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), MatrixLinearNs104 A B ν n →
    FinitelyGeneratedOfDegree D K → 2 ≤ δ → p.IsPrime → q.IsPrime → p ≤ q → IsMvpolyPolyExistsPred94 K δ p → defect q < defect p →
      ∃ i k, ∃ N ≤ artinGaloisDef_1172 ν A B D n δ, (∀ y ∈ mvpolyPolyDef_1024 q, IsPolynomialRingsExistsPred266 N (y i) (y k)) ∧ ¬ ∀ y ∈ mvpolyPolyDef_1024 p, IsPolynomialRingsExistsPred266 N (y i) (y k)

def ArtinGaloisNs2186 {k ι : Type} [Field k] (K : Set k) (δ : ℕ) (S : Finset ι) (G : MvPolynomial ι k) : Prop :=
  G ≠ 0 ∧ G.totalDegree ≤ δ ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def MvpolyPolyIdealStruct106 : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] (n δ : ℕ) (K : Subfield k) (I : Finset ι) (G : ι → MvPolynomial ι k),
    Fintype.card ι ≤ n → n ≤ δ → 2 ≤ δ → (∀ j, j ∉ I → ArtinGaloisNs2186 K δ (insert j I) (G j)) →
    ∃ (R : ι → MvPolynomial ι k) (Qs : Finset (Ideal (MvPolynomial ι k))), Qs.card ≤ δ ^ n ∧
      (∀ j, ArtinGaloisNs2186 K δ I (R j) ∧ (j ∉ I → ∀ x, eval x (R j) ≠ 0 → {u | eval (Function.update x j u) (G j) = 0}.Finite)) ∧
      (∀ q' ∈ Qs, q'.IsPrime ∧ (∀ j, j ∉ I → G j ∈ q') ∧ (∀ F ∈ q', F.vars ⊆ I → F = 0) ∧ ∀ e F, δ ≤ e →
        ArtinGaloisNs2186 K e Finset.univ F → F ∉ q' → ∃ R' ∈ q' ⊔ Ideal.span {F}, ArtinGaloisNs2186 K (e ^ (2 * n + 4)) I R') ∧
      ∀ q : Ideal (MvPolynomial ι k), q.IsPrime → (∀ j, j ∉ I → G j ∈ q) → (∃ j, R j ∈ q) ∨ ∃ q' ∈ Qs, q' ≤ q

def IsMvpolyPolyIdealExistsPred136 : Prop :=
  ∀ (n δ : ℕ) (K : IntermediateField ℚ ℂ) (f : ℕ → ℕ) (𝒬 : Set (Ideal (MvPolynomial (Fin n) ℂ))), n ≤ δ → 2 ≤ δ →
    Monotone f → (∀ x, x ≤ f x) → (∀ q ∈ 𝒬, q.IsPrime) →
    (∀ e q', δ ≤ e → q'.IsPrime → IsMvpolyPolyExistsPred94 K e q' → ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f e ∧
      (∀ F ∈ Fs, ArtinGaloisNs2186 (K : Set ℂ) (f e) Finset.univ F ∧ F ∉ q') ∧ ∀ q ∈ 𝒬, q' < q → ∃ F ∈ Fs, F ∈ q) →
    𝒬.Finite ∧ 𝒬.ncard ≤ ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 ∧
      ∀ q ∈ 𝒬, IsMvpolyPolyExistsPred94 K ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) q

def IsMvpolyPolyIdealExistsPred32 : Prop :=
  ∀ (A B n e D : ℕ) (K : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B → FinitelyGeneratedOfDegree D K →
    1 ≤ e → q.IsPrime → IsMvpolyPolyExistsPred94 K e q → (∀ i c, IsCM c → (∀ x ∈ mvpolyPolyDef_1024 q, x i = c) → ArtinGaloisNs2718 ((2 * A * D * e) ^ ackermannBound B : ℕ) c) ∧
      ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ mvpolyPolyDef_1024 q, ¬ IsCM (x i)) → (∀ x ∈ mvpolyPolyDef_1024 q, IsPolynomialRingsExistsPred266 N (x i) (x k)) →
        N ≤ (2 * A * D * e) ^ ackermannBound B

def core_arithmetic_prop_lem_1306 (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (ackermannBound B * 2 ^ (n + 10))

def IsMvpolyPolyIdealLePred18 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)), MatrixLinearNs104 A B ν n →
    FinitelyGeneratedOfDegree D K → n ≤ δ → 2 ≤ δ → IsMvpolyPolyAbsExistsPred30 K δ p → FewOptimal K ((core_arithmetic_prop_lem_1306 ν A B D n)^[n + 2] δ) p

structure MatrixLinearNs2264 : Prop where
  rel : MvpolyPolyStruct108
  lift : IsCoreArithmeticExistsPred514
  val_fld_3408 : MvpolyPolyStruct108 → IsCoreArithmeticExistsPred514 → IsCardExistsPred114
  mvpoly_poly_ideal_eq_zero_lem_10 : IsMvpolyPolyAbsExistsPred4
  emb : IsMvpolyPolyAbsExistsPred4 → ArtinGaloisStruct224
  val_fld_4636 : IsMvpolyPolyAbsExistsPred4 → IsCardExistsPred114 → IsCardExistsPred80
  sumDef_528 : IsSumIffPred26
  rat : IsSumIffPred26 → MvpolyPolyAnalyticStruct4
  log : ArtinGaloisStruct224 → IsMvpolyPolyIffPred12 → IsPolynomialRingsEqPred1598
  phi : IsMvpolyPolyIffPred12
  wz : IsCardExistsPred80 → MvpolyPolyAnalyticStruct4 → IsPolynomialRingsEqPred1598 → IsMvpolyPolyIffPred12 → IsDisjointCardExistsPred
  polynomial_rings_eq_lem_2166 : IsDisjointCardExistsPred → IsMvpolyPolyIffPred12 → IsMvpolyPolyIdealExistsPred54
  fork : MvpolyPolyStruct108 → IsCoreArithmeticExistsPred514 → MvpolyPolyIdealStruct106
  IsAbelianHeightsLePred24 : MatrixLinearNs2726.ArtinGaloisStruct436 → MatrixLinearNs2726.LinIndepAbsStruct → IsCardEqZeroPred2
  low : MatrixLinearNs2726.ArtinGaloisStruct436 → MatrixLinearNs2726.IsMatrixLinearEqPred12 → MvpolyPolyIdealStruct106 → IsMatrixLinearLePred112
  card_le_of_mvpoly_poly_lem_20 : MatrixLinearNs2726.ArtinGaloisStruct436 → IsCardEqZeroPred2 → IsMatrixLinearLePred112 → IsCardLePred72
  tensorPower : MatrixLinearNs2726.ArtinGaloisStruct436 → MatrixLinearNs610.K.IsMatrixLinearEqPred602 → IsCardLePred72 → ArtinGaloisNs444
  fin : IsMvpolyPolyMatrixEventuallyPred
  acc : ArtinGaloisStruct224 → MvpolyPolyAnalyticStruct4 → IsMvpolyPolyIffPred12 → IsMvpolyPolyMatrixEventuallyPred → IsMvpolyPolyCardExistsPred6
  linear_recurrence_eq_lem_500 : MatrixLinearNs392 → ArtinGaloisNs1842 → CoreArithmeticNs234
  linear_recurrence_eq_lem_844 : CoreArithmeticNs234 → IsMvpolyPolyCardExistsPred6 → IsDisjointCardExistsPred → IsMvpolyPolyIffPred12 → Core True
  linear_recurrence_eq_lem_486 : Core True → Core False
  matrix_linear_le_lem_2040 : Core False → IsMvpolyPolyIdealExistsPred44
  tree : MvpolyPolyIdealStruct106 → IsMvpolyPolyIdealExistsPred136
  matrix_linear_prop_of_submodule_bij_lem : ArtinGaloisNs1842 → IsMvpolyPolyIdealExistsPred32
  top : IsMvpolyPolyIdealExistsPred136 → IsMvpolyPolyIdealExistsPred44 → IsMvpolyPolyIffPred12 → IsMvpolyPolyIdealExistsPred32 → IsMvpolyPolyIdealLePred18
  num : ArtinGaloisNs444 → IsMvpolyPolyIdealLePred18 → IsMvpolyPolyIdealLePred14

theorem matrix_linear_prop_lem_2180 (l : MatrixLinearNs2264) : IsMvpolyPolyIdealExistsPred54 ∧ (MatrixLinearNs2726.ArtinGaloisStruct436 → MatrixLinearNs2726.LinIndepAbsStruct → MatrixLinearNs2726.IsMatrixLinearEqPred12 → MatrixLinearNs610.K.IsMatrixLinearEqPred602 → MatrixLinearNs392 → ArtinGaloisNs1842 → ArtinGaloisNs444 ∧ IsMvpolyPolyIdealLePred14) :=
  have e := l.emb l.mvpoly_poly_ideal_eq_zero_lem_10
  have r := l.rat l.sumDef_528
  have w := l.wz (l.val_fld_4636 l.mvpoly_poly_ideal_eq_zero_lem_10 (l.val_fld_3408 l.rel l.lift)) r (l.log e l.phi) l.phi
  have f := l.fork l.rel l.lift
  ⟨l.polynomial_rings_eq_lem_2166 w l.phi, fun al polynomial_rings_eq_lem_3886 hy IsDerivExistsPred14 h7 lo =>
    have p := l.tensorPower al IsDerivExistsPred14 (l.card_le_of_mvpoly_poly_lem_20 al (l.IsAbelianHeightsLePred24 al polynomial_rings_eq_lem_3886) (l.low al hy f))
    ⟨p, l.num p (l.top (l.tree f) (l.matrix_linear_le_lem_2040 (l.linear_recurrence_eq_lem_486 (l.linear_recurrence_eq_lem_844 (l.linear_recurrence_eq_lem_500 h7 lo) (l.acc e r l.phi l.fin) w l.phi))) l.phi (l.matrix_linear_prop_of_submodule_bij_lem lo))⟩⟩

end

end ArtinGaloisNs1714
