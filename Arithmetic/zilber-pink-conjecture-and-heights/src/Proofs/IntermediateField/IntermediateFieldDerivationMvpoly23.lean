import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank3
import Proofs.Convex.ConvexMvpolyPoly
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly38
import Proofs.Galois.GaloisIntermediateFieldNumberField12
import Proofs.Topology.ComplexContinuousSqrt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786

open aux_sym_1422 aux_sym_2662 AuxNs1566 MvPolynomial Filter Topology
open aux_sym_2662.Z (complexDef_406 AuxNs38 intermediateFieldMvpolyAlgHomDef_8)
open AuxNs4326 (aux_sym_7125)

noncomputable section

section
variable (K : Type) {F F' ι I : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
def aux_sym_3505 (δ : ℕ) (y : ι → F) (S : Finset ι) : Prop :=
  ∃ G : MvPolynomial ι K, G ≠ 0 ∧ G.totalDegree ≤ δ ∧ (∀ i ∈ G.vars, i ∈ S) ∧ aeval y G = 0
def AuxStruct23 (δ z : ℕ) (y : ι → F) : Prop := ∀ S : Finset ι, S.card = z + 1 → aux_sym_3505 K δ y S
def mvpolyFinsetAevalDef_13 (δ e : ℕ) (η : ι → F) (y : ι → F') : Prop :=
  (∀ G : MvPolynomial ι K, aeval η G = 0 → aeval y G = 0) ∧
  (∀ G : MvPolynomial ι K, G.totalDegree ≤ e → aeval y G = 0 → aeval η G = 0) ∧
  ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ aux_sym_3505 K δ η S
variable {K}
def aux_sym_4379 (t : I → F) (u : F) (m : Polynomial (MvPolynomial I K)) : F :=
  Polynomial.eval₂ (aeval t : MvPolynomial I K →ₐ[K] F).toRingHom u m
end

def auxDef_3761 : Prop :=
  ∀ (K F I ι : Type) [Field K] [Field F] [Algebra K F] [Fintype I] [Fintype ι] (M δ : ℕ) (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I K)) (G : MvPolynomial ι K), Fintype.card I ≤ M → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → (∀ j, (m j).natDegree ≤ δ ∧ (∀ k, ((m j).coeff k).totalDegree ≤ δ) ∧ aeval t (m j).leadingCoeff ≠ 0 ∧
      aux_sym_4379 t (η j) (m j) = 0) → G.totalDegree ≤ δ → aeval η G ≠ 0 → ∃ R : Polynomial (MvPolynomial I K),
        R.coeff 0 ≠ 0 ∧ (R.coeff 0).totalDegree ≤ δ ^ (2 * M + 4) ∧ aux_sym_4379 t (aeval η G) R = 0

def auxDef_13956 : Prop :=
  ∀ (K Ω F I ι : Type) [Field K] [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra K Ω] [Algebra K F] [Fintype ι]
    (t : I → Ω) (z : I → F) (y : ι → F) (m : ι → Polynomial (MvPolynomial I K)), AlgebraicIndependent K t →
    (∀ j, aeval z (m j).leadingCoeff ≠ 0 ∧ aux_sym_4379 z (y j) (m j) = 0) → ∃ η : ι → Ω, (∀ j, aux_sym_4379 t (η j) (m j) = 0) ∧
      ∀ G : MvPolynomial (I ⊕ ι) K, aeval (Sum.elim t η) G = 0 → aeval (Sum.elim z y) G = 0

def auxDef_11151 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ), Countable K → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → ∃ (h_step_52365 : ℕ) (η : ι → ℂ), δ ≤ h_step_52365 ∧ h_step_52365 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ mvpolyFinsetAevalDef_13 K h_step_52365 (h_step_52365 ^ 2) η y

def auxDef_1437 : Prop :=
  ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [Algebra K F] [Fintype ι] (δ : ℕ) (η l : ι → F),
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ aux_sym_3505 K δ η S) → (∀ G : MvPolynomial ι K, G.totalDegree ≤ δ →
      aeval η G = 0 → ∑ j, aeval η (pderiv j G) * l j = 0) → ∃ D : Derivation K F F, ∀ j, D (η j) = l j

def auxDef_4593 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (F ι κ : Type) [Field F] [Algebra K F] [Fintype ι] [Fintype κ] (y l : ι → F) (w : κ → F),
    Countable K → (∀ G : MvPolynomial ι K, aeval y G = 0 → ∑ j, aeval y (pderiv j G) * l j = 0) →
    ∃ (E : IntermediateField K F) (φ : E →ₐ[K] ℂ) (D : Derivation K ℂ ℂ) (y' l' : ι → E) (w' : κ → E),
      (∀ j, y' j = y j ∧ l' j = l j ∧ D (φ (y' j)) = φ (l' j)) ∧ ∀ k, w' k = w k

def intermediateFieldDerivationComplexDef_3 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ) (D : Derivation K ℂ ℂ), Countable K →
    2 * Fintype.card ι ≤ M → M ≤ δ → 2 ≤ δ → ∃ (h_step_52365 : ℕ) (η : ι → ℂ) (D' : Derivation K ℂ ℂ), δ ≤ h_step_52365 ∧
      h_step_52365 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ mvpolyFinsetAevalDef_13 K h_step_52365 h_step_52365 (Sum.elim η fun i => D' (η i)) (Sum.elim y fun i => D (y i))

def auxDef_1317 (D : ℂ → ℂ) (t P Q R : ℂ) : Prop :=
  Q ^ 3 ≠ R ^ 2 ∧ D P = D t * (P ^ 2 - Q) ∧ D Q = D t * (4 * (P * Q - R)) ∧ D R = D t * (6 * (P * R - Q ^ 2))

def auxDef_11301 : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (ι : Type) (f : ι → ℂ → ℂ) (A B : ι → MvPolynomial ι C),
    (∀ i, AnalyticAt ℂ (f i) 0 ∧ aeval (fun k => f k 0) (B i) ≠ 0 ∧ D (f i 0) = deriv (f i) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), deriv (f i) s * aeval (fun k => f k s) (B i) = aeval (fun k => f k s) (A i)) →
    ∀ H : MvPolynomial ι C, aeval (fun k => f k 0) H = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (fun k => f k s) H = 0

def auxDef_4220 : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C),
    (∀ i, D (t i) ≠ 0 ∧ auxDef_1317 D (t i) (P i) (Q i) (R i)) → H ≠ 0 → G ≠ 0 → aeval t H = 0 → aeval (auxDef_2825 Q R) G = 0 →
      ∃ N ≤ G.totalDegree, complexDef_349 N (auxDef_2825 Q R 0) (auxDef_2825 Q R 1)

structure AuxNs11 {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)) : Prop where
  aux_sym_4293 : Countable k
  aux_sym_5581 : algebraicClosure ℚ ℂ ≤ k
  mem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i)
  sub : I ⊆ T1
  ne : I.Nonempty
  ind : AlgebraicIndependent k fun i : I => x i
  alg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (x '' (I : Set (Fin n)))) (x i)
  aux_sym_6453 : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, complexDef_349 N (x i) (x a)

def auxDef_13449 : Prop :=
  ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), AuxNs11 k x J T1 I →
    ∃ (D : Derivation k ℂ ℂ) (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n))
      (g : Fin n → Fin 4 → ℂ), (∀ G : MvPolynomial (Fin n) k, aeval (auxDef_2825 Q R) G = 0 ↔ aeval x G = 0) ∧
      ∀ i, auxDef_1317 D (t i) (P i) (Q i) (R i) ∧ (D (t i) = 0 ↔ i ∈ J) ∧ (∀ e, D (g i e) = 0) ∧ (i ∉ J →
        (∀ b, a i = some b → b ∈ T1 \ I) ∧ g i 2 * w (a i) + g i 3 ≠ 0 ∧
          t i * (g i 2 * w (a i) + g i 3) = g i 0 * w (a i) + g i 1)

def auxDef_5472 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : MvPolynomial (Fin 2) ℚ, Φ.totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] Φ = 0 ↔ complexDef_349 N x y

def auxDef_2668 : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k → AuxNs11 k x J T1 I → 2 ≤ δ →
    ∃ ξ : Fin n → ℂ, mvpolyFinsetAevalDef_13 K (δ ^ ex n) δ ξ x ∧ (∀ i a N, i ∉ J → complexDef_349 N (ξ i) (ξ a) → N ≤ δ ^ ex n) ∧
      ∀ S : Finset (Fin n), Disjoint S J → (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ complexDef_349 N (ξ i) (ξ a)) →
        S.card + aux_sym_7125 K (fun i : J => ξ i) + I.card ≤ T1.card + aux_sym_7125 K ξ

def AuxNs317 (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (aux_sym_1422.C.aux_sym_3604 t) ℂ), AlgebraicIndependent ℚ t ∧
    FiniteDimensional (aux_sym_1422.C.aux_sym_3604 t) K₀ ∧ Module.finrank (aux_sym_1422.C.aux_sym_3604 t) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def mvpolyPolyMatrixDef_2 {n : ℕ} (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (aux_sym_1951 : Finset (Fin n)) (p : Fin n → ℂ) : Prop :=
  ∃ H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ), ∃ᶠ z in 𝓝[≠] p, aux_sym_2662.aux_sym_3524 z ∈ aux_sym_2662.mvpolyComplexFinsetDef_5 aux_sym_4881 ∧
    ∃ (g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ), ∀ i, (g i).det ≠ 0 ∧
      g i 0 0 * z (a i) + g i 0 1 = z i * (g i 1 0 * z (a i) + g i 1 1) ∧ (i ∈ aux_sym_1951 → g i 1 0 ≠ 0) ∧
      ∀ r s, (H i r s).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H i r s).evalEval t (g i r s) = 0

def mvpolyMatrixComplexDef_29 (ν : ℕ → ℕ) (h n₀ : ℕ) : Prop :=
  ∀ n ≤ n₀, ∀ (δ : ℕ) (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (aux_sym_1951 : Finset (Fin n)) (T : ℝ)
    (aux_sym_4990 : Finset (Fin n → ℂ)), (∀ G ∈ aux_sym_4881, G.totalDegree ≤ δ) → 1 ≤ T →
    (∀ z ∈ aux_sym_4990, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ mvpolyMatrixDetDef_2 aux_sym_4881 a aux_sym_1951 g z) →
    (ν δ : ℝ) * T ^ ((1 : ℝ) / h) < (aux_sym_4990.card : ℝ) → ∃ p ∈ aux_sym_4990, mvpolyPolyMatrixDef_2 aux_sym_4881 a aux_sym_1951 p

def aux_sym_5721 (z : ℂ) : Fin 4 → ℂ := ![2 * Real.pi * Complex.I * z / 12, EisensteinSeries.E2 (UpperHalfPlane.ofComplex z),
  ModularForm.E₄ (UpperHalfPlane.ofComplex z), ModularForm.E₆ (UpperHalfPlane.ofComplex z)]
def aux_sym_9299 {F : Type} [CommRing F] (y : Fin 4 → F) : Fin 4 → F :=
  ![1, y 1 ^ 2 - y 2, 4 * (y 1 * y 2 - y 3), 6 * (y 1 * y 3 - y 2 ^ 2)]

def auxDef_5734 : Prop :=
  ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n × Fin 4) ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) → ∀ᶠ z in 𝓝[≠] p,
    (∀ j, eval (fun k => aux_sym_5721 (z k.1) k.2) (F j) = 0) → (Matrix.of fun j i => ∑ e,
      eval (fun k => aux_sym_5721 (z k.1) k.2) (pderiv (i, e) (F j)) * aux_sym_9299 (aux_sym_5721 (z i)) e).det = 0

def polyEventuallyNhdsDef {ι : Type} [Fintype ι] (g : AuxNs6402.aux_sym_6047 ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → Polynomial (Polynomial ℝ), ∀ᶠ x in 𝓝 p, g x = 0 → (∃ t, ∀ l ∈ Λ,
    (H l).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H l).evalEval t (x l) = 0) → ∀ i, i ∉ Λ → x i = p i

def AuxStruct249 {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} (K : AuxNs6402.AuxNs2220 c) (S : ℕ) (L : List (AuxNs6402.aux_sym_6047 ι)) (g : AuxNs6402.aux_sym_6047 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)) : Prop :=
  K.ok S L ∧ g ∈ AuxNs6402.W L ^ S ∧ 1 ≤ T ∧
    (∀ p, ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ S ∧ ∀ x, eval x F = g (Λ.piecewise x p)) ∧
    ∀ p ∈ P, g p = 0 ∧ (∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) ∧ ∀ p' ∈ P,
      (g (Λ.piecewise p' p) = 0 → polyEventuallyNhdsDef g Λ (Λ.piecewise p' p)) ∧ ((∀ i, i ∉ Λ → p i = p' i) → p = p')

def auxDef_5086 : Prop :=
  ∀ (c : ℕ) (K : AuxNs6402.AuxNs2220 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (AuxNs6402.aux_sym_6047 ι)) (g : AuxNs6402.aux_sym_6047 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), AuxStruct249 K S L g Λ T P → ∀ p' ∈ P, (∀ p ∈ P, g (Λ.piecewise p' p) = 0) →
      P.card ≤ AuxNs6402.aux_sym_8248 (c + 1) S

def auxDef_9967 : Prop :=
  ∀ (c : ℕ) (K : AuxNs6402.AuxNs2220 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (AuxNs6402.aux_sym_6047 ι)) (g : AuxNs6402.aux_sym_6047 ι)
    (Λ J : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), AuxStruct249 K S L g Λ T P → S ≤ e → e ≤ 2 ^ (2 * S) → J ⊆ Λ →
    (∀ j ∈ Λ, j ∉ J → AuxNs6402.auxDef_7513 ((2 * e) ^ S) (insert j J) P) → P.Nonempty →
      ∃ P', AuxNs6402.AuxNs445 (AuxNs6402.aux_sym_8248 (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P P' ∧
        (AuxNs6402.auxDef_7513 ((2 * e) ^ S) J P' ∨ ∃ p' ∈ P', ∀ p ∈ P', g (Λ.piecewise p' p) = 0)

def auxDef_8018 : Prop :=
  ∀ (c : ℕ) (K : AuxNs6402.AuxNs2220 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (AuxNs6402.aux_sym_6047 ι)) (g : AuxNs6402.aux_sym_6047 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), AuxStruct249 K S L g Λ T P →
      (P.card : ℝ) ≤ AuxNs6402.aux_sym_8248 (Λ.card + c + 11) S * T ^ (1 / (S : ℝ))

def aux_sym_344 (n h δ : ℕ) : ℕ := aux_sym_8248 (4 * n + 19) (8 * δ + h + 6 * n + 16)
def aux_sym_1448 : Prop := ∀ n h : ℕ, 1 ≤ h → mvpolyMatrixComplexDef_29 (aux_sym_344 n h) h n

def intermediateFieldMvpolyComplexDef : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ ℂ) (aux_sym_4881 : Finset (MvPolynomial (Fin n) K)) (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n)
    (p : Fin n → ℂ), Countable K → (∀ i, 0 < (p i).im) → (∀ i ∈ aux_sym_1951, a i = i) → (∀ i, i ∉ aux_sym_1951 → a i ∈ T) →
    mvpolyPolyMatrixDef_2 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 p → ∃ (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k ∧
      AuxNs11 k x J T1 I ∧ T1.card + ((J \ aux_sym_1951).image a).card ≤ I.card + T.card ∧ (∀ G ∈ aux_sym_4881, aeval x G = 0) ∧
      ∀ G : MvPolynomial (Fin n) K, aeval x G = 0 → aeval (aux_sym_2662.aux_sym_3524 p) G = 0

structure AuxNs327 (A B : ℕ) (ν : ℕ → ℕ) (n : ℕ) : Prop where
  one : 1 ≤ A
  abc : aux_sym_8266.numberFieldFinrankDef_51 A B
  mono : Monotone ν
  le : ∀ x, x ≤ ν x
  aux_sym_9569 : mvpolyMatrixComplexDef_29 ν (4 * aux_sym_10288 B) n

def aux_sym_7894 (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (2 * aux_sym_10288 B)
def aux_decl_789 {n : ℕ} (X : ℕ) (x : Fin n → ℂ) : Prop := ∃ i k, ∃ N ≤ X, aux_sym_1422.AuxNs297 N x i k

def AuxNs452 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (aux_sym_4881 : Finset (MvPolynomial (Fin n) K)),
    AuxNs327 A B ν n → AuxNs317 D K → 2 ≤ δ → (∀ i, IsAlgebraic K (x i)) → complexDef_406 x r → r < n →
    (∀ G ∈ aux_sym_4881, G.totalDegree ≤ δ ∧ aeval x G = 0) → aux_decl_789 ((4 * A * D * ν δ) ^ (2 * aux_sym_10288 B)) x ∨
      ∃ (σ : ℂ →ₐ[K] ℂ) (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n) (p : Fin n → ℂ), T.card ≤ r ∧ AuxNs38 T aux_sym_1951 a x ∧
        (∀ i, 0 < (p i).im) ∧ mvpolyPolyMatrixDef_2 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 p ∧ aux_sym_2662.aux_sym_3524 p = fun i => σ (x i)

def Core (al : Prop) : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r v : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ), AuxNs327 A B ν n → AuxNs317 D K → 2 ≤ δ →
    (al → ∀ i, IsAlgebraic K (x i)) → AuxStruct23 K δ v x → complexDef_406 x r → r + v < n + aux_sym_7125 K x → aux_decl_789 (aux_sym_7894 ν A B D n δ) x

def aux_sym_3143 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), AuxNs327 A B ν n →
    AuxNs317 D K → 2 ≤ δ → p.IsPrime → q.IsPrime → p ≤ q → mvpolyComplexDef_10 K δ p → aux_sym_3781 q < aux_sym_3781 p →
      ∃ i k, ∃ N ≤ aux_sym_7894 ν A B D n δ, (∀ y ∈ mvpolyIdealComplexDef_50 q, complexDef_349 N (y i) (y k)) ∧ ¬ ∀ y ∈ mvpolyIdealComplexDef_50 p, complexDef_349 N (y i) (y k)

def aux_sym_7508 {k ι : Type} [Field k] (K : Set k) (δ : ℕ) (S : Finset ι) (G : MvPolynomial ι k) : Prop :=
  G ≠ 0 ∧ G.totalDegree ≤ δ ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def mvpolyIdealSubfieldDef_2 : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] (n δ : ℕ) (K : Subfield k) (I : Finset ι) (G : ι → MvPolynomial ι k),
    Fintype.card ι ≤ n → n ≤ δ → 2 ≤ δ → (∀ j, j ∉ I → aux_sym_7508 K δ (insert j I) (G j)) →
    ∃ (R : ι → MvPolynomial ι k) (Qs : Finset (Ideal (MvPolynomial ι k))), Qs.card ≤ δ ^ n ∧
      (∀ j, aux_sym_7508 K δ I (R j) ∧ (j ∉ I → ∀ x, eval x (R j) ≠ 0 → {u | eval (Function.update x j u) (G j) = 0}.Finite)) ∧
      (∀ q' ∈ Qs, q'.IsPrime ∧ (∀ j, j ∉ I → G j ∈ q') ∧ (∀ F ∈ q', F.vars ⊆ I → F = 0) ∧ ∀ e F, δ ≤ e →
        aux_sym_7508 K e Finset.univ F → F ∉ q' → ∃ R' ∈ q' ⊔ Ideal.span {F}, aux_sym_7508 K (e ^ (2 * n + 4)) I R') ∧
      ∀ q : Ideal (MvPolynomial ι k), q.IsPrime → (∀ j, j ∉ I → G j ∈ q) → (∃ j, R j ∈ q) ∨ ∃ q' ∈ Qs, q' ≤ q

def intermediateFieldMvpolyIdealDef_8 : Prop :=
  ∀ (n δ : ℕ) (K : IntermediateField ℚ ℂ) (f : ℕ → ℕ) (𝒬 : Set (Ideal (MvPolynomial (Fin n) ℂ))), n ≤ δ → 2 ≤ δ →
    Monotone f → (∀ x, x ≤ f x) → (∀ q ∈ 𝒬, q.IsPrime) →
    (∀ e q', δ ≤ e → q'.IsPrime → mvpolyComplexDef_10 K e q' → ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f e ∧
      (∀ F ∈ Fs, aux_sym_7508 (K : Set ℂ) (f e) Finset.univ F ∧ F ∉ q') ∧ ∀ q ∈ 𝒬, q' < q → ∃ F ∈ Fs, F ∈ q) →
    𝒬.Finite ∧ 𝒬.ncard ≤ ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 ∧
      ∀ q ∈ 𝒬, mvpolyComplexDef_10 K ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) q

def intermediateFieldMvpolyIdealDef_3 : Prop :=
  ∀ (A B n e D : ℕ) (K : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B → AuxNs317 D K →
    1 ≤ e → q.IsPrime → mvpolyComplexDef_10 K e q → (∀ i c, complexDef_637 c → (∀ x ∈ mvpolyIdealComplexDef_50 q, x i = c) → AuxNs5915 ((2 * A * D * e) ^ aux_sym_10288 B : ℕ) c) ∧
      ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ mvpolyIdealComplexDef_50 q, ¬ complexDef_637 (x i)) → (∀ x ∈ mvpolyIdealComplexDef_50 q, complexDef_349 N (x i) (x k)) →
        N ≤ (2 * A * D * e) ^ aux_sym_10288 B

def aux_sym_3818 (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (aux_sym_10288 B * 2 ^ (n + 10))

def intermediateFieldMvpolyIdealDef_7 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)), AuxNs327 A B ν n →
    AuxNs317 D K → n ≤ δ → 2 ≤ δ → complexDef_231 K δ p → AuxNs1384 K ((aux_sym_3818 ν A B D n)^[n + 2] δ) p

structure AuxNs5464 : Prop where
  rel : auxDef_3761
  lift : auxDef_13956
  aux_sym_5751 : auxDef_3761 → auxDef_13956 → auxDef_11151
  aux_sym_3864 : auxDef_1437
  emb : auxDef_1437 → auxDef_4593
  fld_2033 : auxDef_1437 → auxDef_11151 → intermediateFieldDerivationComplexDef_3
  aux_sym_8814 : auxDef_11301
  rat : auxDef_11301 → auxDef_4220
  log : auxDef_4593 → auxDef_5472 → auxDef_13449
  phi : auxDef_5472
  wz : intermediateFieldDerivationComplexDef_3 → auxDef_4220 → auxDef_13449 → auxDef_5472 → auxDef_2668
  aux_sym_3431 : auxDef_2668 → auxDef_5472 → auxDef_4500
  fork : auxDef_3761 → auxDef_13956 → mvpolyIdealSubfieldDef_2
  aux_sym_2745 : AuxNs6402.auxDef_9491 → AuxNs6402.auxDef_9754 → auxDef_5086
  low : AuxNs6402.auxDef_9491 → AuxNs6402.auxDef_313 → mvpolyIdealSubfieldDef_2 → auxDef_9967
  aux_sym_4293 : AuxNs6402.auxDef_9491 → auxDef_5086 → auxDef_9967 → auxDef_8018
  aux_sym_9569 : AuxNs6402.auxDef_9491 → AuxNs1566.K.aux_sym_3765 → auxDef_8018 → aux_sym_1448
  fin : auxDef_5734
  acc : auxDef_4593 → auxDef_4220 → auxDef_5472 → auxDef_5734 → intermediateFieldMvpolyComplexDef
  aux_sym_5555 : AuxNs1124 → AuxNs4084 → AuxNs452
  aux_sym_9236 : AuxNs452 → intermediateFieldMvpolyComplexDef → auxDef_2668 → auxDef_5472 → Core True
  aux_sym_5336 : Core True → Core False
  aux_sym_9003 : Core False → aux_sym_3143
  tree : mvpolyIdealSubfieldDef_2 → intermediateFieldMvpolyIdealDef_8
  aux_sym_9851 : AuxNs4084 → intermediateFieldMvpolyIdealDef_3
  top : intermediateFieldMvpolyIdealDef_8 → aux_sym_3143 → auxDef_5472 → intermediateFieldMvpolyIdealDef_3 → intermediateFieldMvpolyIdealDef_7
  num : aux_sym_1448 → intermediateFieldMvpolyIdealDef_7 → intermediateFieldMvpolyFinrankDef_4

theorem aux_lem_28438 (l : AuxNs5464) : auxDef_4500 ∧ (AuxNs6402.auxDef_9491 → AuxNs6402.auxDef_9754 → AuxNs6402.auxDef_313 → AuxNs1566.K.aux_sym_3765 → AuxNs1124 → AuxNs4084 → aux_sym_1448 ∧ intermediateFieldMvpolyFinrankDef_4) :=
  have e := l.emb l.aux_sym_3864
  have r := l.rat l.aux_sym_8814
  have w := l.wz (l.fld_2033 l.aux_sym_3864 (l.aux_sym_5751 l.rel l.lift)) r (l.log e l.phi) l.phi
  have f := l.fork l.rel l.lift
  ⟨l.aux_sym_3431 w l.phi, fun al aux_sym_5923 hy aux_sym_7980 h7 lo =>
    have p := l.aux_sym_9569 al aux_sym_7980 (l.aux_sym_4293 al (l.aux_sym_2745 al aux_sym_5923) (l.low al hy f))
    ⟨p, l.num p (l.top (l.tree f) (l.aux_sym_9003 (l.aux_sym_5336 (l.aux_sym_9236 (l.aux_sym_5555 h7 lo) (l.acc e r l.phi l.fin) w l.phi))) l.phi (l.aux_sym_9851 lo))⟩⟩

end

end AuxNs3786
