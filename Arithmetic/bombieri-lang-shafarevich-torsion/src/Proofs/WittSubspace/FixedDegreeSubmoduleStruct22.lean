import Proofs.WittSubspace.FixedDegreeSubmoduleStruct84

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

def SubmoduleStruct22 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → CoreArithmeticNs114 𝒪 𝓡 𝓕 len

def PolynomialRingsNs1490 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι]
  (P : MatrixLinearNs166 K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, absDef_436 p b l ≤ d * p ^ m) → P ∈ IsSubmoduleAbsLePred p _ K 1 d

def CoreArithmeticNs1162 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
  (I : CombinatoricsGraphNs4 fun _ : ι => m + 1), deg_ne_lem p 1 I = (∑ l, absDef_436 p I l : ℕ) / (p : ℝ) ^ m

def IsPrimeLePred114 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : MatrixLinearNs166 K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → IsWittCoeffProdExistsPred p m K Q D k e ε N →
    IsWittCoeffProdExistsPred p m K Q D k' e ε N

def WittSubspaceNs1110 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : ArtinGaloisNs1088 p ι S) (ν : Matrix ι κ (WittVector p S)) (w : η → WittVector p S)
  (Q : MatrixLinearNs166 K (m + 1) ι) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1), Q ∈ IsSubmoduleAbsLePred p _ K 1 d → (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) →
  (∀ l k, ArtinGaloisNs544 p K (m + 1) w c (ν l k)) → (mvpolyPolyDerivDef_50 p m x ν Q).coeff I ∈ wittSubmoduleWittDef_2 p K (m + 1) w (c * d : ℕ)

def MatrixLinearNs2252 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S] [Algebra K S]
  (n k k' : ℕ) (r : ArtinGaloisNs1088 p κ S) (e : κ' → κ), k ≤ k' → submodulePrimeDef_6 p K n k (r ∘ e) ≤ submodulePrimeDef_6 p K n k' r


structure WittSubspaceNs422.WittMvpolyStruct {s r : ℕ} {φ : Type} (P : WittSubspaceNs422 s r φ) (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
    (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  matrix_linear_le_lem_2140 : P.CoreArithmeticNs2644 W T θ g
  degree_lt : D + 1 ≤ T
  measurableDef_6 : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  val_fld_1034 : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  prime_eq_lem_28 : IsWittMvpolyPropPred10 p m K ρ D W θ Q
  val_iff_lem_182 : IsWittMvpolyPropPred4 p m ρ θ g Q
  mvpolyPolyDerivDef_32 : IsWittMvpolyPolyLePred10 p m B (T - 1) Q
  convex_measure_eq_zero_lem_160 : P.MatrixLinearNs364 z D W T e t
  units : P.WittSubspaceNs36 z (IsWittExistsPred p m K w g)
  val_fld_2242 : IsWittExistsPred p m K w g (wittMvpolyPolyDef_6 p K z.x (matrixDetDerivDef ρ))
  elements : P.IsWittSubspaceEqPred6 z (ArtinGaloisNs544 p K (m + 1) w g)

namespace WittSubspaceNs422
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : WittSubspaceNs422 s r φ) (z : CoreArithmeticNs64 s r φ R)
def matrixDef_68 (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.matrixDef_10 z j l k
def artin_galois_eq_lem_7100 (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse (z.u (P.shape f).real))
def WittSubspaceNs516 (p m T j : ℕ) (I : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ absDef_436 p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, absDef_436 p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * absDef_436 p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end WittSubspaceNs422

def wittPrimeDef_2 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (P : WittSubspaceNs422 s r φ) (z : CoreArithmeticNs64 s r φ (WittVector p S)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.WittSubspaceNs516 p m T j I ∧ (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z j) Q).coeff I = c}

def submoduleWittMvpolyDef_6 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : CoreArithmeticNs64 s r φ (WittVector p S)) :
    Submodule K S :=
  submodulePrimeDef_6 p K (m + 1) k (primePrimeDef (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def wittSubspaceDef_514 (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def wittSubspaceDef_168 (m D n : ℕ) : ℕ := wittSubspaceDef_514 m D n * ((n - 1) * (D + 1) + 1)


def IsWittMvpolyPolyLePred32 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : WittSubspaceNs422 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
  (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (I : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1),
  P.WittMvpolyStruct p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  AbelianHeightsNs112 p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, absDef_436 p I i + P.y s * p ^ m < r * T * p ^ m →
  (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z s) Q).coeff I ∈
    (𝔅 ⊔ submoduleWittMvpolyDef_6 p m k ρ z) * wittSubmoduleWittDef_2 p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def IsWittMvpolyPolyLePred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : WittSubspaceNs422 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
  (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1),
  P.WittMvpolyStruct p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  AbelianHeightsNs112 p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).artin_galois_exists_lem_16 D W * p ^ m) * (mvpolyPolyDerivDef_50 p m z.x (P.artin_galois_eq_lem_7100 z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      wittSubmoduleWittDef_2 p K (m + 1) (P.wittSubspaceDef_20 z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def IsWittMvpolyPolyLePred6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : WittSubspaceNs422 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
  (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ),
  P.WittMvpolyStruct p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  AbelianHeightsNs112 p m Γ θ' z.x Q 𝔅 → (∀ I : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, absDef_436 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z j) Q).coeff I ∈ 𝔅) →
  ∀ I : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, absDef_436 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (mvpolyPolyDerivDef_50 p m z.x (P.artin_galois_eq_lem_7100 z j f) Q).coeff I ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def IsWittMvpolyPolyLePred20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : WittSubspaceNs422 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
  (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1),
  P.WittMvpolyStruct p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  AbelianHeightsNs112 p m Γ θ' z.x Q 𝔅 → (∀ I' : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, absDef_436 p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, absDef_436 p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * absDef_436 p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      wittSubmoduleWittDef_2 p K (m + 1) (P.wittSubspaceDef_20 z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)


def IsWittMvpolyPolyExistsPred62 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : WittSubspaceNs422 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
  (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)), P.WittMvpolyStruct p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.matrixDef_68 z j = 1 ∧ P.matrixDef_68 z j * M = 1 ∧
    ∀ i l, ArtinGaloisNs544 p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def IsWittMvpolyPolyLePred42 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : WittSubspaceNs422 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
  (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ), P.WittMvpolyStruct p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  wittPrimeDef_2 p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, absDef_436 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z j) Q).coeff I ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def IsWittMvpolyPolyLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : WittSubspaceNs422 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
  (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.WittMvpolyStruct p m D W T θ B e t g K S η ρ Q z w →
  Γ = wittSubspaceDef_514 m D (s + r) → θ' ≤ wittSubspaceDef_168 m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  wittPrimeDef_2 p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  AbelianHeightsNs112 p m Γ (θ' + 1) z.x Q (𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def ConvexMeasureNs1282 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : WittSubspaceNs422 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
  (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1)) (f : φ), P.WittMvpolyStruct p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → AbelianHeightsNs112 p m Γ θ' z.x Q (𝔄 * wittSubmoduleWittDef_2 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → wittPrimeDef_2 p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  wittPrimeDef_2 p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      wittSubmoduleWittDef_2 p K (m + 1) (P.wittSubspaceDef_20 z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ submoduleWittMvpolyDef_6 p m k ρ z) * wittSubmoduleWittDef_2 p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) : Submodule K S) : Set S)

def IsWittMvpolyPolyExistsPred46 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : WittSubspaceNs422 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
  (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.WittMvpolyStruct p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → AbelianHeightsNs112 p m (wittSubspaceDef_514 m D (s + r)) (wittSubspaceDef_168 m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      wittSubmoduleWittDef_2 p K (m + 1) (P.wittSubspaceDef_20 z none f) k ⊔ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w k) ∧
    ∃ y ∈ wittSubmoduleWittDef_2 p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def WittSubspaceNs326 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → IsWittMvpolyPolyLePred48 → MatrixLinearNs1548 → PolynomialRingsNs1490 → MatrixLinearNs2252 → IsWittMvpolyPolyLePred32
def WittSubspaceNs978 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → IsWittSubmoduleMatrixLePred2 → IsPrimeLePred114 → PolynomialRingsNs1490 → IsWittMvpolyPolyLePred4
def WittSubspaceNs110 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs2118 → MatrixLinearNs532 → IsWittMvpolyPolyLePred6
def WittSubspaceNs1042 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs2118 → IsWittSubmoduleMatrixLePred → IsWittPrimeCoeffNeZeroPred12 → PolynomialRingsNs1490 →
  IsWittMvpolyPolyLePred4 → IsWittMvpolyPolyLePred6 → IsWittMvpolyPolyLePred20
def IsWittSubspaceEqPred568 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → IsWittMvpolyPolyExistsPred62
def WittSubspaceNs1146 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs2118 → MatrixLinearNs532 → IsWittMvpolyPolyExistsPred62 → IsWittMvpolyPolyLePred42
def MatrixLinearNs560 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs2118 → IsPrimeEqPred118 → PolynomialRingsNs1490 → IsWittMvpolyPolyExistsPred62 → IsWittMvpolyPolyLePred
def WittSubspaceNs852 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → IsWittSubmoduleMatrixLePred → PolynomialRingsNs1490 → IsWittMvpolyPolyLePred32 → IsWittMvpolyPolyLePred20 → IsWittMvpolyPolyLePred42 →
  ConvexMeasureNs1282
def WittSubspaceNs458 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs1162 → ∀ G, CoreArithmeticNs2342 G → IsWittMvpolyPolyExistsPred46 G
def WittSubspaceSpacesNs : Prop := SubmoduleStruct22 → CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs1490 → WittSubspaceNs1110 → MatrixLinearNs2252 →
  CoreArithmeticNs1162 → ConvexMeasureNs1282 → IsWittMvpolyPolyLePred → ∀ G, IsWittMvpolyPolyExistsPred46 G → IsMvpolyPolyPrimeExistsPred82 G

end Arithmetic2.FixedDegree
