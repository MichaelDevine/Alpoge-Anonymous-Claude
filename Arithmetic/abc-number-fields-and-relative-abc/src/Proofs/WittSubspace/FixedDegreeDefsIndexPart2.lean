import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2
import Proofs.CoreArithmetic.FixedDegreeAbcRelativeFixed

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]
def index (Γ : ℕ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v => p ^ v.1.2 * (Γ - 2 * v.1.2)) I
def mvpolyPolyDerivDef_50 [Fintype κ] (x : ArtinGaloisNs1088 p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : MatrixLinearNs166 K (m + 1) ι) :
    CoreArithmeticNs16 S fun _ : κ => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) + ∑ k,
      WittVector.map C (ν l k) * threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S k) Q
def AbelianHeightsNs112 (Γ θ : ℕ) (x : ArtinGaloisNs1088 p ι S) (Q : MatrixLinearNs166 K (m + 1) ι) (𝔅 : Submodule K S) : Prop :=
  ∀ I, index p m Γ I < θ * p ^ m → (shift p m x Q).coeff I ∈ 𝔅
def IsWittExistsPred (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (c : ℕ)
    (a : WittVector p S) : Prop :=
  ArtinGaloisNs544 p K (m + 1) w c a ∧ ∃ a', a * a' = 1 ∧ ArtinGaloisNs544 p K (m + 1) w c a'
def IsWittMvpolyPolyLePred10 (B T : ℕ) (Q : MatrixLinearNs166 K (m + 1) ι) : Prop := ∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
  ∀ I ∈ (mvpolyPolyDerivDef_50 p m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q).support,
    absDef_436 p I () ≤ T * p ^ m
def IsWittMvpolyPropPred4 {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ k : ℕ)
    (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E ≤ k, (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (matrixDetDerivDef ρ)).coeff
      0 ^ (E * p ^ m) * Q ∈
    IsConvexMeasureLePred100 p K (m + 1) θ k (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * IsSubmoduleAbsLePred
        p _ K 1 k
end Defs

def WittSubspaceNs392 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ]
    [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y B : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → B ≤ 2 ^ l → y + 4 ≤ l →
  (g + 1) * (3 * l + δ + 10 * g + 30) ≤ 2 ^ y →
    ∃ Q, IsWittMvpolyPropPred10 p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10))
        (card ν * (l - y - 4)) Q ∧
      IsWittMvpolyPropPred4 p (2 ^ l) ρ (card ν * (l - y - 4))
          (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) Q ∧
      IsWittMvpolyPolyLePred10 p (2 ^ l) B (l + g * (10 * g + 15 + y)) Q

def PolynomialRingsNs2118 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ : ℕ) (K κ μ : Type) [Field K] [CharP K p]
    [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ], 2 * m ≤ Γ → ∃ M : (CombinatoricsGraphNs4 fun _ : κ => m + 1) →
      (CombinatoricsGraphNs4 fun _ : μ => m + 1) → MatrixLinearNs166 K (m + 1) (κ × μ),
    (∀ I' I, ∀ b ∈ (M I' I).support, (∀ i, ∑ k, absDef_436 p b (i, k) = absDef_436 p I' i) ∧
        (∀ k, ∑ i, absDef_436 p b (i, k) = absDef_436 p I k) ∧
      index p m Γ I' + 2 * Finsupp.weight (fun v => v.1.2 * p ^ v.1.2) b ≤ index p m Γ I) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (a : Matrix κ μ (WittVector p S))
        (I : CombinatoricsGraphNs4 fun _ : μ => m + 1),
      (∀ (ι : Type) (x : ArtinGaloisNs1088 p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : MatrixLinearNs166 K (m + 1) ι),
        (mvpolyPolyDerivDef_50 p m x (ν * a) Q).coeff I =
          ∑ I' ∈ (mvpolyPolyDerivDef_50 p m x ν Q).support,
              (mvpolyPolyDerivDef_50 p m x ν Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)) ∧
      ∀ (x : ArtinGaloisNs1088 p κ S) (Q : MatrixLinearNs166 K (m + 1) κ), (mvpolyPolyDerivDef_50 p m x a Q).coeff I =
        ∑ I' ∈ (shift p m x Q).support, (shift p m x Q).coeff I' * ev K _ (fun q => a q.1 q.2)
            (M I' I)

def CoreArithmeticNs160 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S κ : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (Φ : ℤ → Submodule K S) (ω : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ), Monotone Φ → (1 : S) ∈ Φ 0 →
  (∀ a b, Φ a * Φ b ≤ Φ (a + b)) →
  let N : ℤ → WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  (∀ γ a b, N γ a → N γ b → N γ (a + b) ∧ N γ (-a)) ∧
      (∀ γ γ' a b, N γ a → N γ' b → N (γ + γ') (a * b)) ∧
    ∀ (ι : Type) (γ : ι → ℤ) (η : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : κ => m + 1)), (∀ l, N (γ l) (η l)) →
      ∀ (I' : CombinatoricsGraphNs4 fun _ : ι => m + 1) I, (ev K _ η (monomial I' 1)).coeff I ∈
        Φ (Finsupp.weight ω I - Finsupp.weight
            (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I')

def MvpolyPolyMatrixStruct54 : Prop := ∀ (A ι : Type) [CommRing A] [Fintype ι] [DecidableEq ι]
    (Φ : ℕ → AddSubgroup A) (c t : ℕ)
  (h : ι → MvPolynomial ι A) (B : Matrix ι ι A), Monotone Φ → (1 : A) ∈ Φ 0 →
  (∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) →
      (∀ i, (h i).coeff 0 = 0 ∧ ∀ a, (h i).coeff a ∈ Φ c) →
  (∀ i j, B i j ∈ Φ c) → B * (Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)) = 1 →
    ∃ g : ι → MvPolynomial ι A, ∀ i, (g i).coeff 0 = 0 ∧
        (∀ a, (g i).coeff a ∈ Φ (3 * c * a.degree)) ∧
      (∀ a ∈ (aeval g (h i) - X i).support, t < a.degree) ∧ ∀ a ∈ (aeval h (g i) - X i).support,
          t < a.degree

def MvpolyPolyCardStruct46 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (A : Finset K) (d t : ℕ)
    (f : MvPolynomial ι K),
  f.totalDegree ≤ d → card ι * d < A.card * t →
  (∀ a : ι → K, (∀ l, a l ∈ A) → ∀ b ∈ (aeval (fun l => C (a l) + X l) f :
      MvPolynomial ι K).support, t ≤ b.degree) → f = 0

def IsWittSubmoduleMatrixLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ B T d c : ℕ) (K S ι κ η : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq κ] (Q : MatrixLinearNs166 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι S)
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) (k : κ), 2 * m ≤
      Γ → B < p →
  2 * card ι * d < B → Q ∈ IsSubmoduleAbsLePred p _ K 1 d → IsWittMvpolyPolyLePred10 p m B T Q →
      (∀ l a, ArtinGaloisNs544 p K (m + 1) w c (ν l a)) →
  AbelianHeightsNs112 p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m → (T + 1) * p ^ m ≤ absDef_436 p I k →
    (mvpolyPolyDerivDef_50 p m x ν Q).coeff I ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w (c * d : ℕ)

def IsWittMvpolyPolyLePred48 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (𝔅 : Submodule K S)
  (I : CombinatoricsGraphNs4 fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ IsSubmoduleAbsLePred p _ K 1 k → IsWittMvpolyPropPred4 p m ρ t k Q →
      (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l) ∧ ∀ a, ArtinGaloisNs544 p K (m + 1) w c (v l a)) →
  IsWittExistsPred p m K w c (wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)) → AbelianHeightsNs112 p m Γ θ x Q 𝔅 →
      index p m Γ I < (θ + 1) * p ^ m →
  ∑ a ∈ Aᶜ, absDef_436 p I a + 3 * p ^ m ≤ t * p ^ m → (mvpolyPolyDerivDef_50 p m x v Q).coeff I ∈
    (𝔅 ⊔ submodulePrimeDef_6 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (wittMvpolyPolyDef_6 p K x (ρ i.1)) fun a => ∑ l, wittMvpolyPolyDef_6 p K x (pderiv l (ρ i.1)) * v l a) *
      wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def IsWittSubmoduleMatrixLePred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ)
      (x u' t : ArtinGaloisNs1088 p ι S) (u : WittVector p S)
  (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S)
  (𝔅 : Submodule K S)
  (I : CombinatoricsGraphNs4 fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k →
      Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
  IsWittCoeffProdExistsPred p m K Q D k e ε N → (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) →
      (∀ l, t l * u' l = u ^ ε) →
  (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) →
  (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) → IsWittExistsPred p m K w c u →
  (∀ l, IsWittExistsPred p m K w c (x l)) → (∀ i, ArtinGaloisNs544 p K (m + 1) w c (y i)) → AbelianHeightsNs112 p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m → u.coeff 0 ^ ((N + δ) * p ^ m) * (mvpolyPolyDerivDef_50 p m x v Q).coeff I ∈
    Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} *
      wittSubmoduleWittDef_2 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def IsWittPrimeCoeffNeZeroPred12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y G s : ℕ) (K S : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (I : CombinatoricsGraphNs4 fun _ : Fin N × Fin N => m + 1), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
      (∀ q, q.2 < q.1 → b q = 0) →
  (∀ k, σ k ≤ s) → 2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
      (∀ i, ∑ k, absDef_436 p I (i, k) ≤ T * p ^ m) →
  (∀ k, ∑ i, absDef_436 p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, absDef_436 p I (i, k) + y * p ^ m →
  ∑ k, σ k * ∑ i, absDef_436 p I (i, k) + s * p ^ m ≤ G * p ^ m →
    v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I 1) ∈
      Submodule.span K {(∏ i : Fin N with j ≤ i.val,
          (b (i, i)).coeff 0) ^ ((T - 2 * y - 1) * p ^ m)} *
        wittSubmoduleWittDef_2 p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b) (G + N * T : ℕ)

def CoreArithmeticNs2342 (G : ℕ → ℕ → ℕ) : Prop := ∀ m d : ℕ, ∃ e ≤ G m d, ∀ (p : ℕ) [Fact p.Prime], G m d < p →
  ∀ (K S ι : Type) [Field K] [CharP K p] [Infinite K] [CommRing S] [Algebra K S] [Fintype ι]
      [DecidableEq ι]
    (Q : MatrixLinearNs166 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι S) (𝔅 : Submodule K S) (l : ι) (t : ℕ), Q ≠ 0 →
        (∀ a ∈ Q.support, ∀ i, absDef_436 p a i ≤ d * p ^ m) →
    (∀ I, deg_ne_lem p 1 I ≤ ((card ι - 1) * d + 1 : ℕ) → (shift p m x Q).coeff I ∈ 𝔅) →
    (x l).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(x l).coeff 0 ^ ((e + t) * p ^ m)} *
      wittSubmoduleWittDef_2 p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((x l).coeff 0))
          (G m d * (t + 1) : ℕ) ⊔
      𝔅 * wittSubmoduleWittDef_2 p K (m + 1) x (G m d * (t + 1) : ℕ)

def IsWittSubspaceEqPred710 : Prop := IsComputableCardExistsPred → IsWittMvpolyPolyExistsPred18 → WittSubspaceNs392
def WittSubspaceMainNs6 : Prop := CoreArithmeticNs160 → PolynomialRingsNs2118
def IsWittSubspaceEqPred1000 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs2118 → MvpolyPolyCardStruct46 → IsWittSubmoduleMatrixLePred
def IsWittSubspaceEqPred686 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → PolynomialRingsNs2118 → MvpolyPolyMatrixStruct54 →
    IsWittMvpolyPolyLePred48
def IsWittSubspaceEqPred1500 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → PolynomialRingsNs2118 → IsWittSubmoduleMatrixLePred2
def WittSubspaceNs1142 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → IsCoreArithmeticLePred296 → (∀ a, IsMvpolyPolyPrimeExistsPred68 a (artinGaloisDef_40 a 1)) →
  CoreArithmeticNs2342 fun m d => artinGaloisDef_40 (m + 2) 2 d

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm
open Arithmetic2.One (lead MatrixStruct32 MatrixSumStruct2 wittSubspaceDef_38)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht)
open Fintype (card)

structure WittSubspaceNs8 (ι : Type) where
  kind : Fin 3
  real : Bool
  e : ι → ℤ
  i₀ : ι

def WittSubspaceNs8.IsLinearRecurrenceEqZeroPred {ι : Type} (κ : WittSubspaceNs8 ι) (W : ℕ) : Prop :=
  (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
def WittSubspaceNs8.artin_galois_exists_lem_16 {ι : Type} [Fintype ι] (κ : WittSubspaceNs8 ι) (D W : ℕ) : ℕ :=
  ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] κ.kind

structure WittSubspaceNs422 (s r : ℕ) (φ : Type) where
  j₁ : ℕ
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  σ : ℕ → Fin (s + r) → ℕ
  y : ℕ → ℕ
  G : ℕ → ℕ
  shape : φ → WittSubspaceNs8 (Fin s ⊕ Fin r)
  l₁ : Fin s ⊕ Fin r

structure CoreArithmeticNs64 (s r : ℕ) (φ R : Type) where
  x : Fin s ⊕ Fin r → R
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) R
  u : Bool → R
  v : Bool → R
  u' : φ → Fin s ⊕ Fin r → R
  t : φ → Fin s ⊕ Fin r → R
  y : Fin (s + 1) → φ → Option (Fin s ⊕ Fin r) × Fin (s + r) → R
  b : Fin (s + 1) → φ → Fin (s + r) × Fin (s + r) → R
  β : Option (Fin (s + 1)) → φ → R

abbrev ArtinGaloisNs64 (s r : ℕ) : Type := ((Option (Fin s ⊕ Fin r) ⊕ (Fin s ⊕ Fin r)) ⊕ Option
    (Fin s ⊕ Fin r) × Fin (s + r)) ⊕
  Option (Fin (s + r) × Fin (s + r))

namespace WittSubspaceNs422
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : WittSubspaceNs422 s r φ) (z : CoreArithmeticNs64 s r φ R)
def matrixDef_10 (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k =>
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then z.ν l ⟨k, h.2⟩ else if l = P.π j k then 1 else 0
def wittSubspaceDef_20 (j : Option (Fin (s + 1))) (f : φ) : ArtinGaloisNs64 s r → R :=
  Sum.elim (Sum.elim (Sum.elim (fun o => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f))
      (z.y (j.getD 0) f))
    fun o => o.elim (z.v (P.shape f).real) (z.b (j.getD 0) f)
def MatrixLinearNs364 (D W T e t : ℕ) : Prop := z.v false = 1 ∧ ∀ f,
    let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
  (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
    z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
  z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e) ∧ ∀ j : Fin (s + 1),
    (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
    (∀ l k, u * v ^ P.σ j k * P.matrixDef_10 z j l k =
      ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)) ∧
    z.β (some j) f * u ^ κ.artin_galois_exists_lem_16 D W * v ^ P.G j =
      (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
          z.b j f (i, i)) ^ (T - 2 * P.y j - 1)
def WittSubspaceNs36 (q : R → Prop) : Prop := (∀ l, q (z.x l)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧ ∀ j :
    Fin (s + 1),
  q ((P.matrixDef_10 z j).submatrix finSumFinEquiv.symm id).det ∧ ∀ f i, q (z.b j f (i, i))
def IsWittSubspaceEqPred6 (q : R → Prop) : Prop := (∀ l, q (z.x l) ∧ ∀ k, q (z.ν l k)) ∧
    (∀ a, q (z.u a) ∧ q (z.v a)) ∧
  ∀ j f i, q (P.wittSubspaceDef_20 z j f i)
def CoreArithmeticNs2644 (W T θ g : ℕ) : Prop := 1 ≤ P.j₁ ∧ P.j₁ ≤ s ∧ r * T + 3 ≤ θ + P.y s ∧
    (∀ f, (P.shape f).IsLinearRecurrenceEqZeroPred W) ∧
  (∀ j, P.G j ≤ g ∧ ∀ k, P.σ j k ≤ g) ∧
  (∀ k : Fin (s + r), P.j₁ ≤ k → (k : ℕ) < s → T * ∑ i,
      P.σ (k + 1) i + Finset.univ.sup (P.σ (k + 1)) +
    P.y (k + 1) * P.σ (k + 1) k ≤ P.G (k + 1) + P.y k * P.σ (k + 1) k) ∧
  ∃ a, (∀ k : Fin (s + r), (k : ℕ) < P.j₁ → a ≤ P.σ P.j₁ k) ∧
    T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a ≤ P.G P.j₁ + T * a
end WittSubspaceNs422

def primePrimeDef {s r : ℕ} {φ R : Type} [CommRing R] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) R)
    (z : CoreArithmeticNs64 s r φ R)
    (i : Fin r × Option (Fin s)) : R :=
  i.2.elim (eval z.x (ρ i.1)) fun a => ∑ l, eval z.x (pderiv l (ρ i.1)) * (z.x l * z.ν l a)

def IsMvpolyPolyPrimeExistsPred82 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1),
    ∀ (s r W T θ B t g : ℕ) (φ : Type) (P : WittSubspaceNs422 s r φ),
  P.CoreArithmeticNs2644 W T θ g → D + 1 ≤ T → 2 * (s + r) ^ 2 * (D + 1) < B →
      m + s + r + W + T + B + t + G m (D + 1) ≤ g →
  ∃ len ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3, ∃ lin_indep_exists_lem : ℕ → Option (Fin (s + 1)),
    (∀ a j, lin_indep_exists_lem a = some j → P.j₁ ≤ j.val) ∧ ∀ (p : ℕ) [Fact p.Prime], g < p →
    ∀ (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S]
      (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K))
      (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r))
      (z : CoreArithmeticNs64 s r φ (WittVector p S)) (w : η → WittVector p S), (∀ i, (ρ i).totalDegree ≤ g) →
      IsWittMvpolyPropPred10 p m K ρ D W θ Q → IsWittMvpolyPropPred4 p m ρ θ g Q → IsWittMvpolyPolyLePred10 p m B (T - 1) Q →
          P.MatrixLinearNs364 z D W T e t →
      P.WittSubspaceNs36 z (IsWittExistsPred p m K w g) → IsWittExistsPred p m K w g (wittMvpolyPolyDef_6 p K z.x (matrixDetDerivDef ρ)) →
      P.IsWittSubspaceEqPred6 z (ArtinGaloisNs544 p K (m + 1) w g) → ∀ k ≥ (g + 2) ^ 100, CoreArithmeticNs114 (wittSubmoduleWittDef_2 p K (m + 1) w k)
        (submodulePrimeDef_6 p K (m + 1) k (primePrimeDef (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z))
        (fun a f => Submodule.span K {(z.β (lin_indep_exists_lem a) f).coeff 0 ^ p ^ m} * wittSubmoduleWittDef_2 p K (m + 1)
            (P.wittSubspaceDef_20 z (lin_indep_exists_lem a) f) k) len

def IsWittSubspaceExistsPred248 : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : WittSubspaceNs422 s r φ)
    (𝓛 : PolynomialRingsNs116 (Fin s) r),
  P.CoreArithmeticNs2644 W T θ g → 𝓛.PolynomialRingsNs10 g → s + r + D + W + T + e + t + card φ ≤ g →
  ∃ (ι : Type) (_ : Fintype ι) (𝒜 : WittSubspaceSystemNs 𝓛.γ ι (ArtinGaloisNs64 s r) φ (Option (Fin (s + 1)))
      (Fin r × Option (Fin s))),
    card ι ≤ (card φ + 1) * (s + r + 2) ^ 3 ∧ 𝒜.PolynomialRingsNs10 ((g + 2) ^ 20) ∧
    (∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ι → R) (E : R), abelianHeightsDef_36 c x 𝒜.D * E = 1 →
      let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧ a =
          E * abelianHeightsDef_36 c x A
      let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
      ∃ z : CoreArithmeticNs64 s r φ R, P.MatrixLinearNs364 z D W T e t ∧ P.WittSubspaceNs36 z q' ∧
          q' (eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i))) ∧
        P.IsWittSubspaceEqPred6 z q ∧ (∀ j f, z.β j f = E * abelianHeightsDef_36 c x (𝒜.β j f) ∧ ∀ i, P.wittSubspaceDef_20 z j f i =
            E * abelianHeightsDef_36 c x (𝒜.z j f i)) ∧
        ∀ i, primePrimeDef (fun i => subst c (𝓛.ρ i)) z i = abelianHeightsDef_36 c x (𝒜.ρ i)) ∧
    ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : CoreArithmeticNs64 s r φ F) (q : F → Prop), P.MatrixLinearNs364 z D W T e t →
        P.WittSubspaceNs36 z (· ≠ 0) →
      eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i)) ≠ 0 → P.IsWittSubspaceEqPred6 z q → ∃ x : ι → F,
          (∀ l, q (x l)) ∧
        abelianHeightsDef_36 c x 𝒜.D ≠ 0 ∧ (∀ j f, abelianHeightsDef_36 c x (𝒜.β j f) / abelianHeightsDef_36 c x 𝒜.D = z.β j f ∧
          ∀ i, abelianHeightsDef_36 c x (𝒜.z j f i) / abelianHeightsDef_36 c x 𝒜.D = P.wittSubspaceDef_20 z j f i) ∧
        ∀ i, abelianHeightsDef_36 c x (𝒜.ρ i) = primePrimeDef (fun i => subst c (𝓛.ρ i)) z i

def InfPlaceFinPlaceSumStruct4 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [Nonempty ι]
    (K D W : ℕ) (x : ι → F) (J : ℝ),
  card ι ≤ K → D ≤ W → 0 < W → (∀ l, x l ≠ 0) →
      (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * finrankLogDef_14 F ≤ J →
  ∑ l, ht (x l) ≤ K * J → ∃ (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι)
      (κ₁ : FinitePlace F → WittSubspaceNs8 ι)
    (S : Finset (FinitePlace F)), (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
    (∀ w, (inf_place_fld_8 w).IsLinearRecurrenceEqZeroPred W ∧ (inf_place_fld_8 w).real = true ∧ (inf_place_fld_8 w).kind = 2 ∧ w (u true) ≤ 1 ∧
      ∀ l, w (x l * u true ^ (-(inf_place_fld_8 w).e l)) ≤ 1 ∧ w (u true ^ ((inf_place_fld_8 w).e l + 1) / x l) ≤ 1) ∧
    (∀ w, (κ₁ w).IsLinearRecurrenceEqZeroPred W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧ w (u false) ≤ 1 ∧
      (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
        w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
    -(∑ w : InfinitePlace F, w.mult * (inf_place_fld_8 w).artin_galois_exists_lem_16 D W * Real.log (w (u true)) +
      ∑ w ∈ S, (κ₁ w).artin_galois_exists_lem_16 D W * Real.log (w (u false))) ≤
      (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) + finrank ℚ F *
          (10 * (K + 1) ^ 2 * J)

def InfPlaceFinPlaceMatrixStruct6 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] (s : ℕ)
    (V : Matrix ι (Fin s) F)
  (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)), Function.Injective V.mulVec →
  (∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)) →
  ∃ (C : Matrix (Fin s) (Fin s) F) (L : Fin s → ℝ), C.det ≠ 0 ∧ Monotone L ∧
    (∀ l k, (∀ w : FinitePlace F, w ((Φ w * (V * C)) l k) ≤ 1) ∧ ∀ w : InfinitePlace F,
        w ((V * C) l k) ≤ Real.exp (L k)) ∧
    (∀ k, L k ≤ ∑ l, ∑ a, ht (V l a) + 2 * finrankLogDef_14 F) ∧
    ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
        (o' : InfinitePlace F → ℝ),
      (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
      (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
      finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤ ∑ w ∈ T, o w + ∑ w : InfinitePlace F,
          w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * finrankLogDef_14 F)

def ArtinGaloisNs58 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L)
    (τ : Fin n ≃ ι),
  (∀ i, lead M τ i ≠ 0) → ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
    (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue L ℝ, (∀ i l, w (One.mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧ ∀ τ' j, w (lead M τ' j) ≤
          c * w (lead M τ j)

def IsInfPlaceMatrixExpExistsPred {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] (x : ι → F)
    (V : Matrix σ ι F) (X : ℝ) : Prop :=
  ∃ a : σ → F, a ≠ 0 ∧ (∀ w, IsIdealNormIdealMatrixExistsPred w x (Matrix.vecMul a V)) ∧
    ∀ (w : InfinitePlace F) l, w (Matrix.vecMul a V l / x l) ≤ Real.exp X

def SumStruct30 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
    (K k s r D W T θ y g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r)
  (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W →
      (K + 1) ^ K ≤ W →
  r * T + 3 ≤ θ + y → 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T →
      W ≤ g → 𝓛.PolynomialRingsNs10 g →
  ArtinGaloisNs1958 𝓛 c x V A → G g * (height_2 c + finrankLogDef_14 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      ¬ IsInfPlaceMatrixExpExistsPred x V (J / k) →
  ∃ (φ : Type) (_ : Fintype φ) (P : WittSubspaceNs422 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
      P.CoreArithmeticNs2644 W T θ (G g) ∧ ∀ e : ℕ,
    ∃ (z : CoreArithmeticNs64 s r φ F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), z.x = x ∧
        P.MatrixLinearNs364 z D W T e (G g) ∧
      P.WittSubspaceNs36 z (· ≠ 0) ∧ P.IsWittSubspaceEqPred6 z (ht · ≤ G g * J) ∧
          (∀ i, primePrimeDef (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.wittSubspaceDef_20 z j (a w) i) ≤ 1) ∧
          (∀ j (w : FinitePlace F) i, w (P.wittSubspaceDef_20 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) → finrank ℚ F * J ≤
          infPlaceFinPlaceDef_2 (z.β j) a b

def wittSubspaceDef_362 (K k L s : ℕ) : ℕ := 10 ^ 25 * k * (K + 1) ^ 7 * (2 ^ s * (s + 2).factorial) * (L + 1)

def SumStruct132 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L s r : ℕ)
    (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K →
      𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) → ArtinGaloisNs1958 𝓛 c x V A →
  (2 ^ 2 ^ wittSubspaceDef_362 K k L s : ℕ) * (height_2 c + mvpolyPolyIdealDef_30 (2 ^ wittSubspaceDef_362 K k L s) F) ≤ J → ∑ l,
      ht (x l) ≤ K * J →
  IsInfPlaceMatrixExpExistsPred x V (J / k)

def AbelianHeightsNs122 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L : ℕ) (x₀ : F)
  (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) →
  IsMvpolyPolyPropPred234 𝓛 c (coeffDef_90 k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ matrixLinearDef_792 x₀ →
  let M := wittSubspaceDef_362 (wittSubspaceDef_38 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d
  let g := artinGaloisDef_40 d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))
  (2 ^ 2 ^ M : ℕ) * (height_2 c + mvpolyPolyIdealDef_30 (2 ^ M) k) ≤ ht x₀ →
      IsMvpolyPolyExistsPred246 g (g * height_2 c) (coeffDef_90 k d x₀ ∘ 𝓛.e)

def IsWittSubspaceEqPred206 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs2118 → IsWittSubmoduleMatrixLePred → IsWittMvpolyPolyLePred48 → IsWittSubmoduleMatrixLePred2 →
    IsWittPrimeCoeffNeZeroPred12 →
  ∀ G, CoreArithmeticNs2342 G → IsMvpolyPolyPrimeExistsPred82 G
def IsWittSubspaceEqPred472 : Prop := CombinatoricsGraphNs518 → IsWittSubspaceExistsPred248
def WittSubspaceNs880 : Prop := ArtinGaloisNs3092 → InfPlaceFinrankLogStruct2 → InfPlaceFinPlaceSumStruct4
def IsWittSubspaceEqPred1572 : Prop := WittSubspaceNs136 → InfPlaceFinPlaceMatrixStruct6
def WittSubspaceSignNs : Prop := IsCoreArithmeticLePred296 → CombinatoricsGraphNs518 → WittSubspaceNs136 → IsSumLePred28 (artinGaloisDef_40 0 1) →
    MatrixStruct32 → InfPlaceFinPlaceSumStruct4 →
  InfPlaceFinPlaceMatrixStruct6 → ArtinGaloisNs58 → SumStruct30 (artinGaloisDef_40 0 2)
def WittSubspaceSpanNs : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → WittSubspaceNs392 →
    (IsMvpolyPolyPrimeExistsPred82 fun m d => artinGaloisDef_40 (m + 2) 2 d) →
  IsWittSubspaceExistsPred248 → SumStruct30 (artinGaloisDef_40 0 2) → (IsInfPlaceFinPlacePrimeLePred fun y => (y + 2) ^ 10 ^ 20) → SumStruct132
def MatrixLinearNs1966 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → PolynomialRingsStruct82 →
    (∀ d, MvpolyPolyMatrixStruct8 d (artinGaloisDef_40 d 3)) → MvpolyPolyMatrixStruct52 →
  MvpolyPolyFinrankStruct4 → CoreArithmeticNs138 → SumStruct132 → AbelianHeightsNs122
def AbelianHeightsNs386 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → IsCardExistsPred100 → (∀ d, SumStruct66 d (artinGaloisDef_40 d 3)) →
    MvpolyPolyFinrankStruct4 →
  AbelianHeightsNs122 → AbcRelativeFixedDegree

end Arithmetic2.FixedDegree

end
