import Proofs.WittSubspace.FixedDegreeDefsIndexPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def mvpolyPolySubmoduleDef_6 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (𝔅 : Submodule K S) :
    Submodule K (MvPolynomial σ S) where
  carrier := {f | ∀ b, f.coeff b ∈ 𝔅}
  add_mem' ha hb b := by simpa using 𝔅.add_mem (ha b) (hb b)
  zero_mem' b := by simp
  smul_mem' a f hf b := by simpa using 𝔅.smul_mem a (hf b)

def wittMatrixDef_26 (S ι κ : Type) [CommRing S] :
    Matrix ι κ (WittVector p (CoreArithmeticNs16 S fun _ : ι × κ => m + 1)) :=
  fun l k => threeSiteGhzOrWittVar p (fun _ : ι × κ => m + 1) S (l, k)

def wittMatrixWittDef_4 {R ι κ : Type} [CommRing R] [DecidableEq κ] (a : ι → ℕ) (k : κ)
    (ν : Matrix ι κ (WittVector p R)) : Matrix ι κ (WittVector p (CoreArithmeticNs16 R fun _ : ι => m + 1)) :=
  fun l k' => if k' = k then (a l : WittVector p _) + threeSiteGhzOrWittVar p (fun _ : ι => m + 1) R l
    else WittVector.map C (ν l k')

end Defs

def IsSubmoduleMatrixPrimeExistsPred2 : Prop := PolynomialRingsNs2118 → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ d : ℕ)
  (K S ι κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (Q : MatrixLinearNs166 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι S) (𝔅 : Submodule K S)
  (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ IsSubmoduleAbsLePred p _ K 1 d → AbelianHeightsNs112 p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : CoreArithmeticNs16 (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (mvpolyPolyDerivDef_50 p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (CoreArithmeticNs16 (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            threeSiteGhzOrWittVar p _ _ l) G =
        (mvpolyPolyDerivDef_50 p m (ArtinGaloisNs1088.map C (ArtinGaloisNs1088.map C x)) (wittMatrixWittDef_4 p m a k (wittMatrixDef_26 p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ mvpolyPolySubmoduleDef_6 𝔅 →
        2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → deg_ne_lem p 1 γ + deg_ne_lem p 1 b ≤ d

def WittSubspaceBoundedNs : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : MatrixLinearNs166 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : CombinatoricsGraphNs4 fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → IsWittMvpolyPolyLePred10 p m B T Q →
  (T + 1) * p ^ m ≤ absDef_436 p I k →
    ∀ c ∈ ((mvpolyPolyDerivDef_50 p m (ArtinGaloisNs1088.map C x) (wittMatrixWittDef_4 p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) c

def WittSubspaceInductionNs : Prop := MvpolyPolyCardStruct46 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : CoreArithmeticNs16 K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)) + threeSiteGhzOrWittVar p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0

def IsSubmodulePrimeCoeffLePred : Prop := WittSubspaceInductionNs → MvpolyPolyCardStruct46 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : CoreArithmeticNs16 A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (CoreArithmeticNs16 A fun _ : ι => m + 1)) + threeSiteGhzOrWittVar p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z

def IsWittSubmoduleMatrixNeZeroPred : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : CoreArithmeticNs16 (CoreArithmeticNs16 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, ArtinGaloisNs544 p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ mvpolyPolySubmoduleDef_6 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → deg_ne_lem p 1 γ + deg_ne_lem p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w (c * d : ℕ)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def wittMvpolyPolyDef_8 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (wittMvpolyPolyDef_6 p K x (ρ i))

def LinearRecurrenceNs38 (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, ArtinGaloisNs544 p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support,
        T < a.degree

def wittMvpolyDef_30 (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) : CoreArithmeticNs16 S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def IsWittMvpolyPolyExistsPred32 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) →
  IsWittExistsPred p m K w c (wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)) →
    ∃ g, LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T (wittMvpolyPolyDef_8 p ρ x) g

def IsWittMvpolyPolyLePred52 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) → LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T
      (wittMvpolyPolyDef_8 p ρ x) g →
  AbelianHeightsNs112 p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (wittMvpolyDef_30 p m x g Q).coeff I ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def IsWittMvpolyPolyLePred46 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ IsSubmoduleAbsLePred p _ K 1 k → IsWittMvpolyPropPred4 p m ρ t k Q →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) → IsWittExistsPred p m K w c (wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)) →
  LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T (wittMvpolyPolyDef_8 p ρ x) g → index p m Γ I ≤ T →
  ∑ i, absDef_436 p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (wittMvpolyDef_30 p m x g Q).coeff I ∈
      submodulePrimeDef_6 p K (m + 1) k (fun i : ν => wittMvpolyPolyDef_6 p K x (ρ i)) * wittSubmoduleWittDef_2 p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)

def IsWittMvpolyPolyEqPred16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
      [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
      Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l) ∧ ∀ a, ArtinGaloisNs544 p K (m + 1) w c (v l a)) →
  LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (wittMvpolyPolyDef_8 p ρ x) g →
  (∀ I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (wittMvpolyDef_30 p m x g Q).coeff I' ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, absDef_436 p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (wittMvpolyDef_30 p m x g Q).coeff I' ∈
      submodulePrimeDef_6 p K (m + 1) k (fun i : ν => wittMvpolyPolyDef_6 p K x (ρ i)) * wittSubmoduleWittDef_2 p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, absDef_436 p I a + 3 * p ^ m ≤ t * p ^ m →
      (mvpolyPolyDerivDef_50 p m x v Q).coeff I ∈
    (𝔅 ⊔ submodulePrimeDef_6 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (wittMvpolyPolyDef_6 p K x (ρ i.1)) fun a => ∑ l, wittMvpolyPolyDef_6 p K x (pderiv l (ρ i.1)) * v l a) *
      wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def IsWittMvpolyPolyEqZeroPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S),
  k < t → IsWittMvpolyPropPred4 p m ρ t k Q → IsUnit (wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)) → Q = 0

def MatrixLinearGradedNs2 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → MvpolyPolyMatrixStruct54 → IsWittMvpolyPolyExistsPred32
def WittSubspaceLemmasNs2 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred52
def WittSubspaceNs384 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred46
def IsWittSubspaceEqPred156 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → PolynomialRingsNs2118 → IsWittMvpolyPolyEqPred16

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def wittMvpolyPolyDef_24 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : ArtinGaloisNs1088 p (σ ⊕ ν) (CoreArithmeticNs16 S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S a

def wittMvpolyDef_8 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : ArtinGaloisNs1088 p (σ ⊕ ν) (CoreArithmeticNs16 S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (wittMvpolyPolyDef_24 p m v) (wittMvpolyPolyDef_8 p ρ x l)

def wittMvpolyDef_48 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : ArtinGaloisNs1088 p (ν × A) S :=
  fun i => ∑ l, wittMvpolyPolyDef_6 p K x (pderiv l (ρ i.1)) * v l i.2

def submoduleWittMvpolyDef_2 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (wittMvpolyDef_48 p ρ x v A)).toLinearMap
    (IsSubmoduleAbsLePred4 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      IsSubmoduleAbsLePred p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def IsWittMvpolyPolyLePred24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν))
  (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) →
  LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T (wittMvpolyPolyDef_8 p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (wittMvpolyDef_30 p m x g Q).coeff I' ∈ wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def IsWittMvpolyPolyLePred34 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ IsSubmoduleAbsLePred p _ K 1 k → LinearRecurrenceNs38 p m K w d ((θ + k + 1) * p ^ m) (wittMvpolyPolyDef_8 p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (mvpolyPolyDerivDef_50 p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_8 p m ρ x v)
        (wittMvpolyDef_30 p m x g Q)).coeff I

def IsWittMvpolyPolyLePred12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l) ∧ ∀ a, ArtinGaloisNs544 p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_8 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, absDef_436 p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, absDef_436 p I a + U ∧ U ≤ ∑ a ∈ A, absDef_436 p I a),
        submoduleWittMvpolyDef_2 p m ρ x v A U * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def IsWittSubspaceEqPred112 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred24
def WittSubspaceEvalNs8 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred34
def IsWittSubspaceEqPred434 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred12
def IsWittSubspaceEqPred386 : Prop :=
  CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → IsWittMvpolyPolyLePred24 → IsWittMvpolyPolyLePred34 → IsWittMvpolyPolyLePred12 →
    IsWittMvpolyPolyEqPred16

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def wittSumWittDef {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def wittDef_90 (x : ArtinGaloisNs1088 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    wittSumWittDef p ((δ : WittVector p _) * WittVector.map C u₁ *
      threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l))

def wittDef_54 {K : Type} [Field K] [Algebra K S] (Q : MatrixLinearNs166 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : CoreArithmeticNs16 S fun _ : Option ι => m + 1 :=
  ev K _ (wittDef_90 p m x u₁ e δ n) Q

def IsWittMatrixPropPred {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ) (x u' t : ArtinGaloisNs1088 p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
    IsWittCoeffProdExistsPred p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ IsWittExistsPred p m K w c u ∧
    (∀ l, IsWittExistsPred p m K w c (x l)) ∧ ∀ i, ArtinGaloisNs544 p K (m + 1) w c (y i)
end Defs

def IsWittMatrixPrimeExistsPred10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ)
    (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ)
      (x u' t : ArtinGaloisNs1088 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  IsWittMatrixPropPred p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (CombinatoricsGraphNs4 fun _ : Option ι => m + 1) → (CombinatoricsGraphNs4 fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (mvpolyPolyDerivDef_50 p m x v Q).coeff I =
      ∑ J ∈ (wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support,
          (wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ wittSubmoduleWittDef_2 p K (m + 1) w
        ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      wittSubmoduleWittDef_2 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 5 : ℕ)

def IsWittSubmoduleMatrixLtPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ)
      (x u' t : ArtinGaloisNs1088 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  IsWittMatrixPropPred p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → AbelianHeightsNs112 p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (wittDef_54 p m Q x u₁ e δ
        ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def IsWittSubmoduleMatrixLtPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ)
      (x u' t : ArtinGaloisNs1088 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  IsWittMatrixPropPred p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (wittDef_54 p m Q x u₁ e δ
      ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) *
        (wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * wittSubmoduleWittDef_2 p K (m + 1)
          (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
              ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def IsWittSubspaceEqPred268 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → PolynomialRingsNs2118 →
    IsWittMatrixPrimeExistsPred10
def IsWittSubspaceEqPred1430 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittSubmoduleMatrixLtPred
def IsWittSubspaceEqPred984 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittSubmoduleMatrixLtPred2

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def wittMatrixWittDef [DecidableEq ι] (x : ArtinGaloisNs1088 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l =
      l' then x l else 0

def wittDef_14 (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    ArtinGaloisNs1088 p (Option ι) (CoreArithmeticNs16 S fun _ : Option ι => m + 1) :=
  let Y := threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * wittSumWittDef p
      h (-e l) n - 1
end Defs

def IsWittPrimeSuppLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ) (x : ArtinGaloisNs1088 p ι S)
      (u₁ : WittVector p S)
  (I : CombinatoricsGraphNs4 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (mvpolyPolyDerivDef_50 p m x (wittMatrixWittDef p x u₁ e δ) Q).coeff I =
        ∑ J ∈ (wittDef_54 p m Q x u₁ e δ n).support,
      (wittDef_54 p m Q x u₁ e δ n).coeff J *
          (ev K _ (wittDef_14 p m u₁ e δ n) (monomial J 1)).coeff I

def IsWittPrimeCoeffLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    wittSubmoduleWittDef_2 p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def IsWittPrimeLePred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : CombinatoricsGraphNs4 fun _ : Option ι => m + 1),
      2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (wittDef_14 p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ wittSubmoduleWittDef_2 p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def IsWittSubspaceEqPred1490 : Prop := CoreArithmeticNs160 → IsWittPrimeSuppLePred
def IsWittSubspaceEqPred678 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittPrimeCoeffLePred
def IsWittSubspaceEqPred12 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittPrimeCoeffLePred → IsWittPrimeLePred4
def IsWittSubspaceEqPred1110 : Prop :=
  CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs2118 → IsWittPrimeSuppLePred → IsWittPrimeLePred4 → IsWittMatrixPrimeExistsPred10

end Arithmetic2.FixedDegree

end
