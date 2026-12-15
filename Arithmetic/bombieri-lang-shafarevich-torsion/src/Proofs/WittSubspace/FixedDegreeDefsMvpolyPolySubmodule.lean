import Proofs.WittSubspace.FixedDegreeDefsIndex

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
