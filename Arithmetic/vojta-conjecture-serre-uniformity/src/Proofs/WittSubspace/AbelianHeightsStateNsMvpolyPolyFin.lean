import Proofs.WittSubspace.WittSubspaceNs424ConvexMeasurePerm

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs
open NumberField Height MvPolynomial Module

section
variable {F : Type} [Field F]

open Classical in
def IsMvpolyPolyFinPlaceExistsPred2 [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) : ℝ :=
  ∑ᶠ w : FinitePlace F, if ∃ l ∈ Λ, ∃ l', β l' = β l ∧ w (x l) < w (x l') then
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

def coeffHeight [NumberField F] {ι τ : Type} (f : ι → MvPolynomial τ F) : ℝ :=
  logHeight fun p : Σ i, (f i).support => (f p.1).coeff p.2

def ConvexMeasureConeNs6 {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F) (x y : τ → L) : Prop :=
  ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

open Classical in
structure WittSubspaceNs30 (F : Type) [Field F] {τ : Type} (Λ : Set τ) where
  m : ℕ
  W : ℕ
  k : ℕ
  N : ℕ
  σ : Fin N × τ → MvPolynomial (τ ⊕ τ) F
  pos : 0 < m
  homogeneous : ∀ p, (σ p).IsWeightedHomogeneous
    (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun l => (if l ∈ Λ then 0 else 1, 1)) (W, m)

open Classical in
def WittSubspaceNs30.value_2 {τ L : Type} {Λ : Set τ} (s : WittSubspaceNs30 F Λ) [Field L] [Algebra F L] (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))

structure WittSubspaceNs30.MvpolyPolyStruct386 {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : WittSubspaceNs30 F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, ConvexMeasureConeNs6 ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.value_2 a b z y = z b ^ (s.W + s.k) * s.value_2 a c z y
  polynomialRingsDef_106 : ∀ y, ConvexMeasureConeNs6 ρ z y → ∀ a b (t : F), s.value_2 a b z (y + t • z) = s.value_2 a b z y
  free : ∀ y : τ → AlgebraicClosure F, ConvexMeasureConeNs6 ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.value_2 a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y = t • (algebraMap F _ ∘ z)

def IsDerivMvpolyPolyExistsPred (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧ (c ∈ Λ → P c ≠ 0)
end

def IsMvpolyPolyLogHeightExistsPred44 (combinatoricsGraphDef_72 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : WittSubspaceNs30 F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → combinatoricsGraphDef_72 ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.MvpolyPolyStruct386 ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ IsMvpolyPolyFinPlaceExistsPred2 (fun _ => ()) Λ z +
        A n * (coeffHeight ρ + coeffHeight s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def IsMvpolyPolyLogHeightNeZeroPred4 (combinatoricsGraphDef_72 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → combinatoricsGraphDef_72 ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → IsDerivMvpolyPolyExistsPred Λ G → (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤ IsMvpolyPolyFinPlaceExistsPred2 (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (coeffHeight (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def Uniform2 : Prop := ∃ A C, IsMvpolyPolyLogHeightExistsPred44 True Set.univ A C C ∧ IsMvpolyPolyLogHeightNeZeroPred4 True Set.univ A C C

def MatrixLinearNs1664 : Prop := ∀ d, ∃ A C, IsMvpolyPolyLogHeightExistsPred44 True {d} A (fun _ _ => 1) C ∧ IsMvpolyPolyLogHeightNeZeroPred4 True {d} A (fun _ _ => 1) C

def PolynomialRingsNs966 : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧
  IsMvpolyPolyLogHeightExistsPred44 False Set.univ A C C ∧ IsMvpolyPolyLogHeightNeZeroPred4 False Set.univ A C C

def AllDegreesForm : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ),
  IsMvpolyPolyLogHeightExistsPred44 True Set.univ A (fun n _ => B n) C ∧ IsMvpolyPolyLogHeightNeZeroPred4 True Set.univ A (fun n _ => B n) C

end Arithmetic2.AbelianHeightsStateNs
