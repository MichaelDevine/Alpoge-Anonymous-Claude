import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisStruct14
import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisStruct196
import Proofs.AbelianHeights.AbelianHeightsNs372Const
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890
open MvPolynomial Module PolynomialRingsNs Matrix
noncomputable section
variable {K : Type} [Field K] {δ : ℕ}

def PolynomialRingsNs582.up (f : PolynomialRingsNs582 K δ) (σ : K →+* ArtinGaloisStruct462) (y : ArtinGaloisStruct14 ArtinGaloisStruct462 2) : ArtinGaloisStruct14 ArtinGaloisStruct462 2 := fun i => eval₂ σ y (f.F i)
def MatrixLinearNs2246 (f : PolynomialRingsNs582 K δ) (σ : K →+* ArtinGaloisStruct462) (b : ℕ) (x : ArtinGaloisStruct14 ArtinGaloisStruct462 2) : Prop :=
  ¬ GeneralPosition b {y : ArtinGaloisStruct14 ArtinGaloisStruct462 2 | y ≠ 0 ∧ ∃ (m n : ℕ) (c : ArtinGaloisStruct462), (f.up σ)^[m] y = c • (f.up σ)^[n] x}
def Flat (f : PolynomialRingsNs582 K δ) (σ : K →+* ArtinGaloisStruct462) (g : GL (Fin 3) ArtinGaloisStruct462) (U : ℝ) : Prop := ∀ y : ArtinGaloisStruct14 ArtinGaloisStruct462 2,
  (∃ (m n : ℕ) (c : ArtinGaloisStruct462), m < n ∧ (f.up σ)^[n] y = c • (f.up σ)^[m] y) → ArtinGaloisNs3042.affineHeight (g.1 *ᵥ y) ≤ U
structure ConvexMeasureNs1122 (σ : K →+* ArtinGaloisStruct462) (m : ℕ) where
  ι : Fin 3 → MatrixLinearNs70 K 1
  q : MatrixLinearNs70 K 2
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  matrix_linear_eq_zero_lem_812 : ∀ t : ArtinGaloisStruct14 ArtinGaloisStruct462 1, (∀ i, eval₂ σ t (ι i) = 0) → t = 0
  prime : Prime (MvPolynomial.map σ q)
  on : bind₁ ι q = 0
def ConvexMeasureNs1122.IsConvexMeasureExistsPred2 {σ : K →+* ArtinGaloisStruct462} {m : ℕ} (C : ConvexMeasureNs1122 σ m) (t : ArtinGaloisStruct14 ArtinGaloisStruct462 1) : ArtinGaloisStruct14 ArtinGaloisStruct462 2 := fun i => eval₂ σ t (C.ι i)
structure MvpolyPolyStruct234 (f : PolynomialRingsNs582 K δ) (σ : K →+* ArtinGaloisStruct462) (b D n J : ℕ) where
  (m e : ℕ → ℕ)
  C : ∀ j, ConvexMeasureNs1122 σ (m j)
  φ : ∀ j, ArtinGaloisNs82 K 1 (e j)
  X : ℕ → Set (ArtinGaloisStruct14 K 1)
  le : ∀ j ≤ J, m j ≤ D
  step : ∀ j < J, e j * m (j + 1) = δ * m j ∧ e j ≤ δ ^ 2 ∧ (φ j).PolynomialRingsNs4 (X j) (X (j + 1)) ∧
    ∃ c : K, ∀ i, bind₁ (φ j).F ((C (j + 1)).ι i) = MvPolynomial.C c * bind₁ (C j).ι (f.F i)
  ne : ∀ i ≤ J, ∀ j ≤ J, (C i).q ∣ (C j).q → i = j
  gen : ∀ j ≤ J, GeneralPosition n (X j) ∧ ∀ t ∈ X j, t ≠ 0 ∧ f.CoreArithmeticNs228 fun i => eval t ((C j).ι i)
  one : ∀ j ≤ J, ∀ t t', t ≠ 0 → t' ≠ 0 → MatrixLinearNs2246 f σ b ((C j).IsConvexMeasureExistsPred2 t) → MatrixLinearNs2246 f σ b ((C j).IsConvexMeasureExistsPred2 t') → ∃ c : ArtinGaloisStruct462, t' = c • t

def IsFinrankCardAbsExistsPred : Prop := ∀ δ b, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K δ) (σ : K →+* ArtinGaloisStruct462) (D n J : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition D {x : ArtinGaloisStruct14 K 2 | x ≠ 0 ∧ f.CoreArithmeticNs228 x} → (∀ P ∈ S, f.CoreArithmeticNs228 P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ c < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : Chain2 K q n T, ∀ ν ≤ T, AbelianHeightsNs112 H₀ (C.Y ν)) ∨ Nonempty (MvpolyPolyStruct234 f σ b D n J)
def IsPolynomialRingsEqPred1334 : Prop := AbelianHeightsNs372.IsFinrankCardLePred2 → IsFinrankCardAbsExistsPred
def MatrixLinearNs1846 : Prop := ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ArtinGaloisStruct462) (m : ℕ) (C : ConvexMeasureNs1122 σ m) (X : Set (ArtinGaloisStruct14 K 1))
  (g : GL (Fin 3) ArtinGaloisStruct462) (U : ℝ), 1 ≤ U → GeneralPosition (c * m ^ c) X → (∀ t ∈ X, ArtinGaloisNs3042.affineHeight (g.1 *ᵥ C.IsConvexMeasureExistsPred2 (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U
def IsMatrixLinearEqPred1822 : Prop := ArtinGaloisStruct196 → MatrixLinearNs1846
def IsFinrankExistsPred148 : Prop := ∀ δ, 2 ≤ δ → ∃ b c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K δ) (σ : K →+* ArtinGaloisStruct462) (D J : ℕ)
  (C : MvpolyPolyStruct234 f σ b D (c * (finrank ℚ K * D) ^ c) (3 * J)) (g : GL (Fin 3) ArtinGaloisStruct462) (U τ : ℝ), c * D ^ c ≤ δ ^ J → 1 ≤ τ → 1 ≤ U →
    Flat f σ g U → (∀ j ≤ 3 * J, AbelianHeightsNs112 τ (C.X j)) → ∃ g', Flat f σ g' (c * (D : ℝ) ^ c * (τ + U / (δ : ℝ) ^ J))
def IsPolynomialRingsEqPred532 : Prop := ArtinGaloisStruct196 → AbelianHeightsNs372.IsFinrankCardLePred2 → IsFinrankExistsPred148
def IsPolynomialRingsEqPred694 : Prop := IsMvpolyPolyFinrankExistsPred92 → IsFinrankCardAbsExistsPred → MatrixLinearNs1846 → IsFinrankExistsPred24 → IsFinrankExistsPred148 → AbelianHeightsNs460

end
end ArtinGaloisNs2890
