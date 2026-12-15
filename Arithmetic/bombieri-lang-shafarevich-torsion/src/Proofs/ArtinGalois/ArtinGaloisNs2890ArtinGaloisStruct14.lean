import Proofs.PolynomialRings.ArtinGaloisNs2890PolynomialRingsNs582
import Proofs.ArtinGalois.PolynomialRingsNsArtinGaloisStruct462
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890
open MvPolynomial Module PolynomialRingsNs
noncomputable section

abbrev ArtinGaloisStruct14 (K : Type) (N : ℕ) : Type := Fin (N + 1) → K
abbrev MatrixLinearNs70 (K : Type) [Field K] (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) K

structure ArtinGaloisNs82 (K : Type) [Field K] (N e : ℕ) where
  F : Fin (N + 1) → MatrixLinearNs70 K N
  hom : ∀ i, (F i).IsHomogeneous e
  matrix_linear_eq_zero_lem_812 : ∀ x : ArtinGaloisStruct14 (AlgebraicClosure K) N, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N e : ℕ}
def ArtinGaloisNs82.arithmeticAction (f : ArtinGaloisNs82 K N e) (x : ArtinGaloisStruct14 K N) : ArtinGaloisStruct14 K N := fun i => eval x (f.F i)
def PolynomialRingsNs582.artinGaloisDef_16 {δ : ℕ} (f : PolynomialRingsNs582 K δ) : ArtinGaloisNs82 K 2 δ := ⟨f.F, f.hom, f.matrix_linear_eq_zero_lem_812⟩
def ArtinGaloisNs82.PolynomialRingsNs4 (f : ArtinGaloisNs82 K N e) (X Y : Set (ArtinGaloisStruct14 K N)) : Prop := ∀ x ∈ X, ∃ c : K, c ≠ 0 ∧ c • f.arithmeticAction x ∈ Y
def MatrixLinearNs2764 (k : ℕ) (X : Set (ArtinGaloisStruct14 K N)) (p : ArtinGaloisStruct14 K N → Prop) : Prop :=
  ∃ (G : MatrixLinearNs70 K N) (m : ℕ), G ≠ 0 ∧ G.IsHomogeneous m ∧ m ≤ k ∧ ∀ x ∈ X, eval x G ≠ 0 → p x
def GeneralPosition (k : ℕ) (X : Set (ArtinGaloisStruct14 K N)) : Prop := ¬ MatrixLinearNs2764 k X fun _ => False
def ht [NumberField K] (x : ArtinGaloisStruct14 K N) : ℝ := Height.logHeight x / finrank ℚ K
def AbelianHeightsNs112 [NumberField K] (U : ℝ) (X : Set (ArtinGaloisStruct14 K N)) : Prop := ∀ x ∈ X, x ≠ 0 ∧ ht x ≤ U
def IsArtinGaloisExistsPred242 (k : ℕ) (γ : Fin (N + 1) → MatrixLinearNs70 K N) : Prop := ∃ (m m' : ℕ) (γ' : Fin (N + 1) → MatrixLinearNs70 K N) (M : MatrixLinearNs70 K N), m ≤ k ∧
  (∀ i, (γ i).IsHomogeneous m) ∧ (∀ i, (γ' i).IsHomogeneous m') ∧ M ≠ 0 ∧ ∀ i, bind₁ γ (γ' i) = M * X i
def PolynomialRingsChainNs4 (γ : Fin (N + 1) → MatrixLinearNs70 K N) : Prop :=
  ∃ (A : GL (Fin (N + 1)) K) (h : MatrixLinearNs70 K N), ∀ i, γ i = h * ∑ j, C (A.1 i j) * X j
def discrLogAbsDef_2 (K : Type) [Field K] [NumberField K] : ℝ := Real.log |(NumberField.discr K : ℝ)|

def IsFinrankExistsPred80 : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : ArtinGaloisNs82 K N s) (X Y : Set (ArtinGaloisStruct14 K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.PolynomialRingsNs4 X Y → AbelianHeightsNs112 U X → AbelianHeightsNs112 U Y → ¬ GeneralPosition (c * s ^ c) X
def IsMatrixLinearEqPred740 (N : ℕ) : Prop := ∃ L k c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, ArtinGaloisNs82 K N (e j)) (X : ℕ → Set (ArtinGaloisStruct14 K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).PolynomialRingsNs4 (X j) (X (j + 1))) → (∀ j ≤ L, AbelianHeightsNs112 U (X j)) →
  ∃ CoreArithmeticNs1748 : (K →+* ArtinGaloisStruct462) → (K →+* ArtinGaloisStruct462) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', CoreArithmeticNs1748 σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      discrLogAbsDef_2 K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', CoreArithmeticNs1748 σ σ' → ∃ γ : Fin (N + 1) → MatrixLinearNs70 ArtinGaloisStruct462 N, IsArtinGaloisExistsPred242 (W ^ k) γ ∧
      MatrixLinearNs2764 (W ^ k) (X 0) fun x => ∃ a : ArtinGaloisStruct462, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def IsArtinGaloisEqPred1970 : Prop := ∀ (k : ℕ) (γ : Fin 2 → MatrixLinearNs70 ArtinGaloisStruct462 1), IsArtinGaloisExistsPred242 k γ → PolynomialRingsChainNs4 γ
def SumStruct4 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K δ),
  ¬ GeneralPosition (c * finrank ℚ K ^ κ) {x : ArtinGaloisStruct14 K 2 | x ≠ 0 ∧ f.CoreArithmeticNs228 x} ∨ ∀ (σ σ' : K →+* ArtinGaloisStruct462) (k : ℕ) (γ : Fin 3 → MatrixLinearNs70 ArtinGaloisStruct462 2), IsArtinGaloisExistsPred242 k γ →
    (∀ i j, bind₁ (fun l => map σ (f.F l)) (γ i) * bind₁ γ (map σ' (f.F j)) =
      bind₁ (fun l => map σ (f.F l)) (γ j) * bind₁ γ (map σ' (f.F i))) → PolynomialRingsChainNs4 γ
def IsFinrankExistsPred134 : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : ArtinGaloisNs82 K 2 s)
  (X Y : Set (ArtinGaloisStruct14 K 2)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + discrLogAbsDef_2 K) ≤ U → Φ.PolynomialRingsNs4 X Y → AbelianHeightsNs112 U X → AbelianHeightsNs112 U Y →
    ∃ u : GL (Fin 3) K, MatrixLinearNs2764 b X fun x => ht (u.1.mulVec x) ≤ η * U
structure Chain2 (K : Type) [Field K] (q n T : ℕ) where
  e : ℕ → ℕ
  ψ : ∀ ν, ArtinGaloisNs82 K 1 (e ν)
  Y : ℕ → Set (ArtinGaloisStruct14 K 1)
  deg : ∀ ν < T, 2 ≤ e ν ∧ e ν ≤ q
  maps : ∀ ν < T, (ψ ν).PolynomialRingsNs4 (Y ν) (Y (ν + 1))
  gen : ∀ ν ≤ T, GeneralPosition n (Y ν)
def IsFinrankExistsPred24 : Prop := ∀ q, ∃ (lam : ℝ) (c : ℕ), 1 < lam ∧ ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : Chain2 K q (c * finrank ℚ K ^ c) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, AbelianHeightsNs112 H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ c * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def IsCardAbsExistsPred28 : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition D {x : ArtinGaloisStruct14 K 2 | x ≠ 0 ∧ f.CoreArithmeticNs228 x} → (∀ P ∈ S, f.ConvexMeasureNs2114 P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : Chain2 K q n T, ∀ ν ≤ T, AbelianHeightsNs112 H₀ (C.Y ν)

def IsArtinGaloisEqPred1648 : Prop := IsFinrankExistsPred80 → IsMatrixLinearEqPred740 2 → SumStruct4 → IsFinrankExistsPred134 → IsMvpolyPolyFinrankExistsPred92
def IsArtinGaloisEqPred238 : Prop := IsMvpolyPolyFinrankExistsPred92 → IsCardAbsExistsPred28 → IsFinrankExistsPred24 → IsFinrankCardLePred

end
end ArtinGaloisNs2890
