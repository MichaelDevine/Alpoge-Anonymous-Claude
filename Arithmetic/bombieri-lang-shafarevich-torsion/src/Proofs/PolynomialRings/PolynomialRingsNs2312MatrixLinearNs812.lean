import Proofs.AbelianHeights.PolynomialRingsNs2312PolynomialRingsNs582
import Proofs.PolynomialRings.LConvexMeasureCone
import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisStruct196
set_option autoImplicit false

namespace PolynomialRingsNs2312
open MvPolynomial Module PolynomialRingsNs ArtinGaloisNs2890 ArtinGaloisNs2890.L
noncomputable section

def MatrixLinearNs812 {K : Type} [Field K] [NumberField K] {N e : ℕ} (f : ArtinGaloisNs2890.ArtinGaloisNs82 K N e) (ε : ℝ) : Set (ArtinGaloisStruct14 K N) :=
  {x | x ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (f.arithmeticAction^[n] x) ≤ ε * (e : ℝ) ^ n + C}
def IsPrimeLePred116 : Prop := ∀ N (f : CoreArithmeticNs2062 N) (q : P N), 2 ≤ f.d → Prime q → PolynomialRingsNs232 q → ConvexMeasureConeNs2 f q → q.IsHomogeneous 1
def IsPrimeInjExistsPred : Prop := ∀ N (f f' : CoreArithmeticNs2062 N) (G H : Fin (N + 1) → P N) (l M : P N) (e e' s : ℕ) (a c : ArtinGaloisStruct462), s < f.d →
  s + 1 = e * e' → a ≠ 0 → c ≠ 0 → Prime l → l.IsHomogeneous 1 → ConvexMeasureConeNs2 f l → M.IsHomogeneous s →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → Function.Injective (bind₁ G) → (∃ i, ¬ l ∣ G i) →
  (∀ i, bind₁ G (H i) = C a * l ^ s * X i) → bind₁ G M = (C a * l ^ s) ^ e → (∀ i, bind₁ G (f'.F i) = C c * f.pull (G i)) → e = 1
def IsPolynomialRingsLePred174 : Prop := ∀ N (f f' : CoreArithmeticNs2062 N) (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → 2 ≤ f.d → f'.d = f.d → IsArtinGaloisExistsPred242 k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → PolynomialRingsChainNs4 γ ∨ CoreArithmeticNs6 f
def IsPolynomialRingsEqPred248 : Prop := IsPrimeLePred116 → IsPrimeInjExistsPred → IsPolynomialRingsLePred174
def IsFinrankExistsPred154 : Prop := ∀ N, ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.ArtinGaloisNs82 K N δ) (σ : K →+* ArtinGaloisStruct462)
  (g : CoreArithmeticNs2062 N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → CoreArithmeticNs6 g → c * finrank ℚ K * ε ≤ 1 →
    ¬ GeneralPosition (c * finrank ℚ K ^ c) (MatrixLinearNs812 f ε)
def IsPolynomialRingsEqPred712 : Prop := IsPrimeLePred116 → IsFinrankExistsPred80 → IsFinrankExistsPred154
def IsFinrankExistsPred134 (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : ArtinGaloisNs2890.ArtinGaloisNs82 K N s)
  (X Y : Set (ArtinGaloisStruct14 K N)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + discrLogAbsDef_2 K) ≤ U → Φ.PolynomialRingsNs4 X Y → AbelianHeightsNs112 U X → AbelianHeightsNs112 U Y →
    ∃ u : GL (Fin (N + 1)) K, MatrixLinearNs2764 b X fun x => ht (u.1.mulVec x) ≤ η * U
def IsPolynomialRingsLePred208 : Prop := ArtinGaloisStruct196 → ∀ N, 1 ≤ N → IsFinrankExistsPred134 N
def IsMatrixLinearEqPred862 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.ArtinGaloisNs82 K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ GeneralPosition (c * finrank ℚ K ^ κ) (MatrixLinearNs812 f ε)
def IsWittSubspaceEqPred426 : Prop := IsFinrankExistsPred80 → (∀ N, IsMatrixLinearEqPred740 N) → IsPolynomialRingsLePred174 → IsFinrankExistsPred154 → (∀ N, 1 ≤ N → IsFinrankExistsPred134 N) → IsMatrixLinearEqPred862
def IsPolynomialRingsEqPred1014 : Prop := IsMatrixLinearEqPred862 → IsMvpolyPolyFinrankExistsPred18 ∧ IsMvpolyPolyFinrankExistsPred76

end
end PolynomialRingsNs2312
