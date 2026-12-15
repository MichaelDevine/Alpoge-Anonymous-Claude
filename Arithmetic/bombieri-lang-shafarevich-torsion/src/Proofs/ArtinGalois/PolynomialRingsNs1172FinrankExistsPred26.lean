import Proofs.CoreArithmetic.QAbs436
import Proofs.PolynomialRings.HeightGapMatrixLinearNs1942
import Proofs.PolynomialRings.ArtinGaloisNs2890MatrixLinearNs2246
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172
open MvPolynomial Module Matrix PolynomialRingsNs ArtinGaloisNs2890 ArtinGaloisNs2890.L ArtinGaloisNs2890.C PolynomialRingsNs2312.HeightGap
open PolynomialRingsNs2312 (MatrixLinearNs812)
noncomputable section

def IsFinrankExistsPred26 : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, c ≤ 2 ^ (N + 1) * (9 + 18 * N) + 329 * (N + 1) ^ 2 ∧
  ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : ArtinGaloisNs2890.ArtinGaloisNs82 K N s) (X Y : Set (ArtinGaloisStruct14 K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.PolynomialRingsNs4 X Y → AbelianHeightsNs112 U X → AbelianHeightsNs112 U Y → ¬ GeneralPosition (c * s ^ c) X
def IsFinrankExistsPred142 (N : ℕ) : Prop := ∃ L k c : ℕ, L + k + c ≤ Q.T (185 + 20 * N) N ∧
  ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, ArtinGaloisNs2890.ArtinGaloisNs82 K N (e j)) (X : ℕ → Set (ArtinGaloisStruct14 K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).PolynomialRingsNs4 (X j) (X (j + 1))) → (∀ j ≤ L, AbelianHeightsNs112 U (X j)) →
  ∃ CoreArithmeticNs1748 : (K →+* ArtinGaloisStruct462) → (K →+* ArtinGaloisStruct462) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', CoreArithmeticNs1748 σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      discrLogAbsDef_2 K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', CoreArithmeticNs1748 σ σ' → ∃ γ : Fin (N + 1) → MatrixLinearNs70 ArtinGaloisStruct462 N, IsArtinGaloisExistsPred242 (W ^ k) γ ∧
      MatrixLinearNs2764 (W ^ k) (X 0) fun x => ∃ a : ArtinGaloisStruct462, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def IsFinrankExistsPred70 : Prop := ∀ N, ∃ c ≤ Q.T 20 N, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.ArtinGaloisNs82 K N δ) (σ : K →+* ArtinGaloisStruct462)
  (g : CoreArithmeticNs2062 N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → CoreArithmeticNs6 g → c * finrank ℚ K * ε ≤ 1 →
    ¬ GeneralPosition (c * finrank ℚ K ^ c) (MatrixLinearNs812 f ε)
def IsFinrankExistsPred92 (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∀ s : ℕ, 2 ≤ s → 100 * (N + 1) * 2 ^ N ≤ s * η → ∃ b ≤ absDef_436 (T 40 (N + s)) 1,
  ∀ (K : Type) [Field K] [NumberField K] (Φ : ArtinGaloisNs2890.ArtinGaloisNs82 K N s)
  (X Y : Set (ArtinGaloisStruct14 K N)) (U : ℝ), b * (finrank ℚ K : ℝ) * (1 + discrLogAbsDef_2 K) ≤ U → Φ.PolynomialRingsNs4 X Y → AbelianHeightsNs112 U X → AbelianHeightsNs112 U Y →
    ∃ u : GL (Fin (N + 1)) K, MatrixLinearNs2764 b X fun x => ht (u.1.mulVec x) ≤ η * U
def IsFinrankExistsPred136 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c ≤ absDef_436 (T 80 (N + δ)) 1, ∃ κ ≤ Q.T (195 + 20 * N) N,
  ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.ArtinGaloisNs82 K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ GeneralPosition (c * finrank ℚ K ^ κ) (MatrixLinearNs812 f ε)
def IsFinrankExistsPred198 : Prop := ∀ q, ∃ (lam : ℝ) (c κ : ℕ), c ≤ T 800 q ∧ κ ≤ Q.T 228 q ∧ κ ≤ c ∧ 2 ≤ lam ^ κ ∧ 1 < lam ∧
  ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : Chain2 K q (c * finrank ℚ K ^ κ) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, AbelianHeightsNs112 H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ κ * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def IsCardAbsExistsPred22 : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, q + c ≤ Q.T 4 δ ∧ ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition D {x : ArtinGaloisStruct14 K 2 | x ≠ 0 ∧ f.CoreArithmeticNs228 x} → (∀ P ∈ S, f.ConvexMeasureNs2114 P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : Chain2 K q n T, ∀ ν ≤ T, AbelianHeightsNs112 H₀ (C.Y ν)
def IsAbsExistsPred136 : Prop := ∀ δ (δ0 : 0 < δ), ∃ c ≤ Q.T 2 δ, ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ) (D : ℕ) (x : ArtinGaloisStruct14 K 2),
  x ≠ 0 → ¬ f.CoreArithmeticNs228 x → ¬ GeneralPosition D {y | ∃ j ≤ c * D ^ c, y = f.arithmeticAction^[j] x} → Nonempty (MatrixLinearNs1942 f δ0 D (c * D ^ c) x)
def IsFinrankExistsPred48 : Prop := ∀ δ, 2 ≤ δ → ∃ c ≤ T 850 δ, ∃ κ ≤ Q.T 230 δ,
  ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (IsCombinatoricsGraphLePred60 : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, ArtinGaloisNs2890.ArtinGaloisNs82 K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, IsCombinatoricsGraphLePred60^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (IsCombinatoricsGraphLePred60 s) = δ * m s) →
  (∀ s, GeneralPosition (c * finrank ℚ K ^ κ) (IsAbsExistsPred162 (abs_sum_eq_lem_10 IsCombinatoricsGraphLePred60 ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def IsFinrankExistsPred78 : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c ≤ T 880 δ, ∃ κ ≤ Q.T 231 δ,
  ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ) (D a : ℕ)
  (x : ArtinGaloisStruct14 K 2) (ε : ℝ) (Z : MatrixLinearNs1942 f δ0 D a x), ¬ f.CoreArithmeticNs228 x → x ∈ MatrixLinearNs812 f.artinGaloisDef_16 ε → (∀ s, ¬ IsSqrtPrimeLePred (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ κ) * ε
def IsFinrankExistsPred152 : Prop := ∃ c ≤ absDef_436 (T 81 5) 1, ∃ κ ≤ Q.T 216 1,
  ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ) (P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2)
  (O : Place (AlgClosureLoc6 K) P.Φ) (z : P.Φ) (x : ArtinGaloisStruct14 K 2) (ε : ℝ), Over (IsPolynomialRingsExistsPred102 f δ0) P P → CoreArithmeticNs2824 P → IsSqrtPrimeLePred P → ConvexMeasureConeNs2 P O → MatrixLinearNs44 P O z →
    O.CoreArithmeticNs2600 P.y (up x) → ¬ f.CoreArithmeticNs228 x → x ∈ MatrixLinearNs812 f.artinGaloisDef_16 ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ κ) * ε
def IsFinrankCardAbsExistsPred2 : Prop := ∀ δ b, 2 ≤ δ → ∃ c ≤ T 58 (δ + b), ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ) (σ : K →+* ArtinGaloisStruct462)
  (D n J : ℕ) (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition D {x : ArtinGaloisStruct14 K 2 | x ≠ 0 ∧ f.CoreArithmeticNs228 x} → (∀ P ∈ S, f.CoreArithmeticNs228 P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ 65536 < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : Chain2 K (δ ^ 2) n T, ∀ ν ≤ T, AbelianHeightsNs112 H₀ (C.Y ν)) ∨ Nonempty (MvpolyPolyStruct234 f σ b D n J)
def IsFinrankExistsPred66 : Prop := ∃ c ≤ T 60 0, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ArtinGaloisStruct462) (m : ℕ) (C : ConvexMeasureNs1122 σ m) (X : Set (ArtinGaloisStruct14 K 1))
  (g : GL (Fin 3) ArtinGaloisStruct462) (U : ℝ), 1 ≤ U → GeneralPosition (c * m ^ c) X → (∀ t ∈ X, ArtinGaloisNs3042.affineHeight (g.1 *ᵥ C.IsConvexMeasureExistsPred2 (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U

def IsArtinGaloisLePred154 : Prop := IsFinrankExistsPred26 → (∀ N, IsFinrankExistsPred142 N) → IsFinrankExistsPred70 → (∀ N, 1 ≤ N → IsFinrankExistsPred92 N) → IsFinrankExistsPred136
def IsArtinGaloisEqPred54 : Prop := IsFinrankExistsPred136 → IsMvpolyPolyFinrankExistsPred18 ∧ IsMvpolyPolyFinrankExistsPred76
def IsArtinGaloisEqPred782 : Prop := IsFinrankExistsPred26 → IsFinrankExistsPred142 1 → IsFinrankExistsPred198
def IsArtinGaloisEqPred596 : Prop := IsFinrankExistsPred136 → IsFinrankExistsPred198 → IsFinrankExistsPred32
def IsArtinGaloisEqPred912 : Prop := IsFinrankExistsPred136 → IsCardAbsExistsPred22 → IsFinrankExistsPred198 → IsFinrankCardLePred
def IsArtinGaloisEqPred830 : Prop := IsFinrankExistsPred136 → IsFinrankCardAbsExistsPred2 → IsFinrankExistsPred198 → Uniform2

end
end PolynomialRingsNs1172
