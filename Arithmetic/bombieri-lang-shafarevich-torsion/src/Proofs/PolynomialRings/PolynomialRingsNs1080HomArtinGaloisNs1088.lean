import Proofs.MatrixLinear.CoreArithmeticNs2796CoreArithmeticNs3170
import Proofs.PolynomialRings.PolynomialRingsNs1080PolynomialRingsNs10
import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass
import Proofs.MatrixLinear.PolynomialRingsNs1864ArtinGaloisJoin
set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080
open MvPolynomial Filter DynamicalSetting PolynomialRingsNs2250.A PolynomialRingsNs1864
abbrev ArtinGaloisNs1088 (N : ℕ) := Fin (N + 1) → ℂ
abbrev CoreArithmeticNs3880 (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
section IsCombinatoricsGraphIffPred16
variable {ι : Type} (b : ℕ)
def LinearRecurrenceNs138 (U Z : Set (ι → ℂ)) : Prop := ∃ A : Fin b → CoreArithmeticNs226 ι, (∀ i, (A i).totalDegree ≤ b) ∧ Z = {x ∈ U | ∀ i, eval x (A i) = 0}
def IsTotDegExistsPred16 (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∀ π : Fin r → CoreArithmeticNs226 ι, (∀ i, (π i).totalDegree ≤ 1) →
  ∃ A : CoreArithmeticNs226 (Fin r), A ≠ 0 ∧ A.totalDegree ≤ b ∧ ∀ x ∈ S, eval (ev π x) A = 0
def IsTotDegExistsPred6 (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∃ (π : Fin r → CoreArithmeticNs226 ι) (B : CoreArithmeticNs226 (Fin r)), (∀ i, (π i).totalDegree ≤ 1) ∧ B ≠ 0 ∧ B.totalDegree ≤ b ∧
  ∀ t, eval t B ≠ 0 → ∃ x ∈ S, ev π x = t
def IsMvpolyPolyEqZeroPred22 (Z : Set (ι → ℂ)) : Prop := ∃ r ≤ b, ∃ a ≤ b, IsTotDegExistsPred6 b r Z ∧ IsTotDegExistsPred16 a (r + 1) Z ∧
  ∀ A : CoreArithmeticNs226 ι, A.totalDegree ≤ a → (∀ x ∈ Z, eval x A = 0) ∨ IsTotDegExistsPred16 b r {x ∈ Z | eval x A = 0}
variable {N M d : ℕ}
def MatrixLinearNs2262 (Y : Set (ArtinGaloisNs1088 N)) : Prop := LinearRecurrenceNs138 b {x | x ≠ 0} Y ∧ IsMvpolyPolyEqZeroPred22 b Y ∧ ∀ x ∈ Y, ∀ c : ℂ, c ≠ 0 → c • x ∈ Y
def IsPolynomialRingsNeZeroPred10 (Γ : Set (CoreArithmeticNs3880 N M)) : Prop := LinearRecurrenceNs138 b (absDef_100 ℂ N M) Γ ∧ IsMvpolyPolyEqZeroPred22 b Γ ∧
  ∀ p ∈ Γ, ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (p ∘ .inl)) (t • (p ∘ .inr)) ∈ Γ
def IsMatrixLinearExistsPred280 (θ : PolynomialRingsNs582 ℂ M d) (q : ℕ) (κ : ℂ) (R : Set (CoreArithmeticNs3880 M M)) : Prop := κ ≠ 0 ∧ (∀ x : ArtinGaloisNs1088 M, Sum.elim x (0 : ArtinGaloisNs1088 M) ∈ R → x = 0) ∧
  ∀ x y, Sum.elim x y ∈ R → (∀ c : ℂ, Sum.elim (c • x) (c ^ q • y) ∈ R) ∧ Sum.elim (θ.matrix_linear_exists_lem_20 x) (κ • θ.matrix_linear_exists_lem_20 y) ∈ R
def IsTotDegExistsPred12 (θ : PolynomialRingsNs582 ℂ M d) (S : Set (ArtinGaloisNs1088 M)) : Prop := ∃ q ≤ b, ∃ κ R, ∃ g : CoreArithmeticNs226 (Fin (M + 1)), 2 ≤ q ∧ LinearRecurrenceNs138 b Set.univ R ∧ IsMatrixLinearExistsPred280 θ q κ R ∧ g.totalDegree ≤ b ∧
  (∃ x ∈ S, eval x g ≠ 0) ∧ ∀ x ∈ S, eval x g ≠ 0 → ∃ y ∈ S, Sum.elim x y ∈ R
def CoreArithmeticNs3798 (f : PolynomialRingsNs582 ℂ N d) (Y : Set (ArtinGaloisNs1088 N)) : Prop := MatrixLinearNs2262 b Y ∧ ∃ n ≤ b, ∃ j ≤ b, ∃ M ≤ b, ∃ (θ : PolynomialRingsNs582 ℂ M (d ^ j)) (S : Set (ArtinGaloisNs1088 M)) (Γ Z : Set (CoreArithmeticNs3880 N M)) (g : CoreArithmeticNs226 _),
  1 ≤ j ∧ MatrixLinearNs2262 b S ∧ IsTotDegExistsPred12 b θ S ∧ IsPolynomialRingsNeZeroPred10 b Γ ∧ IsPolynomialRingsNeZeroPred10 b Z ∧ Z ⊆ Γ ∧ (∀ p ∈ Γ, Sum.elim (f.matrix_linear_exists_lem_20^[j] (p ∘ .inl)) (θ.matrix_linear_exists_lem_20 (p ∘ .inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.matrix_linear_exists_lem_20^[n] '' Y ∧ g.totalDegree ≤ b ∧ (∃ p ∈ Z, eval p g ≠ 0) ∧
      ∀ p ∈ Γ, p ∘ .inr ∈ S → eval p g ≠ 0 → p ∈ Z
def CoreArithmeticNs1252 (f : PolynomialRingsNs582 ℂ N d) (Z : Set (ArtinGaloisNs1088 N)) : Prop := ∀ x ∈ Z, ∃ V, x ∈ V ∧ V ⊆ Z ∧ CoreArithmeticNs3798 b f V
def CoreArithmeticNs2236 [Fintype ι] (Λ : ℕ) (y : ι → ℂ) : Prop := ∃ e ≤ b, ∃ q ≤ b, ∃ a a' : (Fin e → ι) → ℤ, 0 < e ∧ mvpolyPolySuppDef a ≤ b ∧ 0 < q ∧ 3 ^ (Λ * e) * mvpolyPolySuppDef a' ≤ q ∧
  q * sum_eq_lem_42 a (fun u => ∏ i, y (u i)) = sum_eq_lem_42 a' (fun u => ∏ i, y (u i)) ∧ sum_eq_lem_42 a (fun u => ∏ i, y (u i)) ≠ 0
def CoreArithmeticNs1952 (f : PolynomialRingsNs582 ℂ N d) : Prop := N ≤ b ∧ ∃ m ≤ b, ∃ G : Fin (N + 1) → Fin (N + 1) → CoreArithmeticNs226 (Fin (N + 1)),
  (∀ i j, IsCoeffTotDegMvpolyLePred b (G i j) ∧ (G i j).IsHomogeneous m) ∧ ∀ x i, x i ^ (m + d) = ∑ j, eval x (G i j) * f.matrix_linear_exists_lem_20 x j
def IsPolynomialRingsExistsPred66 (f : PolynomialRingsNs582 ℂ N d) (Y Z : Set (ArtinGaloisNs1088 N)) : Prop := Sized2 b Z ∧ Z ⊆ Y ∧ CoreArithmeticNs1252 b f Z ∧
  ∃ v ≤ b, CoreArithmeticNs1952 v f ∧ ∀ x ∈ Y, x ∈ Z ∨ ∃ l ≤ b, CoreArithmeticNs2236 b ((v + 2) ^ (v + 5) + 1) (f.matrix_linear_exists_lem_20^[l] x)
def IsCoeffExistsPred14 (g : CoreArithmeticNs226 ι) : Prop := (∀ m, IsAlgebraic ℚ (g.coeff m)) ∧ ∃ e, g.IsHomogeneous e
def core_arithmetic_eq_lem_236 (x : ι → ℂ) : Set (ι → ℂ) := {y | y ≠ 0 ∧ ∀ g, IsCoeffExistsPred14 g → eval x g = 0 → eval y g = 0}
def CoreArithmeticNs742 (y : ι → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (y i)
end IsCombinatoricsGraphIffPred16
def ComplexAnalyticNs36 (k : ℕ) (P : ∀ {N d : ℕ}, PolynomialRingsNs582 ℂ N d → Set (ArtinGaloisNs1088 N) → Prop) : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) Y, IsPolynomialRingsLePred140 k f → Sized2 k Y → P f Y
def PolynomialRingsNs1500 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (CoreArithmeticNs226 ι)) r, ConvexMeasureNs106 p r → ∀ x ∉ IsMvpolyPolyIdealLePred6 p, ∃ (π : Fin (r + 1) → CoreArithmeticNs226 ι) (A₀ : CoreArithmeticNs226 (Fin (r + 1))), (∀ i, (π i).totalDegree ≤ 1) ∧
  eval (ev π x) A₀ ≠ 0 ∧ ∀ A, bind₁ π A ∈ p ↔ A₀ ∣ A
def PolynomialRingsStruct272 : Prop := ∀ (ι : Type) [Fintype ι] b (Z : Set (ι → ℂ)), IsMvpolyPolyEqZeroPred22 b Z → Z.Nonempty ∧ ∀ A B : CoreArithmeticNs226 ι, (∀ x ∈ Z, eval x (A * B) = 0) →
  (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def IdealPrimeStruct74 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (CoreArithmeticNs226 ι)) (Z : Set (ι → ℂ)), p.IsPrime → Z ⊆ IsMvpolyPolyIdealLePred6 p → Z ∈ gen p → ∀ᶠ b in atTop, IsMvpolyPolyEqZeroPred22 b Z
def IsSchemesCurvesExistsPred78 : Prop := ∀ N M, (∀ Y : Set (ArtinGaloisNs1088 N), (∀ b, MatrixLinearNs2262 b Y → SchemesCurvesPointsNs Y) ∧ (SchemesCurvesPointsNs Y → ∀ᶠ b in atTop, MatrixLinearNs2262 b Y)) ∧
  (∀ Γ : Set (CoreArithmeticNs3880 N M), (∀ b, IsPolynomialRingsNeZeroPred10 b Γ → IsArtinGaloisNeZeroPred Γ) ∧ (IsArtinGaloisNeZeroPred Γ → ∀ᶠ b in atTop, IsPolynomialRingsNeZeroPred10 b Γ)) ∧ ∀ R : Set (CoreArithmeticNs3880 N M), Closed2 Set.univ R → ∀ᶠ b in atTop, LinearRecurrenceNs138 b Set.univ R
def walshHadamardMatrix : Prop := ∀ M d (θ : PolynomialRingsNs582 ℂ M d) q κ R, 2 ≤ d → 0 < q → Closed2 Set.univ R → IsMatrixLinearExistsPred280 θ q κ R →
  (∀ A x y, x ≠ 0 → Sum.elim x y ∈ R → q * complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ) x ≤ complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ) y) ∧
    ∀ i, ∃ P : Polynomial (CoreArithmeticNs226 (Fin (M + 1))), P.Monic ∧ ∀ x y, Sum.elim x y ∈ R → P.eval₂ (eval y) (x i) = 0
def IsPolynomialRingsLePred98 : Prop := ∀ A M d (θ : PolynomialRingsNs582 ℂ M d) S b, 2 ≤ d → SchemesCurvesPointsNs S → IsTotDegExistsPred12 b θ S → IsAbsLtPred16 A θ S
def IsAbsExistsPred302 : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) Y b, 2 ≤ d → CoreArithmeticNs3798 b f Y → IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y
section hom
variable {M D : ℕ} {θ : PolynomialRingsNs582 ℂ M D} {B : Set (ArtinGaloisNs1088 M)} (H : Homogeneous2 θ B) (l : ℕ) (c : PolynomialRingsNs2250.V.V H →ₗ[ℂ] ℂ)
def core_arithmetic_le_lem_90 (p : PolynomialRingsNs2250.V.V H × PolynomialRingsNs2250.V.U H) : ArtinGaloisNs1088 M := Complex.exp (c p.1) • H.Φ ((l : ℂ) • p.1, (l : ℂ) ^ 2 • p.2)
def MatrixLinearNs328 : Prop := ∀ z₀ ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∀ (a : PolynomialRingsNs2250.V.V H →ᵃ[ℂ] PolynomialRingsNs2250.V.U H) (b : PolynomialRingsNs2250.V.V H →ᵃ[ℂ] ℂ), PolynomialRingsNs2250.V.PolynomialRingsNs8 H z₀ a b → ∃ χ : ℂ, ∀ z u,
  core_arithmetic_le_lem_90 H l c (z + z₀, u + a z) = (χ * Complex.exp (l ^ 2 * b z)) • core_arithmetic_le_lem_90 H l c (z, u)
def CoreArithmeticNs180 (κ : ℂ) : Prop := κ ≠ 0 ∧ ∀ p (t : ℂ), θ.matrix_linear_exists_lem_20 (H.Φ p) = t • H.Φ (PolynomialRingsNs2250.V.PolynomialRingsNs402 H p) → κ • θ.matrix_linear_exists_lem_20 (core_arithmetic_le_lem_90 H l c p) = t ^ l ^ 2 • core_arithmetic_le_lem_90 H l c (PolynomialRingsNs2250.V.PolynomialRingsNs402 H p)
def LinearRecurrenceNs110 : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z₀ ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∀ (a : PolynomialRingsNs2250.V.V H →ᵃ[ℂ] PolynomialRingsNs2250.V.U H) (b : PolynomialRingsNs2250.V.V H →ᵃ[ℂ] ℂ), PolynomialRingsNs2250.V.PolynomialRingsNs8 H (m • z₀) a b → ∀ z u,
  core_arithmetic_le_lem_90 H l c (z + m • z₀, u + a z) = Complex.exp (l ^ 2 * b z) • core_arithmetic_le_lem_90 H l c (z, u)
def matrix_linear_eq_lem_11942 : Set (CoreArithmeticNs3880 M M) := {w | ∃ p, ∃ t : ℂ, w = Sum.elim (t • H.Φ p) (t ^ l ^ 2 • core_arithmetic_le_lem_90 H l c p)}
end hom
def IsMatrixLinearIffPred110 : Prop := IsMatrixLinearLePred62 fun H => ∃ n > 0, ∀ k c, MatrixLinearNs328 H (1 + n * k) c
def IsMatrixLinearIffPred122 : Prop := IsMatrixLinearLePred62 fun H => ∀ l, ∃ c κ, CoreArithmeticNs180 H l c κ
def IsMatrixLinearIffPred138 : Prop := IsMatrixLinearLePred62 fun H => ∀ l c κ, MatrixLinearNs328 H l c → CoreArithmeticNs180 H l c κ → LinearRecurrenceNs110 H l c
def IsDetIffPred6 : Prop := IsMatrixLinearLePred62 fun H => ∀ S p₀ L, PolynomialRingsNs2250.V.WittSubspaceNs24 H S p₀ L → ∃ n > 0, ∀ k c, ∀ v ∈ L, core_arithmetic_le_lem_90 H (1 + n * k) c (p₀ + v) ∈ S
def CoreArithmeticNs2090 : Prop := IsMatrixLinearLePred62 fun {M _ _ _} H => Std H → ∀ l c, 0 < l → LinearRecurrenceNs110 H l c → ∀ x : ArtinGaloisNs1088 M, Sum.elim x (0 : ArtinGaloisNs1088 M) ∈ PolynomialRingsNs2250.V.CoreArithmeticNs1934 (matrix_linear_eq_lem_11942 H l c) → x = 0
def IsPolynomialRingsEventuallyPred14 : Prop := IsMatrixLinearLePred62 fun {_ _ θ _} H => Std H → ∀ S, H.Torsion2 S → ∀ᶠ b in atTop, IsTotDegExistsPred12 b θ S
def IsPolynomialRingsEventuallyPred22 : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) Y, 2 ≤ d → SchemesCurvesPointsNs Y → IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y → ∀ᶠ b in atTop, CoreArithmeticNs3798 b f Y
def IsPolynomialRingsLePred128 : Prop := ∀ (A : ConvexMeasureDynNs2) (ι : Type) [Fintype ι] b Λ (y : ι → ℂ), CoreArithmeticNs2236 b Λ y → Λ ≤ A.h y
def IsConvexMeasureEventuallyPred8 : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d), 2 ≤ d → (∀ A b x, CoreArithmeticNs1952 b f → x ≠ 0 → A.h x ≤ complexAnalyticDef_2 A (combinatoricsGraphDef_36 f) x + ((b + 2) ^ (b + 5) : ℕ)) ∧ ((∀ i, IsCoeffExistsPred14 (f.F i)) → ∃ b, CoreArithmeticNs1952 b f)
def IsPolynomialRingsExistsPred32 : Prop := ∀ n, ∃ c : ℝ, ∀ A, PolynomialRingsNs1864.MatrixLinearNs92 A → ∀ (x : Fin n → ℂ) (Λ : ℕ), x ≠ 0 → (∃ b, CoreArithmeticNs2236 b Λ x) ∨
  ∀ g, IsCoeffExistsPred14 g → eval x g ≠ 0 → ∃ y ∈ core_arithmetic_eq_lem_236 x, CoreArithmeticNs742 y ∧ eval y g ≠ 0 ∧ A.h y ≤ c * (Λ + 1)
def IsPolynomialRingsExistsPred80 : Prop := ∀ N (x : ArtinGaloisNs1088 N), x ≠ 0 → SchemesCurvesPointsNs (core_arithmetic_eq_lem_236 x) ∧ ∀ P : Set (ArtinGaloisNs1088 N), (∀ y ∈ P, ∀ c : ℂ, c ≠ 0 → c • y ∈ P) →
  (∀ g, IsCoeffExistsPred14 g → eval x g ≠ 0 → ∃ y ∈ P ∩ core_arithmetic_eq_lem_236 x, CoreArithmeticNs742 y ∧ eval y g ≠ 0) → IsMvpolyPolyEqZeroPred34 P (core_arithmetic_eq_lem_236 x)
def IsPolynomialRingsExistsPred472 : Prop := ∀ A N d (f : PolynomialRingsNs582 ℂ N d) (x : ArtinGaloisNs1088 N) Λ, PolynomialRingsNs1864.MatrixLinearNs92 A → 2 ≤ d → (∀ i, IsCoeffExistsPred14 (f.F i)) → x ≠ 0 → (∃ l b, CoreArithmeticNs2236 b Λ (f.matrix_linear_exists_lem_20^[l] x)) ∨ IsAbsLtPred16 A f (core_arithmetic_eq_lem_236 x)
def IsPolynomialRingsExistsPred142 : Prop := ∀ n (P : ℕ → (Fin n → ℂ) → Prop), (∀ x ≠ 0, ∃ g, IsCoeffExistsPred14 g ∧ eval x g ≠ 0 ∧ ∀ᶠ b in atTop, ∀ y ∈ core_arithmetic_eq_lem_236 x, eval y g ≠ 0 → P b y) →
  ∀ᶠ b in atTop, ∀ x ≠ 0, P b x
def IsPolynomialRingsEventuallyPred28 : Prop := (∀ N d (f : PolynomialRingsNs582 ℂ N d), 2 ≤ d → (∀ i, IsCoeffExistsPred14 (f.F i)) → ∀ x ∈ f.IsAbsExistsPred370, ∃ y, ∃ c : ℂ, CoreArithmeticNs742 y ∧ x = c • y) ∧
  ∀ N (T : Set (ArtinGaloisNs1088 N)), (∀ x ∈ T, (∀ c : ℂ, c ≠ 0 → c • x ∈ T) ∧ ∃ y, ∃ c : ℂ, CoreArithmeticNs742 y ∧ x = c • y) → ∀ᶠ b in atTop, Sized2 b (PolynomialRingsNs2250.V.CoreArithmeticNs1934 T \ {0})
def IsPolynomialRingsEventuallyPred12 : Prop := ∀ k, ComplexAnalyticNs36 k fun f Y => ∀ᶠ b in atTop, ∃ Z, IsPolynomialRingsExistsPred66 b f Y Z
def IsMatrixDetCardExistsPred : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) (Y Z : Set (ArtinGaloisNs1088 N)) b, 2 ≤ d → (CoreArithmeticNs1252 b f Z → IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Z) ∧ (0 ∉ Y → IsPolynomialRingsExistsPred66 b f Y Z → ∀ A, ∀ x ∈ Y, d ^ b * complexAnalyticDef_2 A (combinatoricsGraphDef_36 f) x < 1 → x ∈ Z)
def IsPolynomialRingsEventuallyPred20 : Prop := (∀ k (P : ℕ → ∀ {N d : ℕ}, PolynomialRingsNs582 ℂ N d → Set (ArtinGaloisNs1088 N) → Prop), (ComplexAnalyticNs36 k fun f Y => ∀ᶠ b in atTop, P b f Y) → ∀ᶠ b in atTop, ComplexAnalyticNs36 k (P b)) ∧
  ∀ N d (f : PolynomialRingsNs582 ℂ N d) (Z : Set (ArtinGaloisNs1088 N)) k, 0 ∉ Z → IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Z → ∀ᶠ b in atTop, Z ⊆ IsAbsExistsPred14 k (Z ∩ IsAbsExistsPred80 f b)
def CoreArithmeticNs3954 : Prop := ∀ L : MatrixLinearNs1998.PolynomialRingsStruct2, L.G fun a _ => ComplexAnalyticNs36 a.unpair.1 fun f Y => ∃ Z, IsPolynomialRingsExistsPred66 a.unpair.2 f Y Z
def MatrixLinearNs68 : Prop := ∀ L : MatrixLinearNs1998.PolynomialRingsStruct2, L.G fun a _ => ComplexAnalyticNs36 a.unpair.1 fun f Z => (∃ b ≤ a.unpair.1, CoreArithmeticNs1252 b f Z) → Z ⊆ IsAbsExistsPred14 a.unpair.1 (Z ∩ IsAbsExistsPred80 f a.unpair.2)
def AbelianHeightsNs558 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ ∀ σ, σ ≤ G σ ∧ ComplexAnalyticNs36 σ fun f Y => let Z := IsAbsExistsPred14 (G σ) (Y ∩ IsAbsExistsPred80 f (T σ))
  Sized2 (G σ) Z ∧ Z ⊆ Y ∧ IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Z ∧ ∀ A, ∀ x ∈ Y, complexAnalyticDef_2 A (combinatoricsGraphDef_36 f) x < 1 / (G σ + 1) → x ∈ Z
def IsPolynomialRingsEqPred758 : Prop := submoduleMatrixDef → IsLogHeightFinrankExistsPred4 → MatrixLinearNs1998.IsPolynomialRingsEqPred1598 → CoreArithmeticNs3954 → MatrixLinearNs68 → IsPolynomialRingsEventuallyPred12 → IsMatrixDetCardExistsPred → IsPolynomialRingsEventuallyPred20 → AbelianHeightsNs558
def IsComputableExistsPred66 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ (∀ σ, σ ≤ G σ) ∧
  ∀ (σ N d : ℕ) (f : PolynomialRingsNs582 ArtinGaloisStruct462 N d) (Y : Set (Fin (N + 1) → ArtinGaloisStruct462)), IsPolynomialRingsLePred140 σ f → Sized2 σ Y →
    let Z := IsAbsExistsPred14 (G σ) (Y ∩ IsAbsExistsPred80 f (T σ))
    Sized2 (G σ) Z ∧ Z ⊆ Y ∧ IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def IsPolynomialRingsEqPred812 : Prop := submoduleMatrixDef → IsLogHeightFinrankExistsPred4 → IsPolynomialRingsEventuallyPred28 → AbelianHeightsNs558 → IsComputableExistsPred66
def IsPolynomialRingsEqPred1486 : Prop := IsComputableExistsPred66 → ConvexMeasureNs28
theorem ideal_exists_of_prime_lem (h : IsComputableExistsPred66) : Quantitative := by
  obtain ⟨G, T, a, b, -, c⟩ := h
  exact ⟨G, T, a, b, c⟩
end PolynomialRingsNs1080
