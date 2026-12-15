import Proofs.ArtinGalois.ConvexMeasureGenNsCone2
import Proofs.LinearRecurrence.AbelianHeightsNs314CombinatoricsGraphNs1064

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1148.AbelianHeightsNs314
open Filter Topology Metric MvPolynomial ArtinGaloisNs3042
open Function (Injective Surjective Bijective)
open WittSubspaceNs368.ConvexMeasureGenNs (E IsMatrixLinearExistsPred16 IsTensorLiouvilleExistsPred64)

def IsMvpolyPolyIdealLePred6 {ι : Type} (I : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) := {x | I ≤ polyIdealPrimeDef ℂ x}
structure CoreArithmeticNs2796 {ι κ : Type} [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ)) (f : (ι → ℂ) → κ → ℂ)
    (N : ℕ) (w : MvPolynomial κ ℂ) : Prop where
  ne : w ∉ J
  maps : Continuous f ∧ Set.MapsTo f (IsMvpolyPolyIdealLePred6 I) (IsMvpolyPolyIdealLePred6 J)
  card : ∀ x ∈ IsMvpolyPolyIdealLePred6 J, eval x w ≠ 0 → {y ∈ IsMvpolyPolyIdealLePred6 I | f y = x}.Finite ∧ {y ∈ IsMvpolyPolyIdealLePred6 I | f y = x}.ncard = N
  lift : ∀ n a r (s : E n → κ → ℂ), CombinatoricsGraphNs1064 s a r → (∀ z ∈ ball a r, s z ∈ IsMvpolyPolyIdealLePred6 J ∧ eval (s z) w ≠ 0) → ∃ σ : Fin N → E n → ι → ℂ,
    (∀ j, CombinatoricsGraphNs1064 (σ j) a r) ∧ ∀ z ∈ ball a r, Injective (σ · z) ∧ Set.range (σ · z) = {y ∈ IsMvpolyPolyIdealLePred6 I | f y = s z}
  norm_integral_eq_of_measurable_lem : ∀ P, ∃ Q, (P ∉ I → Q ∉ J) ∧ (∀ y ∈ IsMvpolyPolyIdealLePred6 I, eval y P = 0 → eval (f y) Q = 0) ∧
    ∀ x ∈ IsMvpolyPolyIdealLePred6 J, eval x w ≠ 0 → eval x Q = ∏ᶠ y ∈ {y ∈ IsMvpolyPolyIdealLePred6 I | f y = x}, eval y P
def MvpolyPolyIdealStruct148 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ))
  (f : κ → MvPolynomial ι ℂ), I.IsPrime → IsIntegrallyClosed (MvPolynomial κ ℂ ⧸ J) → (∀ P, P ∈ J ↔ bind₁ f P ∈ I) →
  (∀ i, ∃ χ : Polynomial (MvPolynomial κ ℂ), χ.Monic ∧ χ.eval₂ (bind₁ f).toRingHom (X i) ∈ I) →
    ∃ N w, 0 < N ∧ CoreArithmeticNs2796 I J (fun y k => eval y (f k)) N w
def IsMatrixLinearEqPred1446 : Prop := (∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] I J (K : Ideal (MvPolynomial μ ℂ)) (f : (ι → ℂ) → κ → ℂ) g N N' w w',
    K.IsPrime → CoreArithmeticNs2796 I J f N w → CoreArithmeticNs2796 J K g N' w' → ∃ w'', CoreArithmeticNs2796 I K (g ∘ f) (N' * N) w'') ∧
  ∀ (ι : Type) [Fintype ι] n I (f : (ι → ℂ) → E n) N w (s : E n → ι → ℂ) z, CoreArithmeticNs2796 I ⊥ f N w → eval z w ≠ 0 → ContinuousAt s z →
    (∀ᶠ u in 𝓝 z, s u ∈ IsMvpolyPolyIdealLePred6 I ∧ f (s u) = u) → map s (𝓝 z) = 𝓝[IsMvpolyPolyIdealLePred6 I] s z
variable (S : WittSubspaceNs1120 ℂ)
abbrev t (x : S.ι → ℂ) : E S.n := x ∘ Sum.inl
structure ConvexMeasureNs1758 (N e : ℕ) : Prop where
  le : S.d ≤ N ∧ 0 < e
  F : ∀ i, ∃ w, CoreArithmeticNs2796 S.I S.I S.matrix_linear_exists_lem_20^[i] (N ^ i) w
  T : ∀ i, ∃ w, CoreArithmeticNs2796 S.I ⊥ (t S ∘ S.matrix_linear_exists_lem_20^[i]) (e * N ^ i) w
  core_arithmetic_eq_lem_25148 : ∃ C ≥ (1 : ℝ), ∀ i, ∀ y ∈ IsMvpolyPolyIdealLePred6 S.I, ‖y‖ ^ S.d ^ i ≤ C ^ S.d ^ i * ‖t S (S.matrix_linear_exists_lem_20^[i] y)‖
def IsPolynomialRingsExistsPred364 : Prop := ∀ S : WittSubspaceNs1120 ℂ, ∃ N e, ConvexMeasureNs1758 S N e
def IsSubmodulePropPred4 (P : WittSubspaceNs1120 ℂ → ℕ → Prop) : Prop := ∀ S N e, ConvexMeasureNs1758 S N e → P S N
def CoreArithmeticNs3758 (i : ℕ) (a : E S.n) (r : ℝ) {J : Type} (σ : J → E S.n → S.ι → ℂ) : Prop := (∀ j, CombinatoricsGraphNs1064 (σ j) a r) ∧
  ∀ z ∈ ball a r, Injective (σ · z) ∧ ∀ j, σ j z ∈ IsMvpolyPolyIdealLePred6 S.I ∧ t S (S.matrix_linear_exists_lem_20^[i] (σ j z)) = z
def CoreArithmeticNs812 (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) : Prop := 0 < r ∧ CombinatoricsGraphNs1064 s a r ∧ ∀ z ∈ ball a r, s z ∈ IsMvpolyPolyIdealLePred6 S.I ∧ t S (s z) = z
def ConvexMeasureNs2090 : Prop := IsSubmodulePropPred4 fun S N => ∀ P ∉ S.I, ∃ C : ℝ, ∀ i a (r δ : ℝ) (J : Type) [Fintype J] σ, 0 < δ → δ ≤ r → CoreArithmeticNs3758 S i a r σ →
  (∀ j : J, ∃ z ∈ ball a (r - δ), eval (σ j z) P = 0) → (Fintype.card J : ℝ) ≤ C * (N / S.d) ^ i * (r / δ) ^ (2 * S.n)
def IsMvpolyPolyExistsPred142 : Prop := IsSubmodulePropPred4 fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, CoreArithmeticNs812 S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), 3 * N ^ i ≤ 4 * m ∧ CoreArithmeticNs3758 S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32),
    S.matrix_linear_exists_lem_20^[i] (σ j z) = s z ∧ ‖σ j z - σ j a‖ ≤ ε ∧ ∀ k ≤ i, eval (S.matrix_linear_exists_lem_20^[k] (σ j z)) P ≠ 0
def IsNormExistsPred56 (Q : S.R) (D : ℝ) : Prop := 1 ≤ D ∧ ∃ K : ℝ, ∃ w ∉ S.I, ∀ x ∈ IsMvpolyPolyIdealLePred6 S.I, eval x w ≠ 0 → ‖eval x Q‖ ≤ K * (1 + ‖x‖) ^ D
def IsExpNormExistsPred16 : Prop := IsSubmodulePropPred4 fun S _ => ∀ (a : E S.n) (ρ R : ℝ), 0 < ρ → ∃ C > (0 : ℝ), ∀ Q D (M : ℝ), IsNormExistsPred56 S Q D →
  (∀ y ∈ IsMvpolyPolyIdealLePred6 S.I, t S y ∈ ball a ρ → ‖eval y Q‖ ≤ M) → ∀ y₀ ∈ IsMvpolyPolyIdealLePred6 S.I, ‖y₀‖ ≤ R → ‖eval y₀ Q‖ ≤ M * Real.exp (C * D)
def IsExpNormExistsPred6 : Prop := IsSubmodulePropPred4 fun S _ => ∃ Δ ∉ S.I, ∀ x ∈ IsMvpolyPolyIdealLePred6 S.I, eval x Δ ≠ 0 → ∀ V ∈ 𝓝[IsMvpolyPolyIdealLePred6 S.I] x, ∀ R : ℝ, ∃ C > (0 : ℝ), ∀ Q D, IsNormExistsPred56 S Q D →
  ∀ y₀ ∈ IsMvpolyPolyIdealLePred6 S.I, ‖y₀‖ ≤ R → ∃ y ∈ V, y ∈ IsMvpolyPolyIdealLePred6 S.I ∧ ‖eval y₀ Q‖ ≤ ‖eval y Q‖ * Real.exp (C * D)
def IsArtinGaloisEqPred1606 : Prop := IsSubmodulePropPred4 fun S N => ∀ w, CoreArithmeticNs2796 S.I S.I S.matrix_linear_exists_lem_20 N w → ∀ᶠ R : ℝ in atTop, ∃ C > (0 : ℝ), ∀ Q Q' D, IsNormExistsPred56 S Q D →
  (∀ x ∈ IsMvpolyPolyIdealLePred6 S.I, eval x w ≠ 0 → eval x Q' = ∏ᶠ y ∈ {y ∈ IsMvpolyPolyIdealLePred6 S.I | S.matrix_linear_exists_lem_20 y = x}, eval y Q) → IsNormExistsPred56 S Q' (D * (N / S.d)) ∧
    ∀ y₀ ∈ IsMvpolyPolyIdealLePred6 S.I, ‖y₀‖ ≤ R → ∃ y₁ ∈ IsMvpolyPolyIdealLePred6 S.I, ‖y₁‖ ≤ R ∧ (‖eval y₀ Q‖ * Real.exp (-(C * D))) ^ N ≤ ‖eval y₁ Q'‖
def IsExpNcardTotDegEventuallyPred : Prop := IsSubmodulePropPred4 fun S N => ∀ᶠ R : ℝ in atTop, ∃ C : ℝ, ∀ P : S.R, ∀ y₀ ∈ IsMvpolyPolyIdealLePred6 S.I, ‖y₀‖ ≤ R → ∀ a r s, CoreArithmeticNs812 S a r s → ∀ᶠ i in atTop, ∃ z ∈ ball a r,
  {y ∈ IsMvpolyPolyIdealLePred6 S.I | S.matrix_linear_exists_lem_20^[i] y = s z}.Finite ∧ (∀ y ∈ IsMvpolyPolyIdealLePred6 S.I, S.matrix_linear_exists_lem_20^[i] y = s z → ‖y‖ ≤ R) ∧ ∀ T > (0 : ℝ),
    ({y ∈ IsMvpolyPolyIdealLePred6 S.I | S.matrix_linear_exists_lem_20^[i] y = s z ∧ ‖eval y P‖ < ‖eval y₀ P‖ * Real.exp (-(T * (P.totalDegree + 1)))}.ncard : ℝ) * T ≤ C * N ^ i
def IsPolynomialRingsNeZeroPred2 (h : S.R) (i : ℕ) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) (g : E S.n → E S.n) : Prop :=
  CombinatoricsGraphNs1064 g a r ∧ ∀ z ∈ ball a r, g z ∈ ball a' (r' / 8) ∧ S.matrix_linear_exists_lem_20^[i] (s' (g z)) = s z ∧ ∀ k ≤ i, eval (S.matrix_linear_exists_lem_20^[k] (s' (g z))) h ≠ 0
def MatrixLinearNs100 (N : ℕ) (h : S.R) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) : Prop :=
  ∀ π > 0, ∃ c : ℕ, ∃ᶠ i in atTop, π ∣ i ∧ ∃ (m : ℕ) (g : Fin m → E S.n → E S.n), N ^ i ≤ c * m ∧ (∀ j, IsPolynomialRingsNeZeroPred2 S h i a r s a' r' s' (g j)) ∧
    ∀ z ∈ ball a r, Injective (g · z)
def IsPolynomialRingsExistsPred226 : Prop := IsSubmodulePropPred4 fun S N => ∀ h ∉ S.I, ∃ a r s, CoreArithmeticNs812 S a r s ∧ (∀ z ∈ ball a r, s z ≠ 0 ∧ map s (𝓝 z) = 𝓝[IsMvpolyPolyIdealLePred6 S.I] s z) ∧ MatrixLinearNs100 S N h a r s a r s
def IsDerivNormExistsPred6 : Prop := ∀ n (a : E n) (r : ℝ) (g : E n → E n), 0 < r → CombinatoricsGraphNs1064 g a r → Set.MapsTo g (ball a r) (ball a (r / 8)) →
  (∀ z ∈ ball a (r / 4), ‖fderiv ℂ g z‖ ≤ 1 / 2 ∧ ∀ z' ∈ ball a (r / 4), ‖g z - g z'‖ ≤ ‖z - z'‖ / 2) ∧ ∃ p ∈ ball a (r / 8), g p = p
def MvpolyPolyStruct118 : Prop := IsSubmodulePropPred4 fun S N => ∀ h a r s π g₀ p, CoreArithmeticNs812 S a r s → MatrixLinearNs100 S N h a r s a r s → 0 < π → IsPolynomialRingsNeZeroPred2 S h π a r s a r s g₀ → p ∈ ball a r → g₀ p = p →
  ∀ q : E S.n → ℂ, AnalyticAt ℂ q p → (∀ᶠ x in 𝓝 p, (∃ i g, IsPolynomialRingsNeZeroPred2 S h (π * i) a r s a r s g ∧ g p = x) → q x = 0) → q =ᶠ[𝓝 p] 0
def IsMatrixLinearEqPred862 : Prop := IsPolynomialRingsExistsPred364 → IsPolynomialRingsExistsPred226 → IsDerivNormExistsPred6 → IsSubmoduleAbsExistsPred60 → MvpolyPolyStruct118 → IsTensorLiouvilleExistsPred64

end PolynomialRingsNs1148.AbelianHeightsNs314
