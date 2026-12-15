import Proofs.MatrixLinear.ArtinGaloisNs1838MvpolyPolySupp
import Proofs.MatrixLinear.MatrixLinearNs2294MatrixLinearNs1998

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.LT.A CoreArithmeticNs1734
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)

structure MatrixLinearNs1644 (D : PolynomialRingsNs280) (𝔱 : MatrixLinearNs1520 D.n) {l : ℕ} (H : ArtinGaloisNs1828 D.n l) (P : CoreArithmeticNs1920 D.n ℂ) : Prop where
  matrix_linear_mem_of_mvpoly_poly_lem_134 : CoreArithmeticNs3762.ContainsSpecialLinear D D.y₀ 𝔱
  σ : Std H
  un : IsUnit P
  hm : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P
  matrix_linear_le_lem_378 : ∀ x, P *ᵥ x ∈ core_arithmetic_le_lem 𝔱 ↔ x ∈ IsMatrixLinearExistsPred476 H
  sj : ∀ σ : LinearRecurrenceNs94, MatrixLinearNs492 H H (P⁻¹ * P.map σ)
def IsMatrixLinearEqPred828 : Prop := ∀ D C (g : CoreArithmeticNs3436 D C), MatrixLinearNs1644 D g.𝔱 g.H₀ g.P₀
def IsValExistsPred30 : Prop := ∀ D 𝔱 l (H : ArtinGaloisNs1828 D.n l) P, Top.IsMvpolyPolyMvpolyExistsPred18 D → MatrixLinearNs1644 D 𝔱 H P → ∀ o, H.wt o ≠ 0 →
  (∃ σ, B D.L (mvpoly_poly_eq_lem_10 D.y₀) (S σ (P *ᵥ artin_galois_le_lem_2990 o)) ≠ 0) ∧ ∃ W, PolynomialRingsNs1070 D.L W ∧ P *ᵥ artin_galois_le_lem_2990 o ∈ W ∧ ∀ σ,
    (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧ S σ (P *ᵥ artin_galois_le_lem_2990 o) = c • P *ᵥ artin_galois_le_lem_2990 o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ artin_galois_le_lem_2990 o)) z = 0
def IsSubmoduleAbsIffPred16 : Prop := ∀ D 𝔱 l (H : ArtinGaloisNs1828 D.n l) P s op m ν h h_eq_hyp_7248, MatrixLinearNs1644 D 𝔱 H P → MatrixLinearNs2754 H s op m ν h → H.wt h_eq_hyp_7248 ≠ 0 →
  B D.L (mvpoly_poly_eq_lem_10 D.y₀) (P *ᵥ artin_galois_le_lem_2990 h_eq_hyp_7248) ≠ 0 → (∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ : LinearRecurrenceNs94, (P⁻¹ * P.map σ) a h_eq_hyp_7248 ≠ 0) →
  ∃ T, CoreArithmeticNs3762.IsFinrankEqZeroPred D.y₀ 𝔱 T ∧ core_arithmetic_le_lem T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ artin_galois_le_lem_2990 o ∨ v = P *ᵥ artin_galois_le_lem_2990 (op o)}
def IsMatrixLinearExistsPred364 : Prop := (∀ a : ℂ, IsAlgebraic ℚ a → ∃ c, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = a) ∧ ∀ p (e : Loc p), 2 < p →
  (∀ w (k : ℕ), e.artinGaloisDef_1360 w = w → ∃ z : ℤ, (p : e.W) ^ k ∣ w - z) ∧
  (∀ (s₀ d : e.W) (s : ℂ), IsUnit s₀ → (p : e.W) ∣ d - s₀ ^ 2 → s ^ 2 = e.ι d → ∃ w, (e.ι w : ℂ) = s ∧ ((p : e.W) ∣ w - s₀ ∨ (p : e.W) ∣ w + s₀)) ∧
  ∃ ζ : e.Wˣ, e.artinGaloisDef_1360 ζ = ζ⁻¹.1 ∧ ∀ k : ℤ, ¬ (p + 1 : ℤ) ∣ k → IsUnit ((ζ ^ k).1 - 1)
def IsPrimeExistsPred38 : Prop := ∀ (D : PolynomialRingsNs280) p (v : CoreArithmeticNs3762.CoreArithmeticNs226 p) (g g' : CoreArithmeticNs1920 D.n ℂ), ∀ y ∈ D.X, p.Prime → L.MatrixLinearNs2814 D.L g → g * g' = 1 → (∀ σ : LinearRecurrenceNs94, g.map σ = g) →
  g *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y → (∀ i j, g i j ∈ v.V ∧ g' i j ∈ v.V) → ∃ θ, coeff_deg_sum_mem_lem θ = g ∧ CoreArithmeticNs170 D p θ ∧ mvpoly_poly_eq_lem_4 θ y = y
def CoreArithmeticNs1770 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => (∃ P P' : CoreArithmeticNs1920 D.n e.W, mvpolyPolyDef_574 e P = e.P₀ ∧ mvpolyPolyDef_574 e P' = e.P₀⁻¹) ∧ ∀ (J : Set (Fin D.n)) (x : IsPolynomialRingsEqPred490 D.n e.W) (k : ℕ),
  (∀ (σ : LinearRecurrenceNs94) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.artinGaloisDef_1360 (x i) = x i ∧ (i ∉ J → x i = 0)) →
  ∃ (a : IsPolynomialRingsEqPred490 D.n ℚ) (x' : IsPolynomialRingsEqPred490 D.n e.W), mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
    ∀ i, e.artinGaloisDef_1360 (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i
def MatrixLinearNs2598 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ ν (z : e.Wˣ) (k : ℕ), e.artinGaloisDef_1360 z = z → ∃ (θ : CoreArithmeticNs1920 D.n ℚ) (u : Fin e.l₀ → e.Wˣ), CoreArithmeticNs170 D p θ ∧
  mvpoly_poly_eq_lem_4 θ D.y₀ = D.y₀ ∧ coeff_deg_sum_mem_lem θ * e.P₀ = e.P₀ * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) ∧ (∀ k, e.artinGaloisDef_1360 (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (complex_analytic_eq_lem_4 u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : LinearRecurrenceNs94) V, MatrixLinearNs2518 e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → complex_analytic_eq_lem_4 u w = 1)
def IsMatrixLinearEqPred462 : Prop := IsNcardAbsExistsPred22 → IsMatrixLinearEqPred828 → MatrixLinearNs2598 → IsMatrixLinearExistsPred372

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
