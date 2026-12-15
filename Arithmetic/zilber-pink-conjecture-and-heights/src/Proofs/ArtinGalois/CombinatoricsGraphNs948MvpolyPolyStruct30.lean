import Proofs.MatrixLinear.WCoreArithmeticNs4008
import Proofs.ArtinGalois.EPolynomialRingsMaps

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open MvPolynomial
open W (CombinatoricsGraphNs186)

abbrev MvpolyPolyStruct30 : Subring ℂ := (integralClosure ℤ ℂ).toSubring
abbrev PolynomialRingsNs2 : Subring ℂ := MatrixLinearNs2372.F.AlgebraicNumbers.toSubring
section
variable {σ R : Type} [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) (x : σ → R) (δ : σ → Derivation ℂ R R)
  (𝔇 : MvPolynomial σ ℂ) (d : ℕ)
def matrixDetDef_42 (K : Subring ℂ) : MvPolynomial σ K →+* R := eval₂Hom ((algebraMap ℂ R).comp K.subtype) x
def MatrixLinearNs2282 (K : Subring ℂ) (r : R) : Prop := (matrixDetDef_42 x K).IsIntegralElem r
def CombinatoricsGraphNs300 : List σ → R →ₗ[ℂ] R
  | [] => .id
  | i :: l => (δ i).toLinearMap ∘ₗ CombinatoricsGraphNs300 l - ((l.length : R) * aeval x (pderiv i 𝔇)) • CombinatoricsGraphNs300 l
structure PolynomialRingsNs748 : Prop where
  dom : IsDomain R ∧ ∀ r, MatrixLinearNs2282 x ⊤ r
  matrixLinearDef_1292 : 1 ∈ V 0 ∧ (∀ i, x i ∈ V 1) ∧ ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k)
  ind : ∀ (s : Finset ℕ) (v : ℕ → R), (∀ k, v k ∈ V k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0
  deriv_sum_eq_of_coeff_lem : ∀ i, (∀ k, ∀ r ∈ V k, δ i r ∈ V (k + d)) ∧ δ i (x i) = aeval x 𝔇 ∧ ∀ l ≠ i, δ i (x l) = 0
  mvpoly_poly_det_exists_lem_2 : 𝔇.IsHomogeneous (d + 1) ∧ aeval x 𝔇 ≠ 0 ∧ ∀ μ, 𝔇.coeff μ ∈ MvpolyPolyStruct30
def PolynomialRingsNs2058 (T : Set R) (n : ℕ) : Prop := ∀ f : Fin (n + 1) → R, (∀ i, f i ∈ T) →
  ∃ P : Fin (n + 1) → MvPolynomial σ ℂ, P ≠ 0 ∧ ∑ i, aeval x (P i) * f i = 0
def ArtinGaloisNs1262 (Δ ν : ℕ) : Prop := PolynomialRingsNs2058 x Set.univ ν ∧ ∃ R₀ : Subalgebra ℂ R, (∀ i, x i ∈ R₀) ∧ PolynomialRingsNs2058 x R₀ Δ ∧ ∀ k, ∀ r ∈ V k,
  ∃ m : Multiset R, r ∈ m ∧ ∀ j, (m.map fun a => Polynomial.X - Polynomial.C a).prod.coeff j ∈ R₀
variable [Fintype σ]
def ArtinGaloisNs1916 (B : ℝ) (k : ℕ) (r : R) : Prop := ∀ (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ), (∀ c, χ (algebraMap ℂ R c) = τ c) →
  ‖χ r‖ ≤ Real.exp B * ‖χ ∘ x‖ ^ k
variable [DecidableEq σ]
def linear_recurrence_eq_zero_of_submodule_matrix_lem_2 (l : List σ) : ℕ := ∏ i, (l.count i).factorial
def polynomial_rings_le_of_nat_deg_lem (n : ℕ) (l : List σ) (r : R) : R := ((n : ℂ) ^ (2 * l.length) / linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l) • CombinatoricsGraphNs300 x δ 𝔇 l r
def CoreArithmeticNs930 (n : ℕ) (P B : ℝ) (k : ℕ) (F : R) : Prop := F ∈ V k ∧ ∀ l, MatrixLinearNs2282 x MvpolyPolyStruct30 (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l F) ∧
  ArtinGaloisNs1916 x (B + l.length * P) (k + l.length * d) (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l F)
variable {m : ℕ} (φ : Fin m → R) (κ : Fin m → ℕ)
def complex_analytic_eq_lem_98 (k : ℕ) : Set R := {g | ∃ (a : Fin m) (μ : σ →₀ ℕ), μ.degree + κ a = k ∧ g = aeval x (monomial μ (1 : ℂ)) * φ a}
def CoreArithmeticNs3620 (K : Set ℂ) (k : ℕ) (r : R) : Prop := r ∈ AddSubmonoid.closure {u | ∃ c ∈ K, ∃ g ∈ complex_analytic_eq_lem_98 x φ κ k, u = c • g}
structure ArtinGaloisNs2104 {A : Type} (ev : A → ℂ → R →ₐ[ℂ] ℂ) (O : A → ℕ → Ideal R) : Prop where
  hom : ∀ y t k, ∀ r ∈ V k, ev y t r = t ^ k * ev y 1 r
  ord : ∀ y, O y 0 = ⊤ ∧ ∀ j, ∀ r ∈ O y (j + 1), r ∈ O y j ∧ ev y 1 r = 0
  deriv_sum_eq_of_coeff_lem : ∀ y j k, ∀ r ∈ V k, (r ∈ O y (j + 1) → ∀ i, δ i r ∈ O y j) ∧
    (ev y 1 (aeval x 𝔇) ≠ 0 → ev y 1 r = 0 → (∀ i, δ i r ∈ O y j) → r ∈ O y (j + 1))
structure CoreArithmeticNs112 (n : ℕ) (P C : ℝ) (K : IntermediateField ℚ ℂ) : Prop where
  pos : 0 < n ∧ FiniteDimensional ℚ K ∧ ∀ a, MatrixLinearNs2282 x MvpolyPolyStruct30 (φ a)
  gen : ∀ k, (∀ r ∈ V k, MatrixLinearNs2282 x PolynomialRingsNs2 r → CoreArithmeticNs3620 x φ κ Set.univ k r) ∧ ∀ g ∈ complex_analytic_eq_lem_98 x φ κ k, CoreArithmeticNs930 V x δ 𝔇 d n P (C + k * P) k g ∧
    ∀ l, CoreArithmeticNs3620 x φ κ K (k + l.length * d) (CombinatoricsGraphNs300 x δ 𝔇 l g)
end
def IsArtinGaloisLePred52 (P : ∀ (_ e : ℕ) {R : Type} [CommRing R] [Algebra ℂ R], (ℕ → Submodule ℂ R) → (Fin (e + 1) → R) →
    (Fin (e + 1) → Derivation ℂ R R) → MvPolynomial (Fin (e + 1)) ℂ → ℕ → Prop) : Prop :=
  ∀ e, ∃ c, ∀ (R : Type) [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) x δ 𝔇 d, PolynomialRingsNs748 V x δ 𝔇 d → P c e V x δ 𝔇 d

def IsSubmoduleIffPred48 : Prop := IsArtinGaloisLePred52 fun _ _ R _ _ V x δ 𝔇 d => AlgebraicIndependent ℂ x ∧ (∀ l l', l.Perm l' → CombinatoricsGraphNs300 x δ 𝔇 l = CombinatoricsGraphNs300 x δ 𝔇 l') ∧
  (∀ k l, ∀ r ∈ V k, CombinatoricsGraphNs300 x δ 𝔇 l r ∈ V (k + l.length * d)) ∧ ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O, ArtinGaloisNs2104 V x δ 𝔇 ev O →
    ∀ y k j, ∀ r ∈ V k, (∀ l, r ∈ O y (j + l.length) → CombinatoricsGraphNs300 x δ 𝔇 l r ∈ O y j) ∧
      (ev y 1 (aeval x 𝔇) ≠ 0 → (∀ l, l.length < j → ev y 1 (CombinatoricsGraphNs300 x δ 𝔇 l r) = 0) → r ∈ O y j)
def IsArtinGaloisExistsPred206 : Prop := IsArtinGaloisLePred52 fun _ _ R _ _ V x _ _ _ => (∀ B k r, MatrixLinearNs2282 x MvpolyPolyStruct30 r → ArtinGaloisNs1916 x B k r → ∀ (A : Type) (X : Set A) a b,
    (∀ y ∈ X, ∃ χ : R →ₐ[ℂ] ℂ, χ r = a y ∧ χ ∘ x = b y) → W.CombinatoricsGraphNs12 X B k a b) ∧ ∀ k, ∀ r ∈ V k, MatrixLinearNs2282 x PolynomialRingsNs2 r → ∃ C, ArtinGaloisNs1916 x C k r
def IsMvpolyPolyMatrixEventuallyPred : Prop := IsArtinGaloisLePred52 fun _ _ R _ _ V x δ _ _ => ∀ ν, PolynomialRingsNs2058 x Set.univ ν → (∀ i r, MatrixLinearNs2282 x PolynomialRingsNs2 r → MatrixLinearNs2282 x PolynomialRingsNs2 (δ i r)) ∧
  ∃ (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), (∀ a, φ a ∈ V (κ a) ∧ MatrixLinearNs2282 x MvpolyPolyStruct30 (φ a)) ∧ ∀ k, ∀ r ∈ V k, MatrixLinearNs2282 x PolynomialRingsNs2 r → CoreArithmeticNs3620 x φ κ PolynomialRingsNs2 k r
def IsMvpolyPolyHasDerivEventuallyPred2 : Prop := IsArtinGaloisLePred52 fun c _ R _ _ _ x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ (Y C₀ : ℝ), (∀ a, ArtinGaloisNs1916 x C₀ (κ a) (φ a) ∧
    ∀ i, CoreArithmeticNs3620 x φ κ PolynomialRingsNs2 (κ a + d) (δ i (φ a))) → (∀ μ, CombinatoricsGraphNs186 Y (𝔇.coeff μ)) → (d + 2 : ℝ) ≤ Y →
  ∃ (C : ℝ) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K ∧ ∀ k, ∀ g ∈ complex_analytic_eq_lem_98 x φ κ k, ∀ l,
    CoreArithmeticNs3620 x φ κ K (k + l.length * d) (CombinatoricsGraphNs300 x δ 𝔇 l g) ∧ ArtinGaloisNs1916 x (C + (k + l.length) * Y ^ c) (k + l.length * d) (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 1 l g)
def GaloisFinrankSumStruct : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  (A : ValuationSubring F) (π : A) (T : ℕ → E →+ E), ¬ IsUnit π → (∀ a : A, a ≠ 0 → ∃ k, a ∣ π ^ k) → π ≠ 0 →
  T 0 = AddMonoidHom.id E → (∀ m f g, T m (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, T p.1 f * T p.2 g) →
  (∀ m (a : A), IsIntegral A (T m (algebraMap F E a))) → ∀ m f, IsIntegral A f →
    IsIntegral A ((Module.finrank F E * algebraMap F E π ^ 3) ^ (2 * m) * T m f)
def SurjStruct14 : Prop := ∀ (σ F E : Type) [Fintype σ] [DecidableEq σ] [Field F] [Field E] [Algebra (MvPolynomial σ PolynomialRingsNs2) F]
  [IsFractionRing (MvPolynomial σ PolynomialRingsNs2) F] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (j : MvPolynomial σ PolynomialRingsNs2 →+* E)
  (i₀ : MvpolyPolyStruct30 →+* PolynomialRingsNs2) (D : σ → Derivation ℤ E E), (∀ p, j p = algebraMap F E (algebraMap _ F p)) → (∀ a, (i₀ a : ℂ) = a) →
  (∀ i p, D i (j p) = j (pderiv i p)) → ∀ (f y : E) (l : List σ) p, (j.comp (map i₀)).IsIntegralElem f →
  linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l * y = j (map i₀ p) * Module.finrank F E ^ (2 * l.length) * l.foldr (D ·) f → j.IsIntegralElem y →
    (j.comp (map i₀)).IsIntegralElem y
def IsArtinGaloisEqPred2188 : Prop := GaloisFinrankSumStruct → SurjStruct14
def IsArtinGaloisExistsPred50 : Prop := IsArtinGaloisLePred52 fun _ _ R _ _ V x δ 𝔇 _ => ∀ Δ ν (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), ArtinGaloisNs1262 V x Δ ν →
  (∀ a, φ a ∈ V (κ a) ∧ MatrixLinearNs2282 x MvpolyPolyStruct30 (φ a)) → ∃ n, 0 < n ∧ n ≤ ν ^ Δ ∧ ∀ k, ∀ g ∈ complex_analytic_eq_lem_98 x φ κ k, ∀ l, MatrixLinearNs2282 x MvpolyPolyStruct30 (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l g)
def IsArtinGaloisEqPred864 : Prop := IsSubmoduleIffPred48 → IsMvpolyPolyMatrixEventuallyPred → SurjStruct14 → IsArtinGaloisExistsPred50
def IsLogCoeffExistsPred : Prop := IsArtinGaloisLePred52 fun c _ R _ _ V x δ 𝔇 d => ∀ (Δ ν : ℕ) (Y : ℝ), ArtinGaloisNs1262 V x Δ ν → (∀ μ, CombinatoricsGraphNs186 Y (𝔇.coeff μ)) →
  d + 2 + Δ + Real.log ν ≤ Y → ∃ (m : ℕ) (φ : Fin m → R), ∃ κ n C K, CoreArithmeticNs112 V x δ 𝔇 d φ κ n (Y ^ c) C K
def IsArtinGaloisEqPred988 : Prop := IsArtinGaloisExistsPred206 → IsMvpolyPolyMatrixEventuallyPred → IsMvpolyPolyHasDerivEventuallyPred2 → IsArtinGaloisExistsPred50 → IsLogCoeffExistsPred
def IsFinrankNcardAbsLePred : Prop := IsArtinGaloisLePred52 fun _ _ R _ _ V x δ 𝔇 d => ∀ (𝔭 : Ideal R) (J : Finset _) (h : ℕ → ℕ), Monotone h →
  (∀ k, ∀ g ∈ V k, g ∈ 𝔭 → (∀ i ∈ J, δ i g ∈ 𝔭) → ∀ i, δ i g ∈ 𝔭) →
  (∀ k (f : Fin (h k + 1) → R), (∀ i, f i ∈ V k) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∑ i, a i • f i ∈ 𝔭) → ∀ k j,
    ∃ Λ : R →ₗ[ℂ] Fin (j ^ J.card * h (k + j * d)) → ℂ, ∀ r ∈ V k, Λ r = 0 → ∀ l, l.length < j → CombinatoricsGraphNs300 x δ 𝔇 l r ∈ 𝔭
def IsLinearRecurrenceIffPred8 : Prop := IsArtinGaloisLePred52 fun _ _ R _ _ V x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ n P C K (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O
  (Ξ : Finset A) (η : ℝ) (N : ℕ), CoreArithmeticNs112 V x δ 𝔇 d φ κ n P C K → ArtinGaloisNs2104 V x δ 𝔇 ev O → 0 ≤ P → 0 ≤ η →
  (∀ b ∈ Ξ, ev b 1 (aeval x 𝔇) ≠ 0 ∧ W.CoreArithmeticNs86 η (ev b 1 ∘ x)) → ∃ C' : ℝ, ∀ (k j q ρ : ℕ) (Λ : R →ₗ[ℂ] Fin ρ → ℂ)
    (E : Fin N → Submodule ℂ R), 0 < q → V k ≤ Submodule.span ℂ {r ∈ V k | MatrixLinearNs2282 x PolynomialRingsNs2 r} →
    (∀ r ∈ V k, Λ r = 0 → ∀ b ∈ Ξ, r ∈ O b j) → (∀ t, ∃ f : Fin ((q + 1) * ρ + 1) → R, (∀ i, f i ∈ V k) ∧
      ∀ a : _ → ℂ, ∑ i, a i • f i ∈ E t → a = 0) →
    ∃ F, CoreArithmeticNs930 V x δ 𝔇 d n P (C' + k * (P + 1) + (k + j) * (P + (d + 1) * η) / q) k F ∧ (∀ b ∈ Ξ, F ∈ O b j) ∧ ∀ t, F ∉ E t
def IsArtinGaloisEqPred2152 : Prop := E.IsDetIffPred8 → IsSubmoduleIffPred48 → IsLinearRecurrenceIffPred8
def IsSumExistsPred40 : Prop := IsArtinGaloisLePred52 fun _ _ R _ _ V x δ 𝔇 d => ∀ N, ∃ C : ℝ, ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) n P B k F j,
  ArtinGaloisNs2104 V x δ 𝔇 ev O → T.card ≤ N → 0 < n → 0 ≤ P → CoreArithmeticNs930 V x δ 𝔇 d n P B k F → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∉ O b j) →
  ∃ G ∈ V (k + j * d), MatrixLinearNs2282 x MvpolyPolyStruct30 G ∧ ArtinGaloisNs1916 x (C + B + j * P) (k + j * d) G ∧ (∀ b ∈ T, ev b 1 G ≠ 0) ∧
    ∀ y i, F ∈ O y (i + j) → G ∈ O y i
def MvpolyPolyCardStruct78 : Prop := ∀ (σ : Type) [Fintype σ] (S : Finset (σ → ℂ)) (Φ : MvPolynomial σ ℂ) (m r : ℕ), Φ ≠ 0 →
  (∀ a ∈ S, Φ ∈ RingHom.ker (eval a) ^ m) → Fintype.card σ * Φ.totalDegree < (r + 1) * m →
  ∃ Ψ : MvPolynomial σ ℂ, Ψ ≠ 0 ∧ Ψ.totalDegree ≤ r ∧ ∀ a ∈ S, eval a Ψ = 0
def IsMvpolyPolyExistsPred222 : Prop := IsArtinGaloisLePred52 fun _ e R _ _ V x δ 𝔇 _ => ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) ν k, ∀ F ∈ V k,
  ArtinGaloisNs2104 V x δ 𝔇 ev O → PolynomialRingsNs2058 x Set.univ ν → 0 < k → F ≠ 0 → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∈ O b k) →
  ∃ j ≤ (e + 1) * ν, ∃ Ψ : MvPolynomial _ ℂ, Ψ ≠ 0 ∧ Ψ.IsHomogeneous j ∧ ∀ b ∈ T, ev b 1 (aeval x Ψ) = 0
def IsArtinGaloisEqPred920 : Prop := IsSubmoduleIffPred48 → MvpolyPolyCardStruct78 → IsMvpolyPolyExistsPred222

end PureShimura.CombinatoricsGraphNs948
