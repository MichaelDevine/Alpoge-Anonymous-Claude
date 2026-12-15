import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmeticInj

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix NumberField
open L (MatrixLinearNs2814 matrixDef_210)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open E (AlgClosureLoc10)
open PolynomialRingsNs606 (prod_eq_of_matrix_sum_lem CoreArithmeticNs42 IsMatrixLtPred28 ConvexMeasureCellNs8 IsSumExistsPred4 PolynomialRingsNs2190 MatrixLinearNs1204 IsSubmoduleLogCardExistsPred CoreArithmeticNs2236 IsPolynomialRingsLePred174)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 euclid_norm_eq_lem_8)
open W (coreArithmeticDef_224 artin_galois_iff_lem_86)

def MatrixLinearNs1928 {D : PolynomialRingsNs280} {Γ : Type} [Group Γ] (ρ : Γ → ℕ → CoreArithmeticNs1920 D.n ℤ) {l : ℕ} [Fact l.Prime] (ϱ : Γ →* PolynomialRingsNs2040 D.n l) : Prop :=
  ∀ g, ϱ g ∈ PolynomialRingsNs1298 D.L l ∧ ∀ N : ℕ, 0 < N → MatrixLinearNs2280 (polynomialRingsDef_1212 l) ‖(N : ℚ_[l])‖ ((ϱ g).1 - matrixMatrixDef_208 _ (ρ g N))
def CombinatoricsGraphNs804 : Prop := ∀ (D : PolynomialRingsNs280) (Γ : Type) [Group Γ] ρ (l : ℕ) [Fact l.Prime] (v : CoreArithmeticNs226 l), CoreArithmeticNs42 D ρ → ∃ ϱ : Γ →* PolynomialRingsNs2040 D.n l, MatrixLinearNs1928 ρ ϱ ∧
  ∀ g, mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g) ∈ IsMvpolyPolyTotDegEqZeroPred2 D.L v.toVal 1 ∧ ∀ U, (IsMatrixLtPred28 U (ρ g) → ∀ a ∈ core_arithmetic_le_lem U, mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g) ∈ abs_exists_lem a) ∧
    (CombinatoricsGraphNs26 (ρ g) U U → ∀ a ∈ core_arithmetic_le_lem U, (mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1 *ᵥ a ∈ core_arithmetic_le_lem U) ∧ ∀ (D' : PolynomialRingsNs280) ρ' (h_step_hyp_29182 : Γ →* PolynomialRingsNs2040 D'.n l) β, MatrixLinearNs1928 ρ' h_step_hyp_29182 →
      MatrixLinearNs806.IsMatrixMatrixExistsPred14 (ρ g) (ρ' g) U β β → ∀ a ∈ core_arithmetic_le_lem U, (mvpoly_poly_eq_zero_of_prime_val_lem v (h_step_hyp_29182 g)).1 *ᵥ polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a = polynomial_rings_eq_of_matrix_lem_166 β *ᵥ (mvpoly_poly_eq_zero_of_prime_val_lem v (ϱ g)).1 *ᵥ a
def CoreArithmeticNs92 {D D' : PolynomialRingsNs280} (i : ArtinGaloisNs846 D D') {Γ : Type} [Group Γ] (ρ : Γ → ℕ → CoreArithmeticNs1920 D.n ℤ) (ρ' : Γ → ℕ → CoreArithmeticNs1920 D'.n ℤ) : Prop := CoreArithmeticNs42 D ρ ∧
  ((∀ g, IsMatrixLtPred28 i.𝔱 (ρ g)) ∨ (∀ g, IsMatrixLtPred28 i.val_fld_846 (ρ g)) ∨ (CoreArithmeticNs42 D' ρ' ∧
    ∀ g, CombinatoricsGraphNs26 (ρ g) i.U i.U ∧ IsMatrixLtPred28 (prod_eq_of_matrix_sum_lem D i.U i.t) (ρ g) ∧ MatrixLinearNs806.IsMatrixMatrixExistsPred14 (ρ g) (ρ' g) i.U i.β i.β))
def CoreArithmeticNs20 {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q : ℕ} {s : CoreArithmeticNs1540 i c q} (τ : CoreArithmeticNs1994 s) (l : CoreArithmeticInjNs2) : Subgroup (GL (Fin D.n) ℂ) :=
  G D.L ℂ ⊓ sum_iff_lem (Set.range fun σ : ℂ ≃+* ℂ => i.e.map σ) ⊓ (⨅ a ∈ core_arithmetic_le_lem (prod_eq_of_matrix_sum_lem D i.U i.t), abs_exists_lem a) ⊓ CoreArithmeticNs2718 D.L (τ.v l).toVal τ.h (τ.r l)
def IsMatrixLinearMemPred56 : Prop := IsMatrixLinearEqPred320 fun C D _ i _ _ s => ∀ τ : CoreArithmeticNs1994 s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* PolynomialRingsNs2040 D.n l), CoreArithmeticNs92 i ρ ρ' →
  MatrixLinearNs1928 ρ ϱ → let Γ₁ := (CoreArithmeticNs20 τ l).comap ((mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def IsMatrixLinearMemPred82 : Prop := IsSubmodulePropPred4 fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ IsMvpolyPolyTotDegEqZeroPred2 D.L (polynomialRingsDef_1212 l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) k ∈ CoreArithmeticNs20 τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def IsMatrixLinearExistsPred246 : Prop := ∀ C₃ : ℕ, IsSubmodulePropPred4 fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.MatrixLinearNs1282 →
    (∀ q ∈ κ.g.MatrixLinearNs1282, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map submoduleZmodDef_2) → MatrixLinearNs1204 κ.g.Γ κ.M (κ.b.mvpoly_poly_eq_lem_4 R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, CoreArithmeticNs42 D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* PolynomialRingsNs2040 D.n l, MatrixLinearNs1928 ρ ϱ →
      let Γ₁ := (CoreArithmeticNs20 τ l).comap ((mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def IsLogCardLePred2 : Prop := IsPolynomialRingsEqPred1150 fun {_ D₁ _ _ q} b => ∀ Γ (M n : ℕ) (R : Finset (MatrixLinearNs1452 D₁.n)) (X : ℝ), D₁.n ≤ n → ConvexMeasureCellNs8 D₁ Γ M →
  (∀ a ∈ R, a ∈ Q D₁ ∧ CoreArithmeticNs3878 M a.1) → 2 ≤ X → q ≤ X → Real.log M ≤ X → Real.log R.card ≤ X → IsSubmoduleLogCardExistsPred Γ M (b.mvpoly_poly_eq_lem_4 R) n X

def mvpoly_poly_lin_indep_le_lem (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℝ) (g : MatrixLinearNs1452 D.n) : ℝ := (matrixDef_210 D.L x * artin_galois_iff_lem_86 g⁻¹.1 * matrixDef_210 D.L x * artin_galois_iff_lem_86 g.1).trace
def IsMvpolyPolyHasDerivEventuallyPred2 : Prop := ∀ (D : PolynomialRingsNs280) (g : MatrixLinearNs1452 D.n) (π π₀ θ : CoreArithmeticNs1920 D.n ℂ), ∀ x ∈ D.X, MatrixLinearNs2814 D.L g.1 → θ = (matrixDef_210 D.L x).map (↑) →
  (∀ a ∈ [π, π₀], a * a = a ∧ aᴴ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * a ∧ (θ * a = a ∨ θ * a = -a)) →
  let ξ := (π * polynomial_rings_eq_of_matrix_lem_166 g.1 * π₀ * polynomial_rings_eq_of_matrix_lem_166 g⁻¹.1).trace; ‖ξ‖ ≤ mvpoly_poly_lin_indep_le_lem D x g ∧ (ξ = 0 → π * polynomial_rings_eq_of_matrix_lem_166 g.1 * π₀ = 0)
def IsAnalyticExpEventuallyPred : Prop := ∀ n, ∃ c : ℕ, ∀ D : PolynomialRingsNs280, D.n ≤ n → ∀ y ∈ D.X, ∀ g : MatrixLinearNs1452 D.n, D.Hom D g.1 →
  (euclid_norm_eq_lem_8 D y (coreArithmeticDef_224 g.1 y - y) ≤ 1 → ∀ j ≤ n, mvpoly_poly_lin_indep_le_lem D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.core_arithmetic_eq_of_matrix_lem_476 3).map submoduleZmodDef_2 →
    (Z + (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 2) ^ c * euclid_norm_eq_lem_8 D y (coreArithmeticDef_224 g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (submoduleDef_248 a)) ∧
      ad D.L ℚ (submoduleDef_248 a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * euclid_norm_eq_lem_8 D y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) < 1 ∧ (a = 0 → g = 1)
section
variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q c₁ C C' q₁ : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s} (κ : MatrixLinearNs2634 τ c₁ C C' q₁)
def MatrixLinearNs2634.x' : IsPolynomialRingsEqPred490 κ.D₁.n ℝ := coreArithmeticDef_224 (matrixMatrixDef_208 ℚ κ.b.ι) i.x'
def MatrixLinearNs2634.SchemesCurvesNs116 (q₂ : ℕ) (a : MatrixLinearNs1452 κ.D₁.n) : Prop := a ∈ Q κ.D₁ ∧ 0 < q₂ ∧ ∀ l : CoreArithmeticInjNs2, (l ∉ τ.𝓛 → AbelianHeightsNs314 (polynomialRingsDef_1212 l) ‖(q₂ : ℚ_[l])‖⁻¹ (convexMeasureDef_662 l a)) ∧
  (l ∈ τ.𝓛 → ∃ k ∈ κ.g.P l, (k * κ.g.t l)⁻¹ * convexMeasureDef_662 l a ∈ κ.g.K' l)
def MatrixLinearNs2634.ArtinGaloisNs1868 (A : CoreArithmeticNs1920 κ.D₁.n ℚ) : Prop := ∀ j, ad D.L ℂ (s.R'.z j) * i.e ≠ 0 → ∀ a ∈ core_arithmetic_le_lem i.val_fld_846,
  (s.R'.π j * κ.b.J' * polynomial_rings_eq_of_matrix_lem_166 A * κ.b.J) *ᵥ a = 0
end
def IsMatrixLinearMemPred72 : Prop := IsSubmodulePropPred4 fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.SchemesCurvesNs116 q₂ a → κ.SchemesCurvesNs116 q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * polynomial_rings_eq_of_matrix_lem_166 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      polynomial_rings_eq_of_matrix_lem_166 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 i.F σ ρ) → ξ ≤ 1 ∧
      (CoreArithmeticNs3388 (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def matrix_linear_exists_lem_1118 : Prop := IsSubmodulePropPred4 fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.SchemesCurvesNs116 q₂ a → κ.SchemesCurvesNs116 q₂ a' →
  mvpoly_poly_lin_indep_le_lem κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.ArtinGaloisNs1868 (a * a'⁻¹).1
def MatrixLinearNs1958 : Prop := IsSubmodulePropPred4 fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, CoreArithmeticNs3878 N d.1 ∧ κ.ArtinGaloisNs1868 d.1 ∧ A = polynomial_rings_eq_of_matrix_lem_166 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def CurveReduction : Prop := IsSubmodulePropPred4 fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.SchemesCurvesNs116 q₂ a → y' = a.1 *ᵥ submoduleDef_248 y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.ArtinGaloisNs1868 (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * euclid_norm_eq_lem_8 κ.D₁ κ.x' (matrix_linear_prop_of_prime_lem_26 y') < 1 → y = 0
def IsMatrixLinearEventuallyPred32 : Prop := IsSubmodulePropPred4 fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.CoreArithmeticNs82 R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  PolynomialRingsNs2190 κ.g.Γ κ.M (κ.b.mvpoly_poly_eq_lem_4 R) i.p i.p' E Z r i.x'
def IsPolynomialRingsEqPred248 : Prop := ∀ S, CoreArithmeticNs3740.IsLogCardExistsPred10 S → IsArtinGaloisExistsPred562 → IsCoreArithmeticExistsPred42 → IsFinrankExistsPred100 → MatrixLinearStruct202 → IsAbsProdExistsPred10 → IsLogCardLePred2 → IsMatrixLinearMemPred56 → IsMatrixLinearExistsPred246 → IsMatrixLinearEventuallyPred32 → IsCardLePred102 → IsPolynomialRingsLePred174
end PureShimura.CoreArithmeticNs2568
