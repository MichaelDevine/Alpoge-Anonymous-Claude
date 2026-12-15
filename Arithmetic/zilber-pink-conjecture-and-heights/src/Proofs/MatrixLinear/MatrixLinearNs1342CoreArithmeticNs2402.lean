import Proofs.MatrixLinear.MatrixLinearNs1342MvpolyPolyEq
import Proofs.MatrixLinear.CoreArithmeticNs3740PolynomialRingsEq
import Proofs.ArtinGalois.ALinearRecurrenceNs94
import Proofs.ArtinGalois.MArtinGaloisNs206

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Complex
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6 MatrixStruct80 ContainsSpecialLinear ArtinGaloisNs1596)
open LT.A (LinearRecurrenceNs94 CoreArithmeticNs226)
open LT.M (ArtinGaloisNs206)
abbrev CoreArithmeticNs2402 := IntermediateField ℚ ℂ

def IsSubmoduleMatrixExistsPred : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (IsMvpolyPolyEqPred104 r)), Lie.CombinatoricsGraphAlgNs A → Aᵀ = A → 2 ≤ r → (∀ μ ∈ 𝓜, Lie.IsAbsLePred64 A μ) →
  (∃ μ ∈ 𝓜, μ ≠ 0) → ∃ (e : Fin r ≃ Fin r) (f : IsMvpolyPolyEqPred104 r → IsMvpolyPolyEqPred104 r), (∀ μ ∈ 𝓜, Lie.IsMatrixLinearExistsPred280 (A.submatrix e e) (μ ∘ e) (f μ)) ∧
    AbelianHeightsNs136 (A.submatrix e e) (f '' 𝓜)

section
variable (D : PolynomialRingsNs280) (J : IsPolynomialRingsEqPred490 D.n ℝ) (E : CoreArithmeticNs2402) {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → ℂ) (ν : LinearRecurrenceNs94 → ι → ℤ)
  (𝔪 : Submodule ℂ (CombinatoricsGraphNs978 ι)) (ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι)
structure ArtinGaloisNs912 : Prop where
  mem : J ∈ D.X ∧ Lie.CombinatoricsGraphNs366 E ∧ CoreArithmeticNs3798 𝔪 ∧ ∀ p, h p ∈ E ∧ star (h p) = h p ∧ h p ≠ 0
  lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  artinGaloisDef_934 : ∀ k, IsMatrixMemPred10 E (ρ (Pi.single k 1))
  mvpolyPolySumDef_28 : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x, (∀ σ : LinearRecurrenceNs94, ρ (σ ∘ x) = 0) → x = 0
  ran : ∀ x, ρ x ∈ 𝔪
  lift : ∀ X ∈ 𝔪, ∃ x, ρ x = X ∧ ∀ σ : LinearRecurrenceNs94, CoreArithmeticNs226 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0
  matrix_linear_eq_lem_5466 : ∀ (σ : LinearRecurrenceNs94) x, ρ (ad D.L ℂ (σ.symm ∘ mvpoly_poly_eq_lem_10 J) *ᵥ x) = σ.symm I • (ρ x * matrix_linear_le_lem_12 (ν σ) - matrix_linear_le_lem_12 (ν σ) * ρ x)
variable {D}
def MatrixLinearNs2008 (T : CombinatoricsGraphNs978 ι) (t : CoreArithmeticNs1920 D.n ℚ) : Prop := ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) * T = T * ρ x
def val_lt_lem_128 (K K' : CombinatoricsGraphNs978 ι) : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι := LinearMap.mulLeft ℂ K' ∘ₗ LinearMap.mulRight ℂ K ∘ₗ ρ
variable {m : ℕ} (β : Matrix ι (Fin m) ℂ) (ϱ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ a : CoreArithmeticNs1920 m ℚ) (z : CoreArithmeticNs1920 m ℝ) (n : LinearRecurrenceNs94 → ℤ)
def ArtinGaloisNs3170 (X : CombinatoricsGraphNs978 ι) (c : CoreArithmeticNs1920 m ℚ) : Prop := β * polynomial_rings_eq_of_matrix_lem_166 c = X * β
def matrixDetDef_42 (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 m ℝ := (2 : ℝ) • ∑ k, y k • artin_galois_iff_lem_86 (ϱ k) + z
structure MatrixLinearNs1644 : Prop where
  separable_eq_lem_16 : ArtinGaloisNs912 D J E h ν 𝔪 ρ ∧ ∀ C, CoreArithmeticNs782 𝔪 C → ∃ c : ℂ, C = c • 1
  fr : ∃ (K : ArtinGaloisNs206 E) (γ : Matrix (Fin m) ι ℂ) (α δ : ℂ), IsMatrixMemPred10 E β ∧ IsMatrixMemPred10 E γ ∧
    (∀ t u, β.map (K.s t) * γ.map (K.s u) = if t = u then 1 else 0) ∧ ∑ t, (γ * β).map (K.s t) = 1 ∧
    polynomial_rings_eq_of_matrix_lem_166 ψ = ∑ t, (βᴴ * diagonal (δ • h) * β).map (K.s t) ∧ ArtinGaloisNs3170 β (α • 1) a ∧ α ∈ E ∧ δ ∈ E ∧ star α = -α ∧ star δ = -δ ∧
    (∀ σ τ : LinearRecurrenceNs94, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧ ∀ (σ : LinearRecurrenceNs94) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
  rho : ∀ k, ArtinGaloisNs3170 β (ρ (Pi.single k 1)) (ϱ k)
  ideal_prime_exists_lem_20 : ∀ σ : LinearRecurrenceNs94, (∃ c : ℝ, β.map σ * z.map ofReal = (I * c) • β.map σ) ∧
    β.map σ * (matrixDetDef_42 ϱ z J).map ofReal = I • matrix_linear_le_lem_12 (fun p => 2 * n σ + 1 - 2 * ν σ p) * β.map σ
  matrix_linear_mem_lem_2370 : ∃ q : ℚ, 0 < q ∧ ∀ x, (matrix_linear_eq_lem_5424 ϱ x * matrix_linear_eq_lem_5424 ϱ x).trace = q * (x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ x)
end
def IsArtinGaloisLePred52 (P : ∀ (D : PolynomialRingsNs280) (_ : IsPolynomialRingsEqPred490 D.n ℝ) (_ : CoreArithmeticNs2402) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (LinearRecurrenceNs94 → ι → ℤ) →
    Submodule ℂ (CombinatoricsGraphNs978 ι) → (IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι) → Prop) : Prop :=
  ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ, ArtinGaloisNs912 D J E h ν 𝔪 ρ → P D J E h ν 𝔪 ρ
def IsPolynomialRingsPropPred24 (P : ∀ (D : PolynomialRingsNs280) (_ : IsPolynomialRingsEqPred490 D.n ℝ) (_ : CoreArithmeticNs2402) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (LinearRecurrenceNs94 → ι → ℤ) →
    Submodule ℂ (CombinatoricsGraphNs978 ι) → (IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι) → ∀ {m : ℕ}, Matrix ι (Fin m) ℂ → (Fin D.n → CoreArithmeticNs1920 m ℚ) → CoreArithmeticNs1920 m ℚ → CoreArithmeticNs1920 m ℚ →
      CoreArithmeticNs1920 m ℝ → (LinearRecurrenceNs94 → ℤ) → Prop) : Prop := ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ m
  (β : Matrix ι (Fin m) ℂ) ϱ ψ a z n, MatrixLinearNs1644 J E h ν 𝔪 ρ β ϱ ψ a z n → P D J E h ν 𝔪 ρ β ϱ ψ a z n

def IsMatrixLinearExistsPred108 : Prop := ∀ (D : PolynomialRingsNs280) J E r A (P : Lie.MatrixLinearNs946 D.L J E (r := r) A ⊤) ϖ s col (n : LinearRecurrenceNs94 → ℤ), J ∈ D.X → Lie.CombinatoricsGraphNs366 E → P.Full →
  MatrixLinearNs2862 A ϖ s col → (∀ σ τ : LinearRecurrenceNs94, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ m β ϱ ψ a z,
    MatrixLinearNs1644 (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (complexAnalyticDef_6 A ϖ s col Finset.univ) ρ β ϱ ψ a z n
def IsFinrankNcardValLePred : Prop := IsArtinGaloisLePred52 fun D _ E _ _ _ h _ 𝔪 ρ => (∀ X ∈ 𝔪, IsMatrixMemPred10 E X → (∃ x, ρ x = X ∧ (∀ k, x k ∈ E) ∧
      ∀ σ : LinearRecurrenceNs94, CoreArithmeticNs226 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0) ∧ (Xᴴ * diagonal h + diagonal h * X = 0 → ∃ x, ρ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) = X)) ∧
  (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ∃ f ∈ E, star f = f ∧ ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ x) = f • ρ x) ∧
  ∀ f ∈ E, star f = f → ∃ ω ∈ IsMvpolyPolyExistsPred54 D, ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ x) = f • ρ x
def PolynomialRingsNs1500 : Prop := IsArtinGaloisLePred52 fun D J E _ _ _ h ν 𝔪 ρ => (∀ K K', IsPolynomialRingsEqZeroPred E h ν 𝔪 K K' → ArtinGaloisNs912 D J E h ν 𝔪 (val_lt_lem_128 ρ K K')) ∧
  ∀ (h_submodule_hyp_14 : Fin 2 → _) (U : Fin 2 → _) K K', (∀ i, ConvexMeasureSitesNs E h ν 𝔪 (h_submodule_hyp_14 i) (U i)) → IsPolynomialRingsEqZeroPred E h ν 𝔪 K K' → zmodDef_386 ν 𝔪 U K K' → IsPolynomialRingsNeZeroPred D → ContainsSpecialLinear D → ArtinGaloisNs1596 D →
    ∃ t, CoreArithmeticNs3740.CutOutInWeight D J t ∧ MatrixLinearNs2008 ρ (absMeasurableDef (U 0)) (t 0) ∧ MatrixLinearNs2008 (val_lt_lem_128 ρ K K') (absMeasurableDef (U 1)) (t 1)
def IsMatrixLinearEqPred912 : Prop := IsArtinGaloisLePred52 fun D J E _ _ _ h ν 𝔪 ρ => ∀ h_submodule_hyp_14 U t, ConvexMeasureSitesNs E h ν 𝔪 h_submodule_hyp_14 U → MatrixLinearNs2008 ρ (absMeasurableDef U) t → D.MatrixLinearNs62 D t → coreArithmeticDef_224 t J = J → ContainsSpecialLinear D →
  ∃ H φ c J', MatrixStruct80 D t H φ c ∧ coreArithmeticDef_224 φ J' + c = J ∧ ContainsSpecialLinear H ∧ ArtinGaloisNs1596 H ∧ ArtinGaloisNs912 H J' E h ν h_submodule_hyp_14 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin)
def IsLinearRecurrenceMemPred6 : Prop := IsPolynomialRingsPropPred24 fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n =>
  (∀ K K', IsPolynomialRingsEqZeroPred E h ν 𝔪 K K' → MatrixLinearNs1644 J E h ν 𝔪 (val_lt_lem_128 ρ K K') (K' * β) ϱ ψ a z n) ∧ (∀ X, IsMatrixMemPred10 E X → ∃ c, ArtinGaloisNs3170 β X c) ∧
  (∀ i j, ϱ i * ϱ j - ϱ j * ϱ i = ∑ k, (D.L.c i k j : ℚ) • ϱ k ∧ (ϱ i)ᵀ * ψ + ψ * ϱ i = 0 ∧ a * ϱ i = ϱ i * a) ∧
  (ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * artin_galois_iff_lem_86 ψ + artin_galois_iff_lem_86 ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a} ∧ ∃ ω ∈ IsMvpolyPolyExistsPred54 D, (∀ i, ∑ k, ω k i • ϱ k = a * a * ϱ i) ∧ IsMvpolyPolyExistsPred54 D ⊆ Algebra.adjoin ℚ {ω}) ∧ a ≠ 0 ∧
  (∀ c : CoreArithmeticNs1920 m ℚ, c * a = a * c → (∀ i, c * ϱ i = ϱ i * c) → c ∈ Algebra.adjoin ℚ {a}) ∧
  (artin_galois_iff_lem_86 ψ * NormedSpace.exp ((Real.pi / 2) • matrixDetDef_42 ϱ z J)).PosDef
def IsSumIffPred16 : Prop := IsPolynomialRingsPropPred24 fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n => ∀ h_submodule_hyp_14 U t e (N N' : ℕ), ConvexMeasureSitesNs E h ν 𝔪 h_submodule_hyp_14 U → MatrixLinearNs2008 ρ (absMeasurableDef U) t →
  D.MatrixLinearNs62 D t → coreArithmeticDef_224 t J = J → ArtinGaloisNs3170 β (idealSumDef U) e → (∀ C, (∀ X ∈ 𝔪, X * idealSumDef U = idealSumDef U * X → C * X = X * C) → C * idealSumDef U = idealSumDef U * C) →
  (∀ σ, ∀ p ∈ U, ν σ p = n σ ∨ ν σ p = n σ + 1) → (∀ X ∈ h_submodule_hyp_14, (X * X * idealSumDef U).trace * N' = (X * X).trace * N) →
  (e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a ∧ ∀ x, t *ᵥ x = x ↔ (∑ k, x k • ϱ k) * e = e * ∑ k, x k • ϱ k) ∧
  (∀ c : CoreArithmeticNs1920 m ℚ, c * a = a * c → (∀ x, t *ᵥ x = x → c * ∑ k, x k • ϱ k = (∑ k, x k • ϱ k) * c) → c * e = e * c) ∧
  ∀ y ∈ D.X, coreArithmeticDef_224 t y = y → (matrixDetDef_42 ϱ z y ^ 2 * artin_galois_iff_lem_86 e = -artin_galois_iff_lem_86 e ∧ ∀ v, artin_galois_iff_lem_86 e *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (artin_galois_iff_lem_86 ψ * matrixDetDef_42 ϱ z y) *ᵥ v) ∧
    ∀ v ∈ D.pp y, coreArithmeticDef_224 t v = v → ((∑ k, v k • artin_galois_iff_lem_86 (ϱ k)) ^ 2 * artin_galois_iff_lem_86 e).trace * N' = ((∑ k, v k • artin_galois_iff_lem_86 (ϱ k)) ^ 2).trace * N
def PolynomialRingsNs1888 : Prop := IsPolynomialRingsPropPred24 fun D _ E _ _ _ h ν 𝔪 ρ m β ϱ _ a _ _ => ∀ U K K' (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (e : Fin 2 → CoreArithmeticNs1920 m ℚ),
  IsPolynomialRingsEqZeroPred E h ν 𝔪 K K' → ArtinGaloisNs842 U K' → MatrixLinearNs2008 ρ (absMeasurableDef (U 0)) (t 0) → MatrixLinearNs2008 (val_lt_lem_128 ρ K K') (absMeasurableDef (U 1)) (t 1) → ArtinGaloisNs3170 β (idealSumDef (U 0)) (e 0) →
  ArtinGaloisNs3170 (K' * β) (idealSumDef (U 1)) (e 1) → ((e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree) ∧
  ∃ p ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → CoreArithmeticNs1920 D.n ℝ) (A : Fin 2 → CoreArithmeticNs1920 m ℝ),
    (∀ i, g i ∈ CoreArithmeticNs4008 D ∧ g i * artin_galois_iff_lem_86 (t i) = artin_galois_iff_lem_86 (t i) * g i ∧ IsUnit (A i) ∧ A i * artin_galois_iff_lem_86 a = artin_galois_iff_lem_86 a * A i ∧
      ∀ j, A i * artin_galois_iff_lem_86 (ϱ j) = (∑ l, g i l j • artin_galois_iff_lem_86 (ϱ l)) * A i) →
    (artin_galois_iff_lem_86 (e 0) * p).rank ≤ (artin_galois_iff_lem_86 (e 1) * (A 1)⁻¹ * A 0 * artin_galois_iff_lem_86 (e 0) * p).rank + 2
def MatrixStruct62 : Prop := IsPolynomialRingsPropPred24 fun D J E _ _ _ h ν _ ρ _ β ϱ ψ a _ _ => ∀ (H H' : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' val_fld_1388 h_submodule_hyp_14 h_submodule_hyp_28 U U' e, ArtinGaloisNs912 H J' E h ν h_submodule_hyp_14 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin) →
  ArtinGaloisNs912 H' val_fld_1388 E h ν h_submodule_hyp_28 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ').mulVecLin) → CoreArithmeticNs1252 h ν h_submodule_hyp_14 h_submodule_hyp_28 U U' → ArtinGaloisNs3170 β (idealSumDef U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ ConvexMeasureCellNs6 ϱ a φ, b * polynomial_rings_eq_of_matrix_lem_166 e' = polynomial_rings_eq_of_matrix_lem_166 e' * b) ∧ CoreArithmeticNs3740.CoreArithmeticNs466 ϱ ψ a J φ' e'
def IsSumExistsPred122 : Prop := ∀ D, IsPolynomialRingsNeZeroPred D → ContainsSpecialLinear D → ArtinGaloisNs1596 D → ∃ y t m ϱ ψ a z e, CoreArithmeticNs3740.ArtinGaloisNs2300 (D := D) (m := m) ϱ ψ a y z t e ∧
  (artin_galois_iff_lem_86 ψ * NormedSpace.exp ((Real.pi / 2) • matrixDetDef_42 ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, coreArithmeticDef_224 (t i) y = y →
    ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v → ((∑ k, v k • artin_galois_iff_lem_86 (ϱ k)) ^ 2 * artin_galois_iff_lem_86 (e i)).trace = q * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v)
def IsMatrixLinearEqPred1352 : Prop := Lie.PolynomialRingsStruct36 → IsSubmoduleMatrixExistsPred → CanonicalHeights → IsMatrixLinearExistsPred534 → IsSubmoduleAbsExistsPred60 → IsMatrixLinearExistsPred108 → PolynomialRingsNs1500 → IsMatrixLinearEqPred912 → IsLinearRecurrenceMemPred6 → IsSumIffPred16 → PolynomialRingsNs1888 → MatrixStruct62 → IsSumExistsPred122
theorem absDef_2 (h : IsSumExistsPred122) : CoreArithmeticNs3740.IsMatrixLinearExistsPred224 := fun D a b c =>
  let ⟨y, t, m, ϱ, ψ, a, z, e, d, _⟩ := h D a b c
  ⟨y, t, m, ϱ, ψ, a, z, e, d⟩

end PureShimura.MatrixLinearNs1342
