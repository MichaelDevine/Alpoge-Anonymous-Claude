import Proofs.LinearRecurrence.PureShimuraSubmodule162
import Proofs.MatrixLinear.LieMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top
open Matrix Complex MvPolynomial

abbrev CoreArithmeticNs2402 := IntermediateField ℚ ℂ
structure CoreArithmeticNs228 (D : PolynomialRingsNs280) (E : CoreArithmeticNs2402) where
  m : ℕ
  r : Fin m → ℕ
  A : ∀ j, Matrix (Fin (r j)) (Fin (r j)) ℤ
  U : Fin m → MatrixLinearNs1520 D.n
  P : ∀ j, Lie.MatrixLinearNs946 D.L D.y₀ E (A j) (U j)
  cm : Lie.CombinatoricsGraphNs366 E
  sum : ⨆ j, U j = ⊤ ∧ ∀ i j, i ≠ j → U i ≤ D.cen (U j)
  core_arithmetic_eq_lem_18274 : ∀ j, (P j).Full ∧ (A j)ᵀ = A j ∧ 2 ≤ r j ∧ ∃ σ, (P j).μ σ ≠ 0
def CoreArithmeticNs228.CoreArithmeticNs186 {D : PolynomialRingsNs280} {E : CoreArithmeticNs2402} (p : CoreArithmeticNs228 D E) : Prop :=
  ∀ j σ μ, Lie.IsMatrixLinearExistsPred280 (p.A j) ((p.P j).μ σ) μ → ∃ σ', (p.P j).μ σ' = μ
def IsMvpolyPolyMvpolyExistsPred18 (D : PolynomialRingsNs280) : Prop := ∃ E, ∃ p : CoreArithmeticNs228 D E, p.CoreArithmeticNs186
def ConvexMeasureNs1308 (r n : ℕ) (E : CoreArithmeticNs2402) : Prop := ∀ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν → ν r < 1 → ∀ f : Polynomial ℤ, f.Monic →
  f.natDegree ≤ n → ∀ a : ℂ, Polynomial.aeval a f = 0 → ∀ ε : ℝ, 0 < ε → ∃ b ∈ E, star b = b ∧ ν (a - b) < ε
def PolynomialRingsNs232 (D : PolynomialRingsNs280) (U₀ : MatrixLinearNs1520 D.n) : Prop := D.Sub U₀ ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ ω : CoreArithmeticNs1920 D.n ℚ, (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ ∃ x ∈ U₀, v = ω *ᵥ x}
def ArtinGaloisNs1640 (D : PolynomialRingsNs280) (U₀ : MatrixLinearNs1520 D.n) : Prop := PolynomialRingsNs232 D U₀ ∧ ∃ E, ∃ p : CoreArithmeticNs228 D E, p.CoreArithmeticNs186 ∧
  ∃ r : ℕ, r.Prime ∧ 3 < r ∧ ConvexMeasureNs1308 r (Module.finrank ℚ U₀) E
structure SchemesCurvesNs922 (D D' : PolynomialRingsNs280) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : IsPolynomialRingsEqPred490 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  cen : ad D'.L ℝ z * submoduleMatrixMatrixDef_2 α = 0 ∧ D'.deriv_sum_eq_of_coeff_lem (D'.submoduleDef_14 z) = ⊥
  mem : ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ y + z ∈ D'.X
  ker : ∀ x, α *ᵥ x = 0 → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0
def IsFinrankExistsPred86 (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (O : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := ∃ c : ℕ, ∀ y ∈ O, ∀ k η, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
  ∃ N, D.CoreArithmeticNs2664 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def IsArtinGaloisEqPred986 (S : WittSubspaceNs1120) : Prop := ∀ D U₀, ArtinGaloisNs1640 D U₀ → IsFinrankExistsPred86 S D (matrixLinearDef_666 U₀)

def IsArtinGaloisExistsPred476 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] [FiniteDimensional ℚ 𝔤], ∃ (n : ℕ) (L : MatrixMatrixSumStruct n)
  (e : 𝔤 ≃ₗ[ℚ] IsPolynomialRingsEqPred490 n ℚ), ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y
def IsMatrixExistsPred16 : Prop := ∀ D : PolynomialRingsNs280, ∃ (m : ℕ) (F : Fin m → PolynomialRingsNs280) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ),
  (∀ j, Lie.ConvexMeasureNs18 (F j).L ∧ (F j).y₀ ≠ 0 ∧ D.Hom (F j) (π j) ∧ (π j).rank = (F j).n) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0
def IsArtinGaloisExistsPred562 : Prop := ∀ (D : PolynomialRingsNs280) E r A (P : Lie.MatrixLinearNs946 D.L D.y₀ E (r := r) A ⊤), Lie.CombinatoricsGraphNs366 E → P.Full → D.y₀ ≠ 0 →
  Lie.Ab A (Set.range P.μ) → ∃ D' α z, SchemesCurvesNs922 D D' α z ∧ Nonempty (CoreArithmeticNs228 D' E)
def IsFinrankExistsPred134 : Prop := ∀ (s : Finset CoreArithmeticNs2402) (n : ℕ), (∀ E ∈ s, Lie.CombinatoricsGraphNs366 E) → ∃ (r : ℕ) (E : CoreArithmeticNs2402), r.Prime ∧ 3 < r ∧ Lie.CombinatoricsGraphNs366 E ∧ ConvexMeasureNs1308 r n E ∧
  ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def IsArtinGaloisExistsPred568 : Prop := ∀ (m : ℕ) (F : Fin m → PolynomialRingsNs280), ∃ (D : PolynomialRingsNs280) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ),
  (∀ j x, ι j * ad (F j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, IsPolynomialRingsEqPred490 (F j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, IsPolynomialRingsEqPred490 (F j).n ℝ, ∑ j, submoduleMatrixMatrixDef_2 (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (F j).X) ∧
  ∀ E, Lie.CombinatoricsGraphNs366 E → (∀ j, ∃ p : CoreArithmeticNs228 (F j) E, p.CoreArithmeticNs186) → ∃ p : CoreArithmeticNs228 D E, p.CoreArithmeticNs186
def TensorLiouvilleNs96 : Prop := ∀ (D : PolynomialRingsNs280) E', Nonempty (CoreArithmeticNs228 D E') → ∃ n : ℕ, ∀ E, Lie.CombinatoricsGraphNs366 E → E' ≤ E →
  n * Module.finrank ℚ E' ≤ Module.finrank ℚ E → ∃ D' α, SchemesCurvesNs922 D D' α 0 ∧ PolynomialRingsNs232 D' (LinearMap.range α.mulVecLin) ∧
    ∃ p : CoreArithmeticNs228 D' E, p.CoreArithmeticNs186
def IsArtinGaloisExistsPred26 : Prop := ∀ D : PolynomialRingsNs280, ∃ D' α z U₀, SchemesCurvesNs922 D D' α z ∧ ArtinGaloisNs1640 D' U₀ ∧ ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ y + z ∈ matrixLinearDef_666 U₀
def IsArtinGaloisEqPred978 : Prop := Lie.IsFinrankClosedConvexExistsPred → Lie.CoreArithmeticNs1244 → Lie.IsMatrixLinearExistsPred480 → Lie.IsMatrixExistsPred210 → Lie.IsMatrixExistsPred228 → IsMatrixExistsPred16 → IsArtinGaloisExistsPred562 → IsFinrankExistsPred134 → IsArtinGaloisExistsPred568 → TensorLiouvilleNs96 → IsArtinGaloisExistsPred26

def MvpolyPolyIdealStruct148 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ)),
  (∀ f ∈ 𝓡, ∀ μ, IsAlgebraic ℚ (f.coeff μ)) → (∀ p, {q | ∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0}.Countable) →
  ∃ c : ℕ, ∀ p q (k : CoreArithmeticNs2402) (s : ℂ) (η : ℝ), (∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0) → FiniteDimensional ℚ k → s ≠ 0 → 0 ≤ η →
    (∀ i : Option κ, s * i.elim 1 p ∈ k ∧ IsIntegral ℤ (s * i.elim 1 p) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * i.elim 1 p)‖ ≤ Real.exp η) →
    ∃ (k' : CoreArithmeticNs2402) (s' : ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ s' ≠ 0 ∧
      ∀ i : Option κ', s' * i.elim 1 q ∈ k' ∧ IsIntegral ℤ (s' * i.elim 1 q) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (s' * i.elim 1 q)‖ ≤ Real.exp (c * (η + 1))
def IsFinrankExistsPred132 : Prop := ∀ (D D' : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6) α z, SchemesCurvesNs922 D D' α z → ∃ c : ℕ, ∀ y k η, C.ArtinGaloisNs846 k y → C.PolynomialRingsNs56 k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ C'.ArtinGaloisNs846 k' (submoduleMatrixMatrixDef_2 α *ᵥ y + z) ∧
    C'.PolynomialRingsNs56 k' (submoduleMatrixMatrixDef_2 α *ᵥ y + z) (c * (η + 1))
def IsArtinGaloisExistsPred522 : Prop := ∀ (D D' : PolynomialRingsNs280) α z, SchemesCurvesNs922 D D' α z → ∃ c : ℕ, ∀ y ∈ D.X, ∀ N', D'.CoreArithmeticNs2664 (submoduleMatrixMatrixDef_2 α *ᵥ y + z) N' →
  ∃ N, D.CoreArithmeticNs2664 y N ∧ N ≤ (N' + 2) ^ c
def matrix_linear_prop_lem_2058 : Prop := IsArtinGaloisExistsPred26 → IsFinrankExistsPred132 → IsArtinGaloisExistsPred522 → ∀ S, IsArtinGaloisEqPred986 S → IsPolynomialRingsEqPred S

end PureShimura.Top
