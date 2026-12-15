import Proofs.LinearRecurrence.PolynomialRingsNs606DiscrPrimeExists
import Proofs.ArtinGalois.PolynomialRingsNs606FinrankCardLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix Complex MvPolynomial
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878 Eqv)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CoreArithmeticNs40 CombinatoricsGraphNs186 CoreArithmeticNs86)
open CoreArithmeticNs3740 (ArtinGaloisNs72 polynomial_rings_eq_of_matrix_lem_166)
open E (AlgClosureLoc10 IsMatrixLinearExistsPred124 MatrixLinearNs946 WittSubspaceStruct140)
open MatrixLinearNs806 (MatrixLinearNs1724)
variable (S : WittSubspaceNs1120)
def norm_ne_zero_of_deriv_inj_lem (D : PolynomialRingsNs280) (Γ : Subgroup (matrixLinearDef_768 D.n)) (k : ℕ) : Set (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) := {f | IsLinearRecurrenceMemPred2 D Γ k f}
def abelianHeightsDef_396 (D : PolynomialRingsNs280) (Γ : Subgroup (matrixLinearDef_768 D.n)) (U : MatrixLinearNs1520 D.n) (x : IsPolynomialRingsEqPred490 D.n ℝ) (d : ℕ) : Prop := PolynomialRingsNs64 (norm_ne_zero_of_deriv_inj_lem D Γ) (D.submoduleAbsDef U x) (D.finrankDef_12 U x) d
def polynomialRingsDef_842 {n : ℕ} {ι : Type} (δ : ι → CoreArithmeticNs1920 n ℚ) : MatrixLinearNs1520 n := ⨅ j, LinearMap.ker (δ j - 1).mulVecLin

def IsPolynomialRingsExistsPred204 : Prop := ∀ D : PolynomialRingsNs280, (∀ Γ, PolynomialRingsNs712 (norm_ne_zero_of_deriv_inj_lem D Γ)) ∧ (∀ M (κ : Type) [Fintype κ] θ 𝒯, D.Base M (κ := κ) θ 𝒯 →
    ∃ k₀, MvpolyPolyStruct204 D.X θ 𝒯 (norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M)) k₀) ∧ ∀ α Γ Γ' k f, D.MatrixLinearNs62 D α → Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 → Γ' ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 →
    (∀ γ ∈ Γ', ∃ γ' ∈ Γ, matrixMatrixDef_106 γ'.1 * α = α * matrixMatrixDef_106 γ.1) → f ∈ norm_ne_zero_of_deriv_inj_lem D Γ k → (fun x => f (coreArithmeticDef_224 α x) / D.detDef_26 (polynomial_rings_eq_of_matrix_lem_166 α) x ^ k) ∈ norm_ne_zero_of_deriv_inj_lem D Γ' k
def IsFinrankLePred84 : Prop := ∀ (D : PolynomialRingsNs280) Γ Γ' M B Z y₀ (s : Finset (matrixLinearDef_768 D.n)), ConvexMeasureCellNs8 D Γ M → ConvexMeasureCellNs8 D Γ' M → Γ ≤ Γ' → B ⊆ D.X → MatrixLinearNs1920 (norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M)) B →
  y₀ ∈ B → MatrixLinearNs806.ConvexMeasureGenNs D M Z → abelian_heights_le_lem_94 Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ arithmeticAction a y₀ ∉ Z) → y₀ ∉ Z →
  (∀ γ ∈ Γ', arithmeticAction γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, finrank_card_le_of_norm_lem (norm_ne_zero_of_deriv_inj_lem D Γ' (k + C)) B m → finrank_card_le_of_norm_lem (norm_ne_zero_of_deriv_inj_lem D Γ k) B (s.card * m)
def ComplexAnalyticStruct : Prop := ∀ (D : PolynomialRingsNs280) M w r (z : _ → Fin r → ℂ) Δ U x, CoreArithmeticNs40 D M w z Δ → D.ArtinGaloisNs1668 U x →
  ∃ I : Fin (D.finrankDef_12 U x + 1) → Fin r, IsMvpolyPolyEqZeroPred10 (D.submoduleAbsDef U x) fun y => z y ∘ I
def IsCardExistsPred118 : Prop := ∀ (D : PolynomialRingsNs280) w r (z : _ → Fin r → ℂ) Δ Γ M U x d (s : Finset (matrixLinearDef_768 D.n)), CoreArithmeticNs40 D 3 w z Δ → ConvexMeasureCellNs8 D Γ M → D.ArtinGaloisNs1668 U x →
  abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 3) U x d → (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction γ '' D.submoduleAbsDef U x = D.submoduleAbsDef U x → ∃ a ∈ s, γ * a⁻¹ ∈ Γ) →
  abelianHeightsDef_396 D Γ U x ((Δ + D.n) ^ (2 * D.n) * s.card * d)
def IsInjSumExistsPred10 : Prop := ∀ n s, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → CoreArithmeticNs1920 D.n ℚ),
  D.n ≤ n → CoreArithmeticNs40 D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ CoreArithmeticNs3878 N (δ i j) ∧ coreArithmeticDef_224 (δ i j) (x i) = x i) →
  (Function.Injective fun i => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef (polynomialRingsDef_842 (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.ConvexMeasureNs1540 (polynomialRingsDef_842 (δ i)) (x i) ∧ abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M) (polynomialRingsDef_842 (δ i)) (x i) (d i)
def IsComplexAnalyticExistsPred34 : Prop := ∀ (D : PolynomialRingsNs280) w r (z : _ → Fin r → ℂ) Δ M V y y₁ d, CoreArithmeticNs40 D 3 w z Δ → 0 < M → 3 ∣ M → D.ArtinGaloisNs1668 V y →
  y₁ ∈ D.submoduleAbsDef (D.cen V) y → abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M) V y₁ d → abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M) V y ((Δ + D.n) ^ (4 * D.n) * d)
def IsMvpolyPolyHasDerivExistsPred : Prop := ∀ n, ∃ c : ℕ, ∀ (f : Polynomial ℤ) (B : ℕ), f.Monic → f.natDegree ≤ n → (∀ a ∈ f.rootSet ℂ, ‖a‖ ≤ B) →
  ∃ (P : MvPolynomial (Fin 2) ℤ) (q : Polynomial ℤ) (m z₀ : ℕ), P.totalDegree ≤ c ∧ q.natDegree ≤ c ∧
    (∀ μ, |P.coeff μ| ≤ (B + 2) ^ c) ∧ (∀ i, |q.coeff i| ≤ (B + 2) ^ c) ∧ 0 < m ∧ m + z₀ ≤ (B + 2) ^ c ∧ q.eval 0 ≠ 0 ∧ q.eval (z₀ : ℤ) ≠ 0 ∧
    Set.InjOn (fun a => aeval ![(z₀ : ℂ), a] P) (f.rootSet ℂ) ∧ ∀ a ∈ f.rootSet ℂ,
      HasDerivAt (fun z : ℂ => aeval ![z, a] P / Polynomial.aeval z q) (m * a) 0 ∧ ∀ z : ℂ,
        (a = 0 ∨ z = 0 → aeval ![z, a] P = Polynomial.aeval z q) ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
          aeval ![z, a + b] P * Polynomial.aeval z q = aeval ![z, a] P * aeval ![z, b] P
structure AbelianHeightsNs410 (D : PolynomialRingsNs280) (a : IsPolynomialRingsEqPred490 D.n ℤ) (Y : ℕ) (G : CoreArithmeticNs1920 D.n (Polynomial ℤ)) (q : Polynomial ℤ) (m : ℕ) : Prop where
  sz : 0 < m ∧ q.eval 0 ≠ 0 ∧ ∀ p ∈ insert q (Set.range fun i : _ × _ => G i.1 i.2), p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y
  mvpoly_poly_ideal_eq_zero_lem_10 : G.map (·.coeff 0) = q.coeff 0 • 1 ∧ G.map (·.coeff 1) = q.coeff 1 • 1 + (m * q.coeff 0) • ad D.L ℤ a
  aut : ∀ z : ℚ, Polynomial.aeval z q ≠ 0 → let α := (Polynomial.aeval z q)⁻¹ • G.map (Polynomial.aeval z)
    D.MatrixLinearNs62 D α ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 a)} ∧ ∀ b, ad D.L ℚ (submoduleDef_248 a) *ᵥ b = 0 → α *ᵥ b = b
def artinGaloisDef_426 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), MatrixLinearNs806.CoreArithmeticNs3214 D x (submoduleDef_248 a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, AbelianHeightsNs410 D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ CoreArithmeticNs3878 N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (submoduleDef_248 a) *ᵥ b = 0)
def IsCoreArithmeticEqPred358 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ V y (B κ : ℕ) (P : MvPolynomial (Fin D.n) ℚ), D.ArtinGaloisNs1668 V y → MatrixLinearNs1724 V B → P.totalDegree ≤ κ →
  (∃ a ∈ V, eval a P ≠ 0) → ∃ t : IsPolynomialRingsEqPred490 D.n ℤ, ∃ x ∈ D.submoduleAbsDef V y, MatrixLinearNs946 D V t x ∧ eval (submoduleDef_248 t) P ≠ 0 ∧ ∀ i, |t i| ≤ (B + κ + 2) ^ c
def IsCoreArithmeticEqPred860 : Prop := ∀ D, ArtinGaloisNs72 D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.ArtinGaloisNs1668 U y → D.SchemesCurvesNs30 U B → IsMatrixLinearExistsPred124 D U → 0 < M → 3 ∣ M →
  abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.cen U) y ((B + M + 2) ^ c)
def artinGaloisDef_446 : Prop := ∀ D, ArtinGaloisNs72 D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.ConvexMeasureNs1540 U y → D.SchemesCurvesNs30 U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M) U y ((B + M + 2) ^ c)
def IsLogExistsPred14 : Prop := ∀ D, ArtinGaloisNs72 D → ∃ c : ℕ, ∀ y ∈ D.X, ∀ (η : ℝ) α (N : ℕ), 0 ≤ η → CoreArithmeticNs86 η ((S.C D).θ 3 y) → D.Hom D α → CoreArithmeticNs3878 N α →
  CoreArithmeticNs86 ((η + Real.log N + 2) ^ c) ((S.C D).θ 3 (coreArithmeticDef_224 α y))
def IsCoreArithmeticExistsPred428 : Prop := ∀ (D : PolynomialRingsNs280) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.PolynomialRingsNs6 P c₀ y → (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
  ‖y‖ ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ Real.exp (-(Module.finrank ℚ k + η + 2) ^ c) ≤ ‖(S.C D).θ 3 y‖
def IsDerivBijAbsEventuallyPred : Prop := ∀ (D : PolynomialRingsNs280) (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.PolynomialRingsNs6 P c₀ y → (S.C D).ArtinGaloisNs846 k y →
  (S.C D).PolynomialRingsNs56 k y η → let ρ := Real.exp (-(Module.finrank ℚ k + η + 2) ^ c)
  ∃ i₀, let F := fun v => MatrixLinearNs2372.F.linear_recurrence_le_lem ((S.C D).θ 3) i₀ (ch.pt v)
    Metric.ball (ch.cd y) ρ ⊆ ch.Ω ∧ DifferentiableOn ℂ F (Metric.ball (ch.cd y) ρ) ∧ (∀ v ∈ Metric.ball (ch.cd y) ρ,
      (S.C D).θ 3 (ch.pt v) i₀ ≠ 0 ∧ ρ * ‖F v‖ ≤ 1) ∧ ∀ v, ρ * ‖v‖ ≤ ‖fderiv ℂ F (ch.cd y) v‖
def IsCoprimeEqZeroPred2 : Prop := ∀ (D : PolynomialRingsNs280) (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D), ∃ c : ℕ, ∀ V y (B : ℕ), D.ArtinGaloisNs1668 V y → MatrixLinearNs1724 V B → ‖y‖ ≤ B →
  let ρ := Real.exp (-(B + 2) ^ c)
  ∃ (T : Matrix (Fin ch.N) (Fin (D.finrankDef_12 V y)) ℂ), (∀ v, ρ * ‖v‖ ≤ ‖T *ᵥ v‖ ∧ ρ * ‖T *ᵥ v‖ ≤ ‖v‖) ∧
    ∀ (ν : Fin (D.finrankDef_12 V y) → ℤ) (Q : ℕ), ‖ν‖ < ρ * Q → ∃ α N, D.Hom D α ∧ CoreArithmeticNs3878 N α ∧ Real.log N ≤ (B + Real.log Q + 2) ^ c ∧
      coreArithmeticDef_224 α y ∈ D.submoduleAbsDef V y ∧ ρ * ‖ch.cd (coreArithmeticDef_224 α y) - ch.cd y - T *ᵥ fun i => (ν i : ℂ) / Q‖ ≤ (‖ν‖ / Q) ^ 2
def IsCompactNcardNormExistsPred : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y k η V (B : ℕ), (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → D.ArtinGaloisNs1668 V y → D.SchemesCurvesNs30 V B →
  ∃ I : Fin (D.finrankDef_12 V y + 1) → _, ∀ j (Φ : MvPolynomial _ ℂ), Φ.IsHomogeneous j → (∀ α N, D.Hom D α → CoreArithmeticNs3878 N α →
    Real.log N ≤ (Module.finrank ℚ k + η + B + j + 2) ^ c → coreArithmeticDef_224 α y ∈ D.submoduleAbsDef V y → eval ((S.C D).θ 3 (coreArithmeticDef_224 α y) ∘ I) Φ = 0) → Φ = 0
def IsCardExistsPred134 : Prop := ∀ D, ArtinGaloisNs72 D → ∃ c : ℕ, ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.finrankDef_12 V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
  D.ArtinGaloisNs1668 V y → D.SchemesCurvesNs30 V B' → D.Hom D δ → CoreArithmeticNs3878 N δ → abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, CombinatoricsGraphNs186 X (P.coeff μ)) ∧ ∀ x ∈ D.submoduleAbsDef V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (coreArithmeticDef_224 δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (MatrixLinearNs2372.F.linear_recurrence_le_lem ((S.C D).θ 3) i₀ x)
      (MatrixLinearNs2372.F.linear_recurrence_le_lem ((S.C D).θ 3) i₁ (coreArithmeticDef_224 δ x))) (q i)) P = 0
def IsCoprimeEqPred : Prop := IsZetaLseriesLtPred2 fun D _ _ _ θ => ∀ V x δ i₀, D.ArtinGaloisNs1668 V x → D.MatrixLinearNs62 D δ → coreArithmeticDef_224 δ x = x → V.map δ.mulVecLin = V →
  (∀ a ∈ V, δ *ᵥ a = a → MatrixLinearNs806.CoreArithmeticNs3214 D x a) → θ x i₀ ≠ 0 → ∃ I : Fin (D.finrankDef_12 V x) → _, nhds 0 ≤ (nhdsWithin x (D.submoduleAbsDef V x)).map
    fun y i => MatrixLinearNs2372.F.linear_recurrence_le_lem θ i₀ y (I i) - MatrixLinearNs2372.F.linear_recurrence_le_lem θ i₀ (coreArithmeticDef_224 δ y) (I i)
def IsCoreArithmeticEqPred242 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y k U t x (B : ℕ), (S.C D).ArtinGaloisNs846 k y → D.CoreArithmeticNs236 U y → D.SchemesCurvesNs30 U B → x ∈ D.submoduleAbsDef (D.cen U) y →
  MatrixLinearNs946 D (D.cen U) t x → |t ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ t| ≤ B → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ (Module.finrank ℚ k + B + 2) ^ c ∧
    (S.C D).ArtinGaloisNs846 k' x ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) → (S.C D).SchemesCurvesNs244 σ y y u → (S.C D).SchemesCurvesNs244 σ x x u' →
      ∀ N : ℕ, 0 < N → ∀ a, submoduleDef_248 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i
def IsPolynomialRingsEqPred176 : Prop := CoreArithmeticNs3740.IsLogCardExistsPred10 S → IsCoreArithmeticEqPred358 → artinGaloisDef_426 → IsInjSumExistsPred10 → IsComplexAnalyticExistsPred34 → IsCoreArithmeticEqPred860
def IsPolynomialRingsEqPred166 : Prop := CoreArithmeticNs3740.IsLogCardExistsPred10 S → CoreArithmeticNs3740.IsIdealPrimeExistsPred32 → WittSubspaceStruct140 → IsCoreArithmeticEqPred358 → IsPolynomialRingsExistsPred204 → NcardStruct4 → artinGaloisDef_446
def IsPolynomialRingsEqPred558 : Prop := CoreArithmeticNs3740.IsLogCardExistsPred10 S → CoreArithmeticNs3740.MatrixLinearStruct282 → IsLogExistsPred14 S
def IsPolynomialRingsEqPred182 : Prop := IsCompactNcardNormExistsPred S → IsMvpolyPolyExistsPred278 → IsLogExistsPred14 S → W.FinrankSubmoduleAbsStruct2 → IsPolynomialRingsExistsPred204 → IsCardExistsPred134 S
def IsPolynomialRingsEqPred148 : Prop := IsCoreArithmeticEqPred860 → artinGaloisDef_426 → IsCardExistsPred134 S → IsCoprimeEqPred → IsMatrixLinearLePred112 → IsFinrankMatrixLogExistsPred2 → IsCoreArithmeticEqPred242 S → IsAbsExistsPred96 S
end PureShimura.PolynomialRingsNs606
