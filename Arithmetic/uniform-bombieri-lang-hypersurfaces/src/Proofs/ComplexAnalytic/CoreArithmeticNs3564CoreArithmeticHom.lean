module
public import Proofs.ArtinGalois.CoreArithmeticNs3564ZmodEqPred26
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

noncomputable section
namespace Corollaries.CoreArithmeticNs3564
open MvPowerSeries IsLocalRing Module

abbrev CoreArithmeticHomNs2 (R : Type) : Type := MvPowerSeries (Fin 2) R

def mvpolyPolyDerivDef_50 (v : Fin 2 → ℂ) (F : CoreArithmeticHomNs2 ℂ) : CoreArithmeticHomNs2 ℂ := ∑ i, v i • pderiv i F

def derivDef_98 (μ : Fin 2 →₀ ℕ) (F : CoreArithmeticHomNs2 ℂ) : CoreArithmeticHomNs2 ℂ := (pderiv 0)^[μ 0] ((pderiv 1)^[μ 1] F)

def shift (F : CoreArithmeticHomNs2 ℂ) : CoreArithmeticHomNs2 (CoreArithmeticHomNs2 ℂ) := fun μ => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ • derivDef_98 μ F

def AbelianHeightsNs542 : Prop := ∀ (F : CoreArithmeticHomNs2 ℂ) (T : ℕ), ((T : ℕ∞) ≤ F.order ↔ ∀ v, ∀ k < T, constantCoeff ((mvpolyPolyDerivDef_50 v)^[k] F) = 0) ∧
  ((T : ℕ∞) ≤ F.order ↔ F ∈ maximalIdeal (CoreArithmeticHomNs2 ℂ) ^ T)

def IdealAbsSumStruct : Prop := ∀ (Γ κ : Type) [Fintype κ] (F : CoreArithmeticHomNs2 ℂ) (T : ℕ) (U : Γ → CoreArithmeticHomNs2 (CoreArithmeticHomNs2 ℂ)) (g : κ → CoreArithmeticHomNs2 ℂ)
  (f : Γ → κ → CoreArithmeticHomNs2 ℂ), F ≠ 0 → ((2 * T + 1 : ℕ) : ℕ∞) ≤ F.order → (∀ γ, IsUnit (U γ)) →
  (∀ γ, shift F * U γ = ∑ i, C (g i) * map C (f γ i)) →
    (∃ v ≠ 0, ∀ (μ : Fin 2 →₀ ℕ) (k : ℕ), μ 0 + μ 1 ≤ T → constantCoeff ((mvpolyPolyDerivDef_50 v)^[k] (derivDef_98 μ F)) = 0) ∨
    ∀ γ, ∃ M : ℕ, maximalIdeal (CoreArithmeticHomNs2 ℂ) ^ M ≤
      Ideal.span {y | ∃ c : κ → ℂ, (∀ γ', (T : ℕ∞) ≤ (∑ i, c i • f γ' i).order) ∧ y = ∑ i, c i • f γ i}

def IsMvpolyPolySubmoduleEventuallyPred : Prop := ∀ (B Γ : Type) [CommRing B] [Algebra ℂ B] [Fintype Γ] (ι : Γ → B →ₐ[ℂ] CoreArithmeticHomNs2 ℂ) (R : ℕ → Submodule ℂ B)
  (m T : ℕ), (∀ a b, R a * R b ≤ R (a + b)) → (∀ n, Module.rank ℂ (R n) ≤ ((2 * n + 1) ^ 2 : ℕ)) →
  (∃ u ∈ R m, ∀ γ, IsUnit (ι γ u)) → (∀ M : ℕ, ∃ n, ∀ y : Γ → CoreArithmeticHomNs2 ℂ, ∃ h ∈ R n, ∀ γ, (M : ℕ∞) ≤ (ι γ h - y γ).order) →
  (∀ γ, ∃ M : ℕ, maximalIdeal (CoreArithmeticHomNs2 ℂ) ^ M ≤ Ideal.span (ι γ '' {h | h ∈ R m ∧ ∀ γ', (T : ℕ∞) ≤ (ι γ' h).order})) →
    Fintype.card Γ * T ^ 2 ≤ 16 * m ^ 2

def poly_nat_deg_le_of_diff_norm_lem : Subalgebra ℂ ((Fin 2 → ℂ) → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f Set.univ}
  mul_mem' := AnalyticOnNhd.mul
  add_mem' := AnalyticOnNhd.add
  algebraMap_mem' _ := analyticOnNhd_const

def IsSchemesCurvesEqPred302 (i : Fin 2) (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) : ℂ := fderiv ℂ f z (Pi.single i 1)

def mvpoly_poly_ideal_eq_zero_lem_10 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : CoreArithmeticHomNs2 ℂ := fun μ =>
  (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ * (IsSchemesCurvesEqPred302 0)^[μ 0] ((IsSchemesCurvesEqPred302 1)^[μ 1] f) x

def CoreArithmeticNs3690 : Prop := ∀ x : Fin 2 → ℂ, (∃ ι : poly_nat_deg_le_of_diff_norm_lem →ₐ[ℂ] CoreArithmeticHomNs2 ℂ, Function.Injective ι ∧ ∀ f, ι f = mvpoly_poly_ideal_eq_zero_lem_10 x f) ∧
  ∀ f ∈ poly_nat_deg_le_of_diff_norm_lem, (∀ i, IsSchemesCurvesEqPred302 i f ∈ poly_nat_deg_le_of_diff_norm_lem ∧ mvpoly_poly_ideal_eq_zero_lem_10 x (IsSchemesCurvesEqPred302 i f) = pderiv i (mvpoly_poly_ideal_eq_zero_lem_10 x f)) ∧
    (∀ y, mvpoly_poly_ideal_eq_zero_lem_10 x (fun z => f (z + y)) = mvpoly_poly_ideal_eq_zero_lem_10 (x + y) f) ∧
    ∀ v k, iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((mvpolyPolyDerivDef_50 v)^[k] (mvpoly_poly_ideal_eq_zero_lem_10 x f))

def AnalyticSumStruct : Prop := ∀ (κ : Type) [Fintype κ] (f : (Fin 2 → ℂ) → ℂ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ)
  (g h : κ → (Fin 2 → ℂ) → ℂ) (x₀ x : Fin 2 → ℂ), f ∈ poly_nat_deg_le_of_diff_norm_lem → AnalyticOnNhd ℂ U Set.univ → U 0 ≠ 0 →
  (∀ i, g i ∈ poly_nat_deg_le_of_diff_norm_lem ∧ h i ∈ poly_nat_deg_le_of_diff_norm_lem) → (∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) →
    ∃ U' : CoreArithmeticHomNs2 (CoreArithmeticHomNs2 ℂ), IsUnit U' ∧ shift (mvpoly_poly_ideal_eq_zero_lem_10 x₀ f) * U' = ∑ i, C (mvpoly_poly_ideal_eq_zero_lem_10 0 (g i)) * map C (mvpoly_poly_ideal_eq_zero_lem_10 x (h i))

structure CoreArithmeticNs218 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (θ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ θ
  zero_iff : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice
  simple : ∀ z ∈ Λ.lattice, deriv θ z ≠ 0
  period : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * Complex.exp (η ω * (z + ω / 2)) * θ z

def AbelianHeightsNs520 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) (u : ℂ → ℂ) : Prop :=
  Differentiable ℂ u ∧ ∀ ω ∈ Λ.lattice, ∀ z, u (z + ω) = Complex.exp (N * η ω * (2 * z + ω)) * u z

def submoduleDef_2 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) : Submodule ℂ ((Fin 2 → ℂ) → ℂ) :=
  Submodule.span ℂ {f | ∃ u v, AbelianHeightsNs520 Λ η N u ∧ AbelianHeightsNs520 Λ η N v ∧ f = fun z => u (z 0) * v (z 1)}

def IsTensorLiouvilleExistsPred62 : Prop := ∀ Λ : PeriodPair, ∃ η θ, CoreArithmeticNs218 Λ η θ

def IsCardEqZeroPred : Prop := ∀ (Λ : PeriodPair) η θ, CoreArithmeticNs218 Λ η θ → ∀ (N T : ℕ) (u : ℂ → ℂ) (Γ : Type) [Fintype Γ] (x : Γ → ℂ),
  AbelianHeightsNs520 Λ η N u → (∀ γ γ', x γ - x γ' ∈ Λ.lattice → γ = γ') → (∀ γ, ∀ k < T, iteratedDeriv k u (x γ) = 0) →
    u = 0 ∨ Fintype.card Γ * T ≤ 2 * N

def IsSchemeIffPred4 : Prop := ∀ (Λ : PeriodPair) η θ, CoreArithmeticNs218 Λ η θ → ∀ N : ℕ, (∀ f ∈ submoduleDef_2 Λ η N, f ∈ poly_nat_deg_le_of_diff_norm_lem ∧
    ∀ z i, AbelianHeightsNs520 Λ η N fun t => f (Function.update z i t)) ∧
  (∀ N', submoduleDef_2 Λ η N * submoduleDef_2 Λ η N' ≤ submoduleDef_2 Λ η (N + N')) ∧ Module.rank ℂ (submoduleDef_2 Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ)

def IsMvpolyPolyEqPred136 : Prop := ∀ (Λ : PeriodPair) η θ, CoreArithmeticNs218 Λ η θ → ∀ (N : ℕ) (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  ∀ f ∈ submoduleDef_2 Λ η N, ∃ (n : ℕ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (g h : Fin n → (Fin 2 → ℂ) → ℂ),
    AnalyticOnNhd ℂ U Set.univ ∧ (∀ γ, U (0, x γ) ≠ 0) ∧ (∀ i, g i ∈ poly_nat_deg_le_of_diff_norm_lem ∧ h i ∈ submoduleDef_2 Λ η (N + 1)) ∧
      ∀ a z, f (z + a) * U (a, z) = ∑ i, g i a * h i z

def ArtinGaloisNs1062 : Prop := ∀ (Λ : PeriodPair) η θ, CoreArithmeticNs218 Λ η θ → ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') → (∀ N, ∃ u ∈ submoduleDef_2 Λ η N, ∀ γ, u (x γ) ≠ 0) ∧
    ∀ M : ℕ, ∃ n, ∀ y : Γ → CoreArithmeticHomNs2 ℂ, ∃ h ∈ submoduleDef_2 Λ η n, ∀ γ, (M : ℕ∞) ≤ (mvpoly_poly_ideal_eq_zero_lem_10 (x γ) h - y γ).order

def IsComplexAnalyticExistsPred8 (P : Set (Fin 2 → ℂ)) (f : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∀ γ ∈ P, ∃ e ∈ poly_nat_deg_le_of_diff_norm_lem, ∀ z, e z ≠ 0 ∧ f (z + γ) = e z * f z

def IsCardExistsPred82 (Λ : PeriodPair) (P : Set (Fin 2 → ℂ)) (T n : ℕ) : Prop := ∃ ℓ : Fin 2 → ℂ, ℓ ≠ 0 ∧ ∀ i, ℓ i ≠ 0 →
  ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), (∀ γ, x γ ∈ P) →
    (∀ γ γ', ℓ ⬝ᵥ (x γ - x γ') / ℓ i ∈ Λ.lattice → γ = γ') → Fintype.card Γ * T ≤ n

def IsMatrixCardZmodNeZeroPred : Prop := ∀ (Λ : PeriodPair) η θ, CoreArithmeticNs218 Λ η θ → ∀ (N T : ℕ) (P : Set (Fin 2 → ℂ)) (x₀ : Fin 2 → ℂ)
  (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), ∀ f ∈ submoduleDef_2 Λ η N, f ≠ 0 → IsComplexAnalyticExistsPred8 P f →
  ((2 * T + 1 : ℕ) : ℕ∞) ≤ (mvpoly_poly_ideal_eq_zero_lem_10 x₀ f).order → (∀ γ, x γ ∈ P) → (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') →
    Fintype.card Γ * T ^ 2 ≤ 16 * (N + 1) ^ 2 ∨ IsCardExistsPred82 Λ P T (2 * N)

def matrixMatrixDef_12 {p : ℕ} (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) : Set (Fin 2 → ℂ) :=
  {γ | ∃ a ∈ A, ∀ i, γ i - polynomialRingsDef_88 Λ (a i) ∈ Λ.lattice}

def ComplexAnalyticNs82 : Prop := ∀ (Λ : PeriodPair) η θ, CoreArithmeticNs218 Λ η θ → ∀ (p : ℕ) [Fact p.Prime]
  (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → c ≠ 0 →
  (∀ a ∈ A, ∀ m, c (m + a) = c m) → (∀ v, ∀ k < T, matrixZmodDef_36 Λ c v k = 0) →
    ∃ f ∈ submoduleDef_2 Λ η (p ^ 2), f ≠ 0 ∧ IsComplexAnalyticExistsPred8 (matrixMatrixDef_12 Λ A) f ∧
      ∀ (v : Fin 2 → ℂ), ∀ k < T, iteratedDeriv k (fun t : ℂ => f (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0

def CoreArithmeticNs1888 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (T n : ℕ),
  IsArtinGaloisExistsPred470 Λ → 1 ≤ T → IsCardExistsPred82 Λ (matrixMatrixDef_12 Λ A) T n → ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
    max (ν 0).natAbs (ν 1).natAbs ^ 2 * {v | ∃ a ∈ A, v = Matrix.vecMul (fun i => (ν i : ZMod p)) a}.ncard * T ≤ n

def IsPrimeZmodMemPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a b : Fin 2 → ZMod p),
  polynomialRingsDef_88 Λ a - polynomialRingsDef_88 Λ b ∈ Λ.lattice → a = b

def IsComplexAnalyticEqPred30 : Prop := AbelianHeightsNs542 → IdealAbsSumStruct
def IsPolynomialRingsEqPred572 : Prop := AbelianHeightsNs542 → IsMvpolyPolySubmoduleEventuallyPred
def ComplexAnalyticLawsNs : Prop := CoreArithmeticNs3690 → AnalyticSumStruct
def MatrixLinearNs168 : Prop := IsCardEqZeroPred → IsSchemeIffPred4
def ComplexAnalyticNs98 : Prop := IsSchemeIffPred4 → IsMvpolyPolyEqPred136
def MatrixLinearNs154 : Prop := AbelianHeightsNs542 → CoreArithmeticNs3690 → IsSchemeIffPred4 → ArtinGaloisNs1062
def IsComplexAnalyticEqPred310 : Prop := AbelianHeightsNs542 → CoreArithmeticNs3690 → AnalyticSumStruct → IdealAbsSumStruct → IsMvpolyPolySubmoduleEventuallyPred → IsCardEqZeroPred → IsSchemeIffPred4 →
  IsMvpolyPolyEqPred136 → ArtinGaloisNs1062 → IsMatrixCardZmodNeZeroPred

structure ComplexAnalyticStruct10 : Prop where
  order : AbelianHeightsNs542
  artinGaloisDef_1462 : IsComplexAnalyticEqPred30
  count : IsPolynomialRingsEqPred572
  IsAbsExistsPred204 : CoreArithmeticNs3690
  val_fld_1838 : ComplexAnalyticLawsNs
  theta : IsTensorLiouvilleExistsPred62
  zeros : IsCardEqZeroPred
  witt_subspace_eq_of_mvpoly_poly_lem_350 : MatrixLinearNs168
  translation : ComplexAnalyticNs98
  artin_galois_eq_lem_9182 : MatrixLinearNs154
  core_arithmetic_prop_of_log_supp_lem : IsComplexAnalyticEqPred310
  ideal_discr_finrank_exists_lem : ComplexAnalyticNs82
  line : CoreArithmeticNs1888
  distinct : IsPrimeZmodMemPred2

theorem matrix_linear_ne_zero_lem_424 (s : ComplexAnalyticStruct10) : IsPrimeSuppAbsExistsPred := by
  intro p _ Λ A c T hp hΛ hc hA hT h_eq_hyp_5496
  obtain ⟨η, θ, hθ⟩ := s.theta Λ
  obtain ⟨f, hf, linear_recurrence_eq_lem_96, hper, h_step_hyp_30152⟩ := s.ideal_discr_finrank_exists_lem Λ η θ hθ p A c _ hp hc hA h_eq_hyp_5496
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := s.witt_subspace_eq_of_mvpoly_poly_lem_350 s.zeros
  have := Fintype.ofFinite A
  have p1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (s.core_arithmetic_prop_of_log_supp_lem s.order s.IsAbsExistsPred204 (s.val_fld_1838 s.IsAbsExistsPred204) (s.artinGaloisDef_1462 s.order) (s.count s.order) s.zeros witt_subspace_eq_of_mvpoly_poly_lem_350
    (s.translation witt_subspace_eq_of_mvpoly_poly_lem_350) (s.artin_galois_eq_lem_9182 s.order s.IsAbsExistsPred204 witt_subspace_eq_of_mvpoly_poly_lem_350) Λ η θ hθ _ T _ ![Λ.ω₁ / 2, Λ.ω₂ / 2] A
    (fun a i => polynomialRingsDef_88 Λ (a.1 i)) f hf linear_recurrence_eq_lem_96 hper ((s.order _ _).1.2 fun v k hk => ?_)
    (fun a => ⟨a.1, a.2, fun i => by simp⟩) fun a b h => Subtype.ext (funext fun i => s.distinct p Λ _ _ (h i))).imp
    (fun h => ?_) fun h => ?_
  · exact (((s.IsAbsExistsPred204 _).2 f ((witt_subspace_eq_of_mvpoly_poly_lem_350 Λ η θ hθ _).1 f hf).1).2.2 v k).symm.trans (h_step_hyp_30152 v k (by omega))
  · rw [Nat.card_eq_fintype_card]
    exact h.trans (by nlinarith)
  · obtain ⟨ν, h₁, h₂⟩ := s.line p Λ A T _ hΛ hT h
    exact ⟨ν, h₁, h₂.trans (by omega)⟩

end Corollaries.CoreArithmeticNs3564
