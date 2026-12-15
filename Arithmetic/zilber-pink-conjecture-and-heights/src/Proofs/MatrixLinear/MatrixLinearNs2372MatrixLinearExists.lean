import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart5

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def IsMatrixLinearExistsPred524 (g M : ℕ) : Prop := ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ absDef_314 g, ∃ τ' u, SchemesCurvesNs244 σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def IsMatrixLinearExistsPred248 (g M : ℕ) : Prop := ∀ (τ : ℂ → ArtinGaloisNs1088 g) (c₀ : MatrixLinearNs1568 g M), ArtinGaloisNs2220 τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, ArtinGaloisNs1668 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ submoduleAbsDef 𝔩 (τ 0)) ∧
    ∀ a b, IsMvpolyPolyMatrixExistsPred142 a (artinGaloisDef_934 τ) → IsMvpolyPolyMatrixExistsPred142 b (fun t => artin_galois_eq_lem_56 M c₀ (τ t)) → finrankDef_12 𝔩 (τ 0) + 1 ≤ a + b
def IsCardAbsExistsPred2 (g M : ℕ) (c : ℝ) : Prop := ∀ (V : Set (ArtinGaloisNs1088 g)) (ε : ℝ), Closed2 (artinGaloisDef_872 M) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (ArtinGaloisNs1088 g)) (v : ArtinGaloisNs1088 g → PlacedSiteTensor g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ CombinatoricsGraphNs10 c p ∧ WittSubspacePointsNs4 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → ArtinGaloisNs1088 g) (w : ℂ → PlacedSiteTensor g ℂ),
      ArtinGaloisNs2220 τ ∧ ComplexAnalyticNs154 (artinGaloisDef_934 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ WittSubspacePointsNs4 (w t) (τ t)
def IsMatrixLinearLtPred54 : Prop := ∀ g (c : ℝ), 0 < c → ConvexMeasureNs412 fun M => IsCardAbsExistsPred2 g M c
theorem matrix_linear_eq_lem_10058 (h : MvpolyPolyIdealStruct166) : IsMatrixLinearLtPred54 := fun g c hc =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b V ε hV hε => h₁ M a b V c ε hV hc hε⟩
def matrixLinearDef_428 (M : ℕ) (p : ArtinGaloisNs1088 g) : Set (ArtinGaloisNs1088 g) := abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 (submoduleDef_14 p))
def IsMatrixLinearExistsPred94 (M : ℕ) (S : Set (ArtinGaloisNs1088 g)) (N : ℕ) : Prop :=
  ∃ (𝔥 : Lie g) (τ : ArtinGaloisNs1088 g), ConvexMeasureNs1540 𝔥 τ ∧ SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N ∧ S = abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥)
def hasDerivDef_8 (M : ℕ) : ℂ := ex (1 / (2 * M ^ 2))
def core_arithmetic_le_lem_90 (τ : ArtinGaloisNs1088 g) : AbelianHeightsNs14 g ℂ := (-I) • toC (artinGaloisDef_132 τ)
def Over (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (M : ℕ) : Prop := ∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 M γ.1 1 → γ ∈ Γ

def MatrixLinearNs2180 : Prop := ∀ g M, 0 < M → IsMatrixLinearExistsPred524 g M →
  (∀ σ : ℂ ≃+* ℂ, σ (hasDerivDef_8 M) = hasDerivDef_8 M → ∀ p ∈ absDef_314 g, ∃ p' u, SchemesCurvesNs244 σ p p' u ∧ F.ArtinGaloisNs4 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) σ p p') ∧
  ∀ p : ArtinGaloisNs1088 g, CombinatoricsGraphNs366 p → ∀ c₀ c, artin_galois_eq_lem_56 M c₀ p c ∈ F.AlgebraicNumbers
def IsAbsIffPred14 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 →
  (∀ S, WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) S ↔ ∃ (𝔥 : Lie g) (τ : ArtinGaloisNs1088 g), ConvexMeasureNs1540 𝔥 τ ∧ S = abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔥 τ)) ∧
  (∀ S, WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) S → ∀ γ : IsMultiplicativeSpectrumPoint g, WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) (arithmeticAction γ.1 '' S)) ∧
  ∀ p ∈ absDef_314 g, IsLeast {S | WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) S ∧ p ∈ S} (matrixLinearDef_428 M p) ∧ dim (artinGaloisDef_872 M) (matrixLinearDef_428 M p) = sd p ∧
    ∀ N, IsMatrixLinearExistsPred94 M (matrixLinearDef_428 M p) N ↔ ∃ 𝔥 : Lie g, ConvexMeasureNs1540 𝔥 p ∧ finrankDef_12 𝔥 p = sd p ∧ SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N
def IsMatrixLinearEqPred1230 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → IsMatrixLinearExistsPred524 g M →
  F.Spec (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M)) (matrixLinearDef_428 M) (IsMatrixLinearExistsPred94 M) (hasDerivDef_8 M)
def MvpolyPolyMatrixStruct36 : Prop := ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] [CharZero E] (n : ℕ) (s : Fin n → Ω)
  (P : Fin n → MvPolynomial (Fin n) E), (∀ i, aeval s (P i) = 0) →
    (Matrix.of fun i j => aeval s (pderiv j (P i))).det ≠ 0 → ∀ i, IsAlgebraic E (s i)
def MvpolyPolyStruct106 : Prop := ∀ (κ κ' : Type) [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ), ComplexAnalyticNs154 s → ComplexAnalyticNs154 f → IsMvpolyPolyMatrixExistsPred142 r s →
  (∀ n, (κ' ≃ Fin n) → IsMvpolyPolyMatrixExistsPred142 (r + n) fun t => Sum.elim (s t) (f t)) ∧
  ((∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ), (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t j) = 0) → IsMvpolyPolyMatrixExistsPred142 r f)
def MvpolyPolyFinrankStruct26 : Prop := ∀ (κ ι : Type) [Fintype κ] (m r : ℕ) (w : ℂ → κ → ℂ) (s : ℂ → Fin m → ℂ)
  (E : ι → MvPolynomial (κ ⊕ Fin m) ℂ) (U : Submodule ℂ (Fin m → ℂ)), ComplexAnalyticNs154 w → ComplexAnalyticNs154 s → IsMvpolyPolyMatrixExistsPred142 r w →
  (∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (w t) (s t)) (E i) = 0) →
  (∀ y, (∀ i, deriv (fun e : ℂ => eval (Sum.elim (w 0) (s 0 + e • y)) (E i)) 0 = 0) → y ∈ U) →
    IsMvpolyPolyMatrixExistsPred142 (r + Module.finrank ℂ U) s
def IsMatrixLinearEqZeroPred34 : Prop := ∀ g, ∀ τ₀ ∈ absDef_314 g, (∀ s, IsMvpolyPolyMvpolyLePred2 τ₀ s * core_arithmetic_le_lem_90 τ₀ = IsMvpolyPolyMvpolyLePred2 τ₀ s ∧ core_arithmetic_le_lem_90 τ₀ * IsMvpolyPolyMvpolyLePred2 τ₀ s = -IsMvpolyPolyMvpolyLePred2 τ₀ s) ∧
  (∀ s ∈ matrix_linear_eq_lem_10600 τ₀, ∀ w, WittSubspacePointsNs4 w (matrixLinearDef_1386 τ₀ s) →
    matrixDef_792 τ₀ * (1 - IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrix_linear_exists_lem_20 w (core_arithmetic_le_lem_90 τ₀ + (2 : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) * (1 + IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrixDef_106 τ₀ = 0) ∧
  ∀ (𝔥 : Lie g) N v, ConvexMeasureNs1540 𝔥 τ₀ → MatrixLinearNs80 𝔥 N v → matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (core_arithmetic_le_lem_90 τ₀) = (N : ℂ) • core_arithmetic_le_lem_90 τ₀ ∧
    ∀ s : ArtinGaloisNs1088 g, s.IsSymm →
      matrixDef_792 τ₀ * (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) - (N : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrixDef_106 τ₀ = 0 → s ∈ slice 𝔥 τ₀
def PolynomialRingsNs120 : Prop := ∀ g (𝔥 𝔩 : Lie g) N (v : PlacedSiteTensor g ℤ) (τ : ℂ → ArtinGaloisNs1088 g) (w : ℂ → PlacedSiteTensor g ℂ), ComplexAnalyticNs154 (artinGaloisDef_934 τ) → ComplexAnalyticNs154 (artinGaloisDef_934 w) →
  IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) → w 0 = v.map (Int.cast : ℤ → ℂ) → MatrixLinearNs80 𝔥 N v → ConvexMeasureNs1540 𝔥 (τ 0) → ArtinGaloisNs1668 𝔩 (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ submoduleAbsDef 𝔩 (τ 0) ∧ WittSubspacePointsNs4 (w t) (τ t)) →
    IsMvpolyPolyMatrixExistsPred142 (1 + Module.finrank ℂ ↥(slice 𝔩 (τ 0) ⊓ slice 𝔥 (τ 0))) (artinGaloisDef_934 τ)
def MatrixLinearNs352 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → IsMatrixLinearExistsPred248 g M → ∀ (V : Set (ArtinGaloisNs1088 g)) (𝔥 : Lie g) N (v : PlacedSiteTensor g ℤ) (τ : ℂ → ArtinGaloisNs1088 g)
  (w : ℂ → PlacedSiteTensor g ℂ), Closed2 (artinGaloisDef_872 M) V → ArtinGaloisNs2220 τ → ComplexAnalyticNs154 (artinGaloisDef_934 w) → IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → MatrixLinearNs80 𝔥 N v → ConvexMeasureNs1540 𝔥 (τ 0) → finrankDef_12 𝔥 (τ 0) = sd (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ WittSubspacePointsNs4 (w t) (τ t)) → F.CoreArithmeticNs78 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (matrixLinearDef_428 M) V (τ 0)
def PolynomialRingsNs1402 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ (γ : IsMultiplicativeSpectrumPoint g) (V : Set (ArtinGaloisNs1088 g)) p, V ⊆ absDef_314 g → p ∈ absDef_314 g →
  F.CoreArithmeticNs78 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (matrixLinearDef_428 M) (arithmeticAction γ.1 '' V) (arithmeticAction γ.1 p) → F.CoreArithmeticNs78 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (matrixLinearDef_428 M) V p
def PolynomialRingsNs736 : Prop := ∀ g M 𝒯 (c : ℝ), ConvexMeasureCellNs8 g M 𝒯 → IsMatrixLinearExistsPred248 g M → 0 < c →
  (∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)) → IsCardAbsExistsPred2 g M c →
  F.AbelianHeightsNs6 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (matrixLinearDef_428 M) (IsMatrixLinearExistsPred94 M)

def IsMatrixNormExistsPred10 : Prop := ∀ g (y : artinGaloisDef_1040 g → ℚ) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ absDef_314 g,
  (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖mvpolyPolyDef_720 τ y‖ ≤ C
def IsMvpolyPolyExistsPred148 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∃ e : ℕ, 0 < e ∧
  (∀ (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) k f, Over Γ M → IsForm Γ k f → NormStruct20 M (2 * e * k) fun τ => f τ ^ e) ∧
  ∀ k (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ), P.IsHomogeneous k →
    IsForm (artin_galois_exists_of_submodule_lem g M) (e * k) fun τ => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P ^ (2 * e)
def IsAbsEqZeroPred34 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ b (u : ArtinGaloisNs1088 g → ℂ), NormStruct20 M b u →
  Closed2 (artinGaloisDef_872 M) {τ ∈ absDef_314 g | u τ = 0}
def IsMatrixLinearIffPred134 : Prop := ∀ g (Γ Γ' : Subgroup (IsMultiplicativeSpectrumPoint g)) k h, Γ'.FiniteIndex → IsForm Γ' k h →
  ∃ f ∈ forms Γ, ∀ τ ∈ absDef_314 g, f τ = 0 ↔ ∃ γ ∈ Γ, h (arithmeticAction γ.1 τ) = 0
def IsMatrixLinearIffPred44 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g), Over Γ M →
  ∀ W, Closed2 (forms Γ) W ↔ Closed2 (artinGaloisDef_872 M) W ∧ abelian_heights_le_lem_94 Γ W = W
def IsMatrixLinearEqPred1946 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g), Over Γ M →
  F.IsAbsExistsPred300 (absDef_314 g) (artinGaloisDef_872 M) (WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M)) → IsAbsEqPred30 (artinGaloisDef_872 M) (artin_galois_exists_of_submodule_lem g M) →
    WellDefined (forms Γ) Γ ∧ IsAbsEqPred30 (forms Γ) Γ ∧ AtypFinite (forms Γ) Γ

theorem ConvexMeasureNs412.core_arithmetic_eq_lem_264 {P Q : ℕ → Prop} (h : ConvexMeasureNs412 P) (h' : ConvexMeasureNs412 Q) : ConvexMeasureNs412 fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M hM hd =>
    ⟨h₁ M hM ((Dvd.intro b rfl).trans hd), h₂ M hM ((Dvd.intro_left a rfl).trans hd)⟩⟩

theorem matrix_linear_prop_lem_2282 (hR : IsArtinGaloisExistsPred504) (hL : IsMatrixLinearExistsPred50) (hG : IsArtinGaloisExistsPred268) (hA : MatrixLinearNs1428) (hC : IsMatrixLinearLtPred54) (hX : IsArtinGaloisEqPred1432) (mod : ArtinGaloisStruct8) (matrix_linear_eq_lem_5996 : IsAbsIffPred14)
    (core_arithmetic_eq_lem_17954 : IsMatrixLinearEqPred1230) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (core_arithmetic_ne_zero_lem_70 : F.MatrixLinearNs1854) (core_arithmetic_eq_lem_21782 : F.ArtinGaloisStruct82) (h_step_hyp_58726 : IsMatrixLinearEqPred1946) : ZilberPink := by
  intro g Γ ⟨N, hN, hΓ⟩
  obtain ⟨c, hc, h_step_hyp_26672⟩ := hR g
  obtain ⟨M₀, h₀, h⟩ := ((((hL g).core_arithmetic_eq_lem_264 (hG g)).core_arithmetic_eq_lem_264 (hA g)).core_arithmetic_eq_lem_264 (hC g c hc)).core_arithmetic_eq_lem_264 (hX g)
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, artinGaloisDef_132⟩ := h (M₀ * N) (Nat.mul_pos h₀ hN) (Dvd.intro N rfl)
  have hs := core_arithmetic_eq_lem_17954 g _ 𝒯 l ga
  have hm := mod g _ 𝒯 l
  refine h_step_hyp_58726 g _ 𝒯 l Γ (fun γ hγ => hΓ γ fun i j => dvd_trans ?_ (hγ i j)) (core_arithmetic_ne_zero_lem_70 _ _ _ _ _ _ _ _ _ hm hs).1
    (core_arithmetic_eq_lem_21782 _ _ _ _ _ _ _ _ _ hm hs ?_ (matrix_linear_lt_lem_352 g _ 𝒯 c l as hc h_step_hyp_26672 co))
  · exact Int.natCast_dvd_natCast.2 (Dvd.intro_left M₀ rfl)
  · obtain ⟨c', k, hk⟩ := artinGaloisDef_132
    refine ⟨c', k, fun d p hp hd => ?_⟩
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
    exact ⟨n, h4, (((matrix_linear_eq_lem_5996 g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

end MatrixLinearNs2372
