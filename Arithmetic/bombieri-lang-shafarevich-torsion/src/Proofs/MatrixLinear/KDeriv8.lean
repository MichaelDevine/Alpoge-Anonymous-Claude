import Mathlib

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.K
open MeasureTheory Filter Topology Metric Set
open scoped ComplexOrder ContDiff NNReal ENNReal
open Function (Injective Bijective update)

section IsCombinatoricsGraphIffPred16
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def derivDef_8 (u : (κ → ℂ) → ℂ) (a : κ) (z : κ → ℂ) : ℂ :=
  (fderiv ℝ u z (Pi.single a 1) - Complex.I * fderiv ℝ u z (Pi.single a Complex.I)) / 2
def core_arithmetic_eq_of_matrix_lem_476 (u : (κ → ℂ) → ℝ) (z : κ → ℂ) : Matrix κ κ ℂ := fun a b => derivDef_8 (fun y => star (derivDef_8 (fun x => (u x : ℂ)) b y)) a z
def coreArithmeticDef_1216 (H : κ → Matrix κ κ ℂ) : ℝ := (2 / Real.pi) ^ Fintype.card κ *
  (∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, H i (σ i) (τ i)).re
def convexMeasureDef_24 (u : κ → (κ → ℂ) → ℝ) (z : κ → ℂ) : ℝ := coreArithmeticDef_1216 fun i => core_arithmetic_eq_of_matrix_lem_476 (u i) z
def MatrixLinearNs812 (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ContDiffOn ℝ ∞ u U ∧ ∀ z ∈ U, (core_arithmetic_eq_of_matrix_lem_476 u z).PosSemidef
def PolynomialRingsNs402 (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) (w : ℕ → (κ → ℂ) → ℝ) : Prop := (∀ l, MatrixLinearNs812 U (w l)) ∧ TendstoLocallyUniformlyOn w u atTop U
def IsMatrixLinearExistsPred (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ∃ w, PolynomialRingsNs402 U u w
def WittSubspaceNs680 (U : Set (κ → ℂ)) (h : (κ → ℂ) → ℝ) : Prop := MatrixLinearNs812 U h ∧ MatrixLinearNs812 U (-h)
def ConvexMeasureNs42 {X : Type} [TopologicalSpace X] (U : Set X) (χ : X → ℝ) : Prop := Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U
def CombinatoricsGraphNs72 {X : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (m : Measure X) : Prop :=
  m Uᶜ = 0 ∧ ∀ K ⊆ U, IsCompact K → m K < ⊤
def IsTendstoIntegralEqPred {X I : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (F : Filter I) (m : I → Measure X) (m' : Measure X) : Prop :=
  ∀ χ, ConvexMeasureNs42 U χ → Tendsto (fun i => ∫ z, χ z ∂m i) F (𝓝 (∫ z, χ z ∂m'))
def IsTendstoIntegralEqPred2 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)) : Prop := CombinatoricsGraphNs72 U m ∧
  ∀ w : κ → ℕ → (κ → ℂ) → ℝ, (∀ i, PolynomialRingsNs402 U (u i) (w i)) → ∀ χ, ConvexMeasureNs42 U χ →
    Tendsto (fun l => ∫ z, χ z * convexMeasureDef_24 (w · l) z) atTop (𝓝 (∫ z, χ z ∂m))
def matrix_eq_lem_2602 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Measure (κ → ℂ) := Classical.epsilon (IsTendstoIntegralEqPred2 U u)
def ConvexMeasureSitesNs2 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Prop := IsOpen U ∧ ∀ i, IsMatrixLinearExistsPred U (u i)
def cont_measurable_norm_eq_lem {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2
def mvpolyPolyDef_42 {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (cont_measurable_norm_eq_lem z) / 2
def norm_ne_zero_of_deriv_inj_lem {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (1 + cont_measurable_norm_eq_lem z) / 2
def WittSubspaceNs114 {ι : Type} [Fintype ι] (D : Set (κ → ℂ)) (γ : (κ → ℂ) → ι → ℂ) (M : Set (ι → ℂ)) : Prop :=
  IsOpen D ∧ AnalyticOnNhd ℂ γ D ∧ MapsTo γ D M
def artinGaloisDef_56 {ι : Type} [Fintype ι] (γ : (κ → ℂ) → ι → ℂ) (z : κ → ℂ) : ℕ := Module.finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap)
end IsCombinatoricsGraphIffPred16
def CoreArithmeticNs186 (P : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Prop) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ], P κ

def IsFinrankSubmoduleMatrixEqZeroPred : Prop := CoreArithmeticNs186 fun κ _ _ => ∀ H : κ → Matrix κ κ ℂ, (∀ σ : Equiv.Perm κ, coreArithmeticDef_1216 (H ∘ σ) = coreArithmeticDef_1216 H) ∧ ((∀ i, (H i).PosSemidef) → 0 ≤ coreArithmeticDef_1216 H) ∧
  (∀ A : Matrix κ κ ℂ, coreArithmeticDef_1216 (fun i => A * H i * A.conjTranspose) = ‖A.det‖ ^ 2 * coreArithmeticDef_1216 H) ∧
  (∀ i A (c : ℝ), coreArithmeticDef_1216 (update H i (H i + (c : ℂ) • A)) = coreArithmeticDef_1216 H + c * coreArithmeticDef_1216 (update H i A)) ∧
  ∀ (s : Finset κ) (W : Submodule ℂ (κ → ℂ)), (∀ i, (H i).PosSemidef) → (∀ i ∈ s, ∀ v ∈ W, Matrix.vecMul v (H i) = 0) →
    (Fintype.card κ < Module.finrank ℂ W + s.card → coreArithmeticDef_1216 H = 0) ∧ ((∀ i ∉ s, (H i).PosDef) → (∀ i ∈ s, ∀ v, Matrix.vecMul v (H i) = 0 → v ∈ W) →
      Module.finrank ℂ W + s.card ≤ Fintype.card κ → 0 < coreArithmeticDef_1216 H)
def IsMatrixDerivMemPred : Prop := CoreArithmeticNs186 fun κ _ _ => CoreArithmeticNs186 fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ u, IsOpen U → WittSubspaceNs114 D γ U →
  (ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ (u ∘ γ) D ∧ ∀ z ∈ D, ∀ A : Matrix κ ι ℂ, (∀ a i, A a i = fderiv ℂ γ z (Pi.single a 1) i) →
    core_arithmetic_eq_of_matrix_lem_476 (u ∘ γ) z = A * core_arithmetic_eq_of_matrix_lem_476 u (γ z) * A.conjTranspose) ∧ (MatrixLinearNs812 U u → MatrixLinearNs812 D (u ∘ γ)) ∧ (IsMatrixLinearExistsPred U u → IsMatrixLinearExistsPred D (u ∘ γ))
def IsAnalyticMatrixLogIffPred : Prop := CoreArithmeticNs186 fun κ _ _ => (∀ z : κ → ℂ, core_arithmetic_eq_of_matrix_lem_476 cont_measurable_norm_eq_lem z = 1 ∧ (core_arithmetic_eq_of_matrix_lem_476 norm_ne_zero_of_deriv_inj_lem z).PosDef) ∧ MatrixLinearNs812 {z : κ → ℂ | z ≠ 0} mvpolyPolyDef_42 ∧ MatrixLinearNs812 (univ : Set (κ → ℂ)) (cont_measurable_norm_eq_lem - norm_ne_zero_of_deriv_inj_lem) ∧
  (∀ z : κ → ℂ, z ≠ 0 → ∀ v, Matrix.vecMul v (core_arithmetic_eq_of_matrix_lem_476 mvpolyPolyDef_42 z) = 0 ↔ v ∈ ℂ ∙ z) ∧ ∀ U : Set (κ → ℂ), IsOpen U →
  (∀ p : (κ → ℂ) → ℂ, AnalyticOnNhd ℂ p U → WittSubspaceNs680 U (fun z => (p z).re) ∧ ((∀ z ∈ U, p z ≠ 0) → WittSubspaceNs680 U fun z => Real.log ‖p z‖)) ∧
  ∀ u v, MatrixLinearNs812 U u → MatrixLinearNs812 U v → (∀ c ≥ (0 : ℝ), MatrixLinearNs812 U (u + c • v)) ∧ ∀ ε > (0 : ℝ), MatrixLinearNs812 U fun z => ε * Real.log (Real.exp (u z / ε) + Real.exp (v z / ε))
def IsValExistsPred78 : Prop := CoreArithmeticNs186 fun κ _ _ => ∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : κ ⊕ κ → Derivation ℂ A A) (J : Ideal A) (φ : A →+ ℂ),
  (∀ c c' x, D c (D c' x) = D c' (D c x)) → (∀ c, ∀ x ∈ J, D c x ∈ J ∧ φ (D c x) = 0) →
    let IsMatrixLinearLePred76 := fun u : κ → A => ∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ j, D (.inl (σ j)) (D (.inr (τ j)) (u j))
    ∀ a ∈ J, ∀ u i, φ (a * IsMatrixLinearLePred76 u) = φ (u i * IsMatrixLinearLePred76 (update u i a))
def IsIntegralEqPred : Prop := CoreArithmeticNs186 fun κ _ _ => ∀ (U : Set (κ → ℂ)) a (u : κ → (κ → ℂ) → ℝ) i, IsOpen U → ConvexMeasureNs42 U a → ContDiff ℝ ∞ a →
  (∀ j, ContDiffOn ℝ ∞ (u j) U) → ∫ z, a z * convexMeasureDef_24 u z = ∫ z, u i z * convexMeasureDef_24 (update u i a) z
def IsCompactAbsProdExistsPred : Prop := CoreArithmeticNs186 fun κ _ _ => ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧ K ⊆ interior K' ∧
  ∀ (u : κ → (κ → ℂ) → ℝ) (M : κ → ℝ), (∀ i, MatrixLinearNs812 (interior K') (u i) ∧ ∀ z ∈ interior K', |u i z| ≤ M i) → ∫ z in K, convexMeasureDef_24 u z ≤ C * ∏ i, M i
def IsPolynomialRingsEqPred : Prop := CoreArithmeticNs186 fun κ _ _ => ∀ (U : Set (κ → ℂ)) χ, IsOpen U → ConvexMeasureNs42 U χ → ContDiff ℝ ∞ χ → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧
  tsupport χ ⊆ interior K' ∧ ∀ (u u' : κ → (κ → ℂ) → ℝ) (M δ : ℝ), 0 ≤ M → 0 ≤ δ → (∀ i, MatrixLinearNs812 (interior K') (u i) ∧ MatrixLinearNs812 (interior K') (u' i) ∧
    ∀ z ∈ interior K', |u i z| ≤ M ∧ |u' i z| ≤ M ∧ (¬ (χ =ᶠ[𝓝 z] fun _ => χ z) → |u i z - u' i z| ≤ δ)) →
      |(∫ z, χ z * convexMeasureDef_24 u z) - ∫ z, χ z * convexMeasureDef_24 u' z| ≤ C * δ * (1 + M) ^ Fintype.card κ
def CoreArithmeticNs1006 : Prop := CoreArithmeticNs186 fun κ _ _ => ∀ U : Set (κ → ℂ), IsOpen U → (∀ m m', CombinatoricsGraphNs72 U m → CombinatoricsGraphNs72 U m' →
    (∀ χ, ConvexMeasureNs42 U χ → ContDiff ℝ ∞ χ → 0 ≤ χ → ∫ z, χ z ∂m ≤ ∫ z, χ z ∂m') → m ≤ m') ∧
  ∀ m : ℕ → Measure (κ → ℂ), (∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ l in atTop, m l K ≤ C) →
    ((∀ χ, ConvexMeasureNs42 U χ → ContDiff ℝ ∞ χ → CauchySeq fun l => ∫ z, χ z ∂m l) → ∃ m', CombinatoricsGraphNs72 U m' ∧ IsTendstoIntegralEqPred U atTop m m') ∧
    ∀ m', CombinatoricsGraphNs72 U m' → IsTendstoIntegralEqPred U atTop m m' → (∀ O ⊆ U, IsOpen O → m' O ≤ liminf (m · O) atTop) ∧ ∀ K ⊆ U, IsCompact K → limsup (m · K) atTop ≤ m' K
def IsMatrixLinearSubsetPred4 : Prop := CoreArithmeticNs186 fun κ _ _ => ∀ (U : Set (κ → ℂ)) u, ConvexMeasureSitesNs2 U u → IsTendstoIntegralEqPred2 U u (matrix_eq_lem_2602 U u) ∧ (∀ m, IsTendstoIntegralEqPred2 U u m → m = matrix_eq_lem_2602 U u) ∧
  (∀ V u', IsOpen V → V ⊆ U → (∀ i, WittSubspaceNs680 V (u' i - u i)) → ConvexMeasureSitesNs2 V u' ∧ matrix_eq_lem_2602 V u' = (matrix_eq_lem_2602 U u).restrict V) ∧
  (∀ σ : Equiv.Perm κ, matrix_eq_lem_2602 U (u ∘ σ) = matrix_eq_lem_2602 U u) ∧ ((∀ i, MatrixLinearNs812 U (u i)) → matrix_eq_lem_2602 U u = (volume.restrict U).withDensity fun z => .ofReal (convexMeasureDef_24 u z)) ∧
  ∀ i v (c c' : ℝ≥0), IsMatrixLinearExistsPred U v → matrix_eq_lem_2602 U (update u i ((c : ℝ) • u i + (c' : ℝ) • v)) = c • matrix_eq_lem_2602 U u + c' • matrix_eq_lem_2602 U (update u i v)
def IsCompactTendstoAbsEventuallyPred : Prop := CoreArithmeticNs186 fun κ _ _ => (∀ (U : ℕ → Set (κ → ℂ)) (u : ℕ → κ → (κ → ℂ) → ℝ) U' u', (∀ l, ConvexMeasureSitesNs2 (U l) (u l)) → ConvexMeasureSitesNs2 U' u' → (∀ K ⊆ U', IsCompact K → (∀ᶠ l in atTop, K ⊆ U l) ∧
    ∀ i, TendstoUniformlyOn (u · i) (u' i) atTop K) → IsTendstoIntegralEqPred U' atTop (fun l => matrix_eq_lem_2602 (U l) (u l)) (matrix_eq_lem_2602 U' u')) ∧
  ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ u (M : κ → ℝ), ConvexMeasureSitesNs2 U u → (∀ i, ∀ z ∈ U, |u i z| ≤ M i) → (matrix_eq_lem_2602 U u).real K ≤ C * ∏ i, M i
def IsMatrixLePred6 : Prop := CoreArithmeticNs186 fun κ _ _ => CoreArithmeticNs186 fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ, IsOpen U → WittSubspaceNs114 D γ U →
  (∀ (e : κ ≃ ι) u, ConvexMeasureSitesNs2 U u → InjOn γ D → (∀ z ∈ D, Injective (fderiv ℂ γ z)) → ∀ A ⊆ D, MeasurableSet A → matrix_eq_lem_2602 D (fun i => u (e i) ∘ γ) A = matrix_eq_lem_2602 U u (γ '' A)) ∧
  ∀ (s : Finset κ) u, ConvexMeasureSitesNs2 D u → (∀ z ∈ D, artinGaloisDef_56 γ z < s.card) → (∀ i ∈ s, ∃ v, IsMatrixLinearExistsPred U v ∧ u i = v ∘ γ) → matrix_eq_lem_2602 D u = 0
def IsMvpolyPolySumExistsPred22 : Prop := CoreArithmeticNs186 fun κ _ _ => ∀ (U : Set (κ → ℂ)) u (p : (κ → ℂ) → ℂ), ConvexMeasureSitesNs2 U u → AnalyticOnNhd ℂ p U → (∀ z ∈ U, ∃ᶠ y in 𝓝 z, p y ≠ 0) →
  matrix_eq_lem_2602 U u {z | p z = 0} = 0
def IsMatrixEqPred58 : Prop := CoreArithmeticNs186 fun κ _ _ => CoreArithmeticNs186 fun ι _ _ => ∀ (H : κ → Matrix κ κ ℂ) (G : ι → Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ), (∀ a, (H a).IsHermitian) →
  coreArithmeticDef_1216 (Sum.elim (fun a => Matrix.fromBlocks (H a) 0 0 0) G) = coreArithmeticDef_1216 H * coreArithmeticDef_1216 fun i => (G i).toBlocks₂₂
def IsSumEventuallyPred8 : Prop := CoreArithmeticNs186 fun κ _ _ => CoreArithmeticNs186 fun ι _ _ => ∀ (U : Set (κ → ℂ)) (D : Set (κ ⊕ ι → ℂ)) v (u : ι → (κ ⊕ ι → ℂ) → ℝ), ConvexMeasureSitesNs2 U v → IsOpen D →
  MapsTo (· ∘ Sum.inl) D U → (∀ i, IsMatrixLinearExistsPred D (u i)) → ∀ g : (κ ⊕ ι → ℂ) → ℝ≥0∞, Measurable g →
    ∫⁻ z, g z ∂matrix_eq_lem_2602 D (Sum.elim (fun a z => v a (z ∘ Sum.inl)) u) =
      ∫⁻ y, ∫⁻ x, g (Sum.elim y x) ∂matrix_eq_lem_2602 {x | Sum.elim y x ∈ D} (fun i x => u i (Sum.elim y x)) ∂matrix_eq_lem_2602 U v
def IsMatrixLinearNeZeroPred4 : Prop := CoreArithmeticNs186 fun κ _ _ => (∃ c > (0 : ℝ), ∀ z : κ → ℂ, convexMeasureDef_24 (fun _ => norm_ne_zero_of_deriv_inj_lem) z = c / (1 + cont_measurable_norm_eq_lem z) ^ (Fintype.card κ + 1) ∧
    convexMeasureDef_24 (fun i z => ‖z i‖ ^ 2) z = (2 / Real.pi) ^ Fintype.card κ) ∧
  IsProbabilityMeasure (matrix_eq_lem_2602 (univ : Set (κ → ℂ)) fun _ => norm_ne_zero_of_deriv_inj_lem) ∧ ∫⁻ z, .ofReal (∑ i, |Real.log ‖z i‖|) ∂matrix_eq_lem_2602 (univ : Set (κ → ℂ)) (fun _ => norm_ne_zero_of_deriv_inj_lem) ≠ ⊤
def IsSumExistsPred136 : Prop := CoreArithmeticNs186 fun κ _ _ => CoreArithmeticNs186 fun ι _ _ => ∀ c : (ι → ℕ) → ℝ≥0, ∀ φ : κ → ι, ∃ c' : ℝ≥0, ∀ (U : Set (κ → ℂ)) (v : ι → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)),
  IsOpen U → (∀ j, IsMatrixLinearExistsPred U (v j)) → (∀ s : ι → ℕ, matrix_eq_lem_2602 U (fun _ => ∑ j, ((s j + 1 : ℕ) : ℝ) • v j) = c s • m) → matrix_eq_lem_2602 U (v ∘ φ) = c' • m

end PolynomialRingsNs2250.K
