import Proofs.ConvexMeasure.ADynMatrixLinearNs34

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

def CoreArithmeticNs146 {ι : Type} {ρ : ℕ} (β : Fin ρ → CoreArithmeticNs226 ι) (S : Set (ι → ℂ)) : Prop := ∀ a : Fin ρ → ℂ, (∀ x ∈ S, eval x (∑ i, a i • β i) = 0) → a = 0
def IdealClosedMatrixStruct : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (CoreArithmeticNs226 ι)), (p.IsPrime → (gen p).NeBot ∧ (∀ g, (∀ x ∈ IsMvpolyPolyIdealLePred6 p, eval x g = 0) → g ∈ p) ∧ ∀ S,
    (S ∈ gen p ↔ ∃ g ∉ p, ∀ x ∈ IsMvpolyPolyIdealLePred6 p, eval x g ≠ 0 → x ∈ S) ∧ ((∃ᶠ x in gen p, x ∈ S) ↔ ∀ g ∉ p, ∃ x ∈ S, x ∈ IsMvpolyPolyIdealLePred6 p ∧ eval x g ≠ 0)) ∧
  (∀ ρ (β : Fin ρ → CoreArithmeticNs226 ι) S, CoreArithmeticNs146 β S → ∃ x : Fin ρ → ι → ℂ, (∀ i, x i ∈ S) ∧ (Matrix.of fun i => ev β (x i)).det ≠ 0) ∧
  (∀ (κ : Type) (s : κ → CoreArithmeticNs226 ι) (τ : MatrixLinearNs34) x, ev (absDef_436 τ s) (τ ∘ x) = τ ∘ ev s x) ∧ (IsClosed (IsMvpolyPolyIdealLePred6 p) ∧ ∀ τ, IsMvpolyPolyIdealLePred6 (mvpolyPolyIdealDef_84 τ p) = (τ ∘ ·) '' IsMvpolyPolyIdealLePred6 p) ∧
    ∀ (ψ : ConvexMeasureDynNs ι), (∀ τ z, ψ.at τ z ∈ Set.Icc (0 : ℝ) ψ.t) ∧ (∀ τ, Measurable (ψ.at τ)) ∧
    (∀ x, Measurable fun τ : MatrixLinearNs34 => ψ.at τ (τ ∘ x)) ∧ ∀ τ z, ev (absDef_436 τ (Sum.elim ψ.a ψ.b)) z ≠ 0 → ContinuousAt (ψ.at τ) z
def IdealFinrankPrimeStruct : Prop := ∀ (ι : Type) (p : Ideal (CoreArithmeticNs226 ι)), p.IsPrime → ∀ B L M : MatrixLinearNs1520 p, (B ≤ L → Sub B L) ∧ (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M)) ∧
  (Sub B L → ∀ n, Sub (B ^ n) (L ^ n)) ∧ (M ≠ ⊥ → M.FG → Sub B (B * M)) ∧ (∀ n, B.FG → B ^ (n + 1) ≤ L * B ^ n → Sub B L) ∧
  (Sub B L → ∃ N : MatrixLinearNs1520 p, N ≠ ⊥ ∧ N.FG ∧ ∀ (j : ℕ) (E : MatrixLinearNs1520 p), E.FG → L.FG → Module.finrank ℂ ↥(B ^ j * E) ≤ Module.finrank ℂ ↥(L ^ j * E * N)) ∧
  ∀ (κ κ' : Type) [Finite κ] [Finite κ'] (s : κ → CoreArithmeticNs226 ι) (s' : κ' → CoreArithmeticNs226 ι), (coreArithmeticDef_62 p s).FG ∧ (coreArithmeticDef_62 p s = ⊥ ↔ ∀ k, s k ∈ p) ∧ coreArithmeticDef_62 p (fun k : κ × κ' => s k.1 * s' k.2) = coreArithmeticDef_62 p s * coreArithmeticDef_62 p s' ∧
    ∀ (I : Type) [Fintype I] (μ : I → Type) (t : ∀ i, μ i → CoreArithmeticNs226 ι), coreArithmeticDef_62 p (fun k : ∀ i, μ i => ∏ i, t i (k i)) = ∏ i, coreArithmeticDef_62 p (t i)
def IsConvexMeasureExistsPred150 : Prop := ∀ (ι κ κ' Ω : Type) [Finite κ] [Finite κ'] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → CoreArithmeticNs226 ι) (b : κ' → CoreArithmeticNs226 ι), (∃ k, aeval y (s k) ≠ 0) →
  let K := IntermediateField.adjoin ℂ (ArtinGaloisNs3042.linear_recurrence_le_lem fun k => aeval y (s k)); let P := ∃ m, Sub (coreArithmeticDef_62 (ArtinGaloisNs3042.polyIdealPrimeDef ℂ y) b) (coreArithmeticDef_62 (ArtinGaloisNs3042.polyIdealPrimeDef ℂ y) s ^ (m + 1))
  (P → ∀ x ∈ ArtinGaloisNs3042.linear_recurrence_le_lem fun k => aeval y (b k), IsAlgebraic K x) ∧ ((∀ k, IsAlgebraic K (aeval y (b k))) → P)
def IsPolynomialRingsLePred208 : Prop := IdealFinrankPrimeStruct → IsConvexMeasureExistsPred150 → IsFinrankExistsPred134
def PolynomialRingsNs64 {ι : Type} {r : ℕ} (p : Ideal (CoreArithmeticNs226 ι)) (q : Fin (r + 1) → CoreArithmeticNs226 ι) (δ : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), ArtinGaloisNs3042.polyIdealPrimeDef ℂ y = p →
  AlgebraicIndependent ℂ (fun i : Fin r => aeval y (q i.succ) / aeval y (q 0)) ∧ aeval y (q 0) ≠ 0 ∧
    (IntermediateField.adjoin ℂ (ArtinGaloisNs3042.linear_recurrence_le_lem fun k => aeval y (q k))).relfinrank (IntermediateField.adjoin ℂ (Set.range y)) = δ
def IsConvexMeasureExistsPred64 : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ q : Fin (r + 1) → CoreArithmeticNs226 ι, ContainsSpecialLinear p q → ∃ δ, CombinatoricsGraphNs838 (coreArithmeticDef_62 p q) r δ ∧ PolynomialRingsNs64 p q δ
def IsConvexMeasureEqPred236 : Prop := IdealFinrankPrimeStruct → PolynomialRingsNs1822 → IsConvexMeasureExistsPred64 → IsConvexMeasureExistsPred56
def IsPolySeparableNatDegExistsPred : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ (q : Fin (r + 1) → CoreArithmeticNs226 ι) δ, 0 < δ → PolynomialRingsNs64 p q δ → ∀ g ∉ p, ∃ (w : CoreArithmeticNs226 (Fin r)) (χ : Polynomial (CoreArithmeticNs226 (Fin r))) (a : ι → Polynomial (CoreArithmeticNs226 (Fin r))),
  w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → (χ.map (eval t)).natDegree = δ ∧ (χ.map (eval t)).Separable ∧ (∀ z ∈ matrix_norm_sum_eq_lem p q t, eval z g ≠ 0) ∧
    Set.BijOn (fun θ i => (a i).eval₂ (eval t) θ / eval t w) {θ | χ.eval₂ (eval t) θ = 0} (matrix_norm_sum_eq_lem p q t)
def ContMeasurableInjStruct : Prop := ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  (F : X → Set Y) (U : Set X) (δ : ℕ) (ν : Measure X) [IsProbabilityMeasure ν], IsOpen U → ν Uᶜ = 0 → 0 < δ → (∀ t ∈ U, ∃ σ : Fin δ → X → Y, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = F t') → ∃ m : Measure Y, IsProbabilityMeasure m ∧
      (∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ F t).encard ∂ν) ∧ ∀ φ : Y → ℝ, Measurable φ → (∃ c, ∀ y, |φ y| ≤ c) → δ * ∫ y, φ y ∂m = ∫ t, ∑ᶠ y ∈ F t, φ y ∂ν
def IsAbsNeZeroPred40 : Prop := ∀ r (w : CoreArithmeticNs226 (Fin r)), w ≠ 0 → volume {t : Fin r → ℂ | eval t w = 0} = 0
def IsMatrixLinearEqPred1844 : Prop := IsAbsNeZeroPred40 → IsConvexMeasureExistsPred64 → IsPolySeparableNatDegExistsPred → ContMeasurableInjStruct → MatrixLinearNs1244
def PolynomialRingsNs1028 : Prop := ∀ (A : ArtinGaloisNs1916) ρ (M : Matrix (Fin ρ) (Fin ρ) ℂ), M.det ≠ 0 → let polynomial_rings_prop_lem_664 := fun τ : MatrixLinearNs34 => ∑ i, Real.log ‖τ ∘ fun j => M i j‖ - Real.log ‖τ M.det‖
  Integrable polynomial_rings_prop_lem_664 A.P ∧ (∀ τ, - Real.log ρ.factorial ≤ polynomial_rings_prop_lem_664 τ) ∧ ∫ τ, polynomial_rings_prop_lem_664 τ ∂A.P ≤ ∑ i, A.h fun j => M i j
def IsMvpolyPolySumExistsPred10 : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ (A : ArtinGaloisNs1916) (κ : Type) [Fintype κ] (s : κ → CoreArithmeticNs226 ι), ContainsSpecialLinear p s → ∃ (c : ℕ) (g : CoreArithmeticNs226 ι) (ρ : ℕ → ℕ) (β : ∀ e, Fin (ρ e) → CoreArithmeticNs226 ι), g ∉ p ∧
  (∀ e, 0 < ρ e ∧ ρ e ≤ c * (e + 1) ^ r ∧ CoreArithmeticNs146 (β e) (IsMvpolyPolyIdealLePred6 p) ∧ ∀ y ∈ IsMvpolyPolyIdealLePred6 p, eval y g ≠ 0 → ev s y ≠ 0 ∧ (ev (β e) y ≠ 0 → A.h (ev (β e) y) ≤ (e + c) * A.h (ev s y) + c)) ∧
  ∀ (B : MatrixLinearNs1520 p) (u : ℕ), Sub B (coreArithmeticDef_62 p s ^ u) → ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ e : ℕ in atTop, ∀ j : ℕ, (u * j : ℝ) ≤ ε * e →
    (Module.finrank ℂ ↥(B ^ j * coreArithmeticDef_62 p (β e)) : ℝ) ≤ (1 + 2 ^ r * ε) * ρ e
def matrixLinearDef_510 {ρ n n' : ℕ} (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (a : Fin n → Fin 2 → ℂ) (β : Fin n → Fin ρ → ℂ) (β' : Fin n' → Fin ρ → ℂ) (c : Fin n' → Fin 2) : ℂ :=
  (Matrix.of fun i k : Fin ρ × Fin 2 => (e i).elim (fun i => β i k.1 * a i k.2) fun j => if k.2 = c j then β' j k.1 else 0).det
def IsLogSumProdNeZeroPred : Prop := ∀ (A : ArtinGaloisNs1916) ρ n n' (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') a β β' (b : Fin n' → Fin 2 → ℂ) (Δ : ℂ), Δ ≠ 0 → (∀ j, b j ≠ 0) →
  (∀ c, matrixLinearDef_510 e a β β' c = Δ * ∏ j, b j (c j)) → ∑ j, A.h (b j) ≤ ∑ i, (A.h (a i) + A.h (β i)) + ∑ j, A.h (β' j) + Real.log (2 * ρ).factorial
def FinrankSubmoduleSumStruct : Prop := ∀ (X : Type) ρ (β : X → Fin ρ → ℂ) (l : X → Fin 2 → ℂ) (S S' : Set X), (∀ x, l x 0 ≠ 0) → let V := Submodule.span ℂ (Set.range fun (k : Fin ρ × Fin 2) x => β x k.1 * l x k.2)
  (∀ f ∈ V, (∀ x ∈ S, f x = 0) → f = 0) → (∀ a : Fin ρ → ℂ, (∀ y ∈ S', ∑ k, a k * β y k = 0) → a = 0) →
  ∃ (n n' : ℕ) (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (x : Fin n → X) (y : Fin n' → X) (Δ : ℂ), n = Module.finrank ℂ V ∧ (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ S') ∧ Δ ≠ 0 ∧
    ∀ c, matrixLinearDef_510 e (fun i => ![l (x i) 1, - l (x i) 0]) (β ∘ x) (β ∘ y) c = Δ * ∏ j, l (y j) (c j)
def IsConvexMeasureEqPred62 : Prop := IdealClosedMatrixStruct → IdealFinrankPrimeStruct → IsIntegrableMatrixLogNeZeroPred → IsMvpolyPolySumExistsPred10 → IsLogSumProdNeZeroPred → FinrankSubmoduleSumStruct → IsFinrankEqPred8
def LogCardNormStruct : Prop := ∀ (κ : Type) [Fintype κ] ρ (a : Fin ρ → κ → ℂ), (∀ i, a i ≠ 0) → ∃ ζ : κ → ℂ, (∀ k, ‖ζ k‖ = 1) ∧ (∀ i, ∑ k, ζ k * a i k ≠ 0) ∧
  ∑ i, Real.log ‖a i‖ ≤ ∑ i, Real.log ‖∑ k, ζ k * a i k‖ + ρ * Fintype.card κ
def IsConvexMeasureEqPred40 : Prop := IsMvpolyPolyEqZeroPred4 → LogCardNormStruct → IsCompactNormExistsPred
def IsConvexMeasureEqPred156 : Prop := IdealClosedMatrixStruct → IdealFinrankPrimeStruct → IsIntegrableMatrixLogNeZeroPred → PolynomialRingsNs1028 → IsMvpolyPolySumExistsPred10 → IsCompactNormExistsPred → IsMeasurableAbsSumExistsPred
def IsConvexMeasureEqPred136 : Prop := IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → IsMeasurableAbsSumExistsPred → IsMatrixLinearEqPred1446
def IsContTendstoLogEventuallyPred : Prop := ∀ r (ν : Measure (Fin r → ℂ)) c, ConvexMeasureNs1340 ν c → ∃ (T : ℕ → Finset (Fin r → ℂ)) (w : ℕ → (Fin r → ℂ) → NNReal),
  (∀ n, ∀ t ∈ T n, (∀ τ : MatrixLinearNs34, τ ∘ t ∈ T n ∧ w n (τ ∘ t) = w n t) ∧ ∀ i, ∃ a : ℤ, t i ^ (n + 1) = 2 ^ a) ∧
  (∀ δ > 0, ∀ᶠ n in atTop, ∑ t ∈ T n, w n t * ∑ i, |Real.log ‖t i‖| ≤ c + δ) ∧ ∀ φ : (Fin r → ℂ) → ℝ, (∃ b, ∀ t, |φ t| ≤ b) → (∀ᵐ t ∂ν, ContinuousAt φ t) →
    Tendsto (fun n => ∑ t ∈ T n, w n t * φ t) atTop (𝓝 (∫ t, φ t ∂ν))
def IsTendstoAbsSumEventuallyPred : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ (q : Fin (r + 1) → CoreArithmeticNs226 ι) δ ν c (m : MatrixLinearNs1814 ι), ContainsSpecialLinear p q → CombinatoricsGraphNs838 (coreArithmeticDef_62 p q) r δ → ConvexMeasureNs1340 ν c → (∀ τ, IsMeasurableNcardIntegralEqPred (mvpolyPolyIdealDef_84 τ p) (absDef_436 τ q) ν δ (m τ)) →
  ∀ g ∉ p, (∀ τ, m τ (IsMvpolyPolyIdealLePred6 (mvpolyPolyIdealDef_84 τ p))ᶜ = 0 ∧ m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0) ∧ ∃ (Y : ℕ → Finset (ι → ℂ)) (w : ℕ → (ι → ℂ) → NNReal),
    (∀ n, ∀ y ∈ Y n, y ∈ IsMvpolyPolyIdealLePred6 p ∧ eval y g ≠ 0) ∧ Tendsto (fun n => ∑ y ∈ Y n, (w n y : ℝ)) atTop (𝓝 1) ∧
    (∀ A : ArtinGaloisNs1916, ∀ δ > 0, ∀ᶠ n in atTop, ∑ y ∈ Y n, w n y * A.h (ev q y) ≤ c + δ) ∧
    ∀ (ψ : ConvexMeasureDynNs ι) (τ : MatrixLinearNs34), Tendsto (fun n => ∑ y ∈ Y n, w n y * ψ.at τ (τ ∘ y)) atTop (𝓝 (∫ z, ψ.at τ z ∂m τ))
def IsConvexMeasureEqPred48 : Prop := IsAbsNeZeroPred40 → IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → IsConvexMeasureIffPred22 → MatrixLinearNs1244 → ContMeasurableInjStruct → IsContTendstoLogEventuallyPred → IsTendstoAbsSumEventuallyPred
def IsConvexMeasureEqPred152 : Prop := IdealClosedMatrixStruct → IsTendstoAbsSumEventuallyPred → IsConvexMeasureEventuallyPred22
end PolynomialRingsNs2250.A
