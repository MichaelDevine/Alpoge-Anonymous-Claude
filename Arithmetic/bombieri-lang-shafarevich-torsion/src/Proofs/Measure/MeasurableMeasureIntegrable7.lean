import Proofs.Measure.MeasurableMeasureIntegrable29

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

def AuxNs292 {ι : Type} {ρ : ℕ} (β : Fin ρ → aux_sym_360 ι) (S : Set (ι → ℂ)) : Prop := ∀ a : Fin ρ → ℂ, (∀ x ∈ S, eval x (∑ i, a i • β i) = 0) → a = 0
def aux_sym_3208 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (aux_sym_360 ι)), (p.IsPrime → (gen p).NeBot ∧ (∀ g, (∀ x ∈ aux_sym_1908 p, eval x g = 0) → g ∈ p) ∧ ∀ S,
    (S ∈ gen p ↔ ∃ g ∉ p, ∀ x ∈ aux_sym_1908 p, eval x g ≠ 0 → x ∈ S) ∧ ((∃ᶠ x in gen p, x ∈ S) ↔ ∀ g ∉ p, ∃ x ∈ S, x ∈ aux_sym_1908 p ∧ eval x g ≠ 0)) ∧
  (∀ ρ (β : Fin ρ → aux_sym_360 ι) S, AuxNs292 β S → ∃ x : Fin ρ → ι → ℂ, (∀ i, x i ∈ S) ∧ (Matrix.of fun i => ev β (x i)).det ≠ 0) ∧
  (∀ (κ : Type) (s : κ → aux_sym_360 ι) (τ : AuxNs120) x, ev (aux_sym_8248 τ s) (τ ∘ x) = τ ∘ ev s x) ∧ (IsClosed (aux_sym_1908 p) ∧ ∀ τ, aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p) = (τ ∘ ·) '' aux_sym_1908 p) ∧
    ∀ (ψ : AuxNs790 ι), (∀ τ z, ψ.at τ z ∈ Set.Icc (0 : ℝ) ψ.t) ∧ (∀ τ, Measurable (ψ.at τ)) ∧
    (∀ x, Measurable fun τ : AuxNs120 => ψ.at τ (τ ∘ x)) ∧ ∀ τ z, ev (aux_sym_8248 τ (Sum.elim ψ.a ψ.b)) z ≠ 0 → ContinuousAt (ψ.at τ) z
def auxDef_9379 : Prop := ∀ (ι : Type) (p : Ideal (aux_sym_360 ι)), p.IsPrime → ∀ B L M : aux_sym_5898 p, (B ≤ L → Sub B L) ∧ (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M)) ∧
  (Sub B L → ∀ n, Sub (B ^ n) (L ^ n)) ∧ (M ≠ ⊥ → M.FG → Sub B (B * M)) ∧ (∀ n, B.FG → B ^ (n + 1) ≤ L * B ^ n → Sub B L) ∧
  (Sub B L → ∃ N : aux_sym_5898 p, N ≠ ⊥ ∧ N.FG ∧ ∀ (j : ℕ) (E : aux_sym_5898 p), E.FG → L.FG → Module.finrank ℂ ↥(B ^ j * E) ≤ Module.finrank ℂ ↥(L ^ j * E * N)) ∧
  ∀ (κ κ' : Type) [Finite κ] [Finite κ'] (s : κ → aux_sym_360 ι) (s' : κ' → aux_sym_360 ι), (aux_sym_251 p s).FG ∧ (aux_sym_251 p s = ⊥ ↔ ∀ k, s k ∈ p) ∧ aux_sym_251 p (fun k : κ × κ' => s k.1 * s' k.2) = aux_sym_251 p s * aux_sym_251 p s' ∧
    ∀ (I : Type) [Fintype I] (μ : I → Type) (t : ∀ i, μ i → aux_sym_360 ι), aux_sym_251 p (fun k : ∀ i, μ i => ∏ i, t i (k i)) = ∏ i, aux_sym_251 p (t i)
def intermediateFieldComplexAevalDef : Prop := ∀ (ι κ κ' Ω : Type) [Finite κ] [Finite κ'] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → aux_sym_360 ι) (b : κ' → aux_sym_360 ι), (∃ k, aeval y (s k) ≠ 0) →
  let K := IntermediateField.adjoin ℂ (aux_sym_10583.aux_sym_138 fun k => aeval y (s k)); let P := ∃ m, Sub (aux_sym_251 (aux_sym_10583.aux_sym_407 ℂ y) b) (aux_sym_251 (aux_sym_10583.aux_sym_407 ℂ y) s ^ (m + 1))
  (P → ∀ x ∈ aux_sym_10583.aux_sym_138 fun k => aeval y (b k), IsAlgebraic K x) ∧ ((∀ k, IsAlgebraic K (aeval y (b k))) → P)
def auxDef_14215 : Prop := auxDef_9379 → intermediateFieldComplexAevalDef → auxDef_10264
def aux_sym_235 {ι : Type} {r : ℕ} (p : Ideal (aux_sym_360 ι)) (q : Fin (r + 1) → aux_sym_360 ι) (δ : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), aux_sym_10583.aux_sym_407 ℂ y = p →
  AlgebraicIndependent ℂ (fun i : Fin r => aeval y (q i.succ) / aeval y (q 0)) ∧ aeval y (q 0) ≠ 0 ∧
    (IntermediateField.adjoin ℂ (aux_sym_10583.aux_sym_138 fun k => aeval y (q k))).relfinrank (IntermediateField.adjoin ℂ (Set.range y)) = δ
def auxDef_6093 : Prop := auxDef_8334 fun ι _ p r => ∀ q : Fin (r + 1) → aux_sym_360 ι, aux_sym_6058 p q → ∃ δ, AuxNs5324 (aux_sym_251 p q) r δ ∧ aux_sym_235 p q δ
def auxDef_13186 : Prop := auxDef_9379 → aux_sym_8611 → auxDef_6093 → auxDef_4962
def polyEvalDef_7 : Prop := auxDef_8334 fun ι _ p r => ∀ (q : Fin (r + 1) → aux_sym_360 ι) δ, 0 < δ → aux_sym_235 p q δ → ∀ g ∉ p, ∃ (w : aux_sym_360 (Fin r)) (χ : Polynomial (aux_sym_360 (Fin r))) (a : ι → Polynomial (aux_sym_360 (Fin r))),
  w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → (χ.map (eval t)).natDegree = δ ∧ (χ.map (eval t)).Separable ∧ (∀ z ∈ aux_sym_304 p q t, eval z g ≠ 0) ∧
    Set.BijOn (fun θ i => (a i).eval₂ (eval t) θ / eval t w) {θ | χ.eval₂ (eval t) θ = 0} (aux_sym_304 p q t)
def measurableMeasureIntegralDef_5 : Prop := ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  (F : X → Set Y) (U : Set X) (δ : ℕ) (ν : Measure X) [IsProbabilityMeasure ν], IsOpen U → ν Uᶜ = 0 → 0 < δ → (∀ t ∈ U, ∃ σ : Fin δ → X → Y, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = F t') → ∃ m : Measure Y, IsProbabilityMeasure m ∧
      (∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ F t).encard ∂ν) ∧ ∀ φ : Y → ℝ, Measurable φ → (∃ c, ∀ y, |φ y| ≤ c) → δ * ∫ y, φ y ∂m = ∫ t, ∑ᶠ y ∈ F t, φ y ∂ν
def auxDef_6409 : Prop := ∀ r (w : aux_sym_360 (Fin r)), w ≠ 0 → volume {t : Fin r → ℂ | eval t w = 0} = 0
def auxDef_13047 : Prop := auxDef_6409 → auxDef_6093 → polyEvalDef_7 → measurableMeasureIntegralDef_5 → AuxNs3165
def aux_sym_4686 : Prop := ∀ (A : aux_sym_6599) ρ (M : Matrix (Fin ρ) (Fin ρ) ℂ), M.det ≠ 0 → let aux_sym_3724 := fun τ : AuxNs120 => ∑ i, Real.log ‖τ ∘ fun j => M i j‖ - Real.log ‖τ M.det‖
  Integrable aux_sym_3724 A.P ∧ (∀ τ, - Real.log ρ.factorial ≤ aux_sym_3724 τ) ∧ ∫ τ, aux_sym_3724 τ ∂A.P ≤ ∑ i, A.h fun j => M i j
def auxDef_3558 : Prop := auxDef_8334 fun ι _ p r => ∀ (A : aux_sym_6599) (κ : Type) [Fintype κ] (s : κ → aux_sym_360 ι), aux_sym_6058 p s → ∃ (c : ℕ) (g : aux_sym_360 ι) (ρ : ℕ → ℕ) (β : ∀ e, Fin (ρ e) → aux_sym_360 ι), g ∉ p ∧
  (∀ e, 0 < ρ e ∧ ρ e ≤ c * (e + 1) ^ r ∧ AuxNs292 (β e) (aux_sym_1908 p) ∧ ∀ y ∈ aux_sym_1908 p, eval y g ≠ 0 → ev s y ≠ 0 ∧ (ev (β e) y ≠ 0 → A.h (ev (β e) y) ≤ (e + c) * A.h (ev s y) + c)) ∧
  ∀ (B : aux_sym_5898 p) (u : ℕ), Sub B (aux_sym_251 p s ^ u) → ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ e : ℕ in atTop, ∀ j : ℕ, (u * j : ℝ) ≤ ε * e →
    (Module.finrank ℂ ↥(B ^ j * aux_sym_251 p (β e)) : ℝ) ≤ (1 + 2 ^ r * ε) * ρ e
def aux_sym_3558 {ρ n n' : ℕ} (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (a : Fin n → Fin 2 → ℂ) (β : Fin n → Fin ρ → ℂ) (β' : Fin n' → Fin ρ → ℂ) (c : Fin n' → Fin 2) : ℂ :=
  (Matrix.of fun i k : Fin ρ × Fin 2 => (e i).elim (fun i => β i k.1 * a i k.2) fun j => if k.2 = c j then β' j k.1 else 0).det
def complexLogSumDef : Prop := ∀ (A : aux_sym_6599) ρ n n' (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') a β β' (b : Fin n' → Fin 2 → ℂ) (Δ : ℂ), Δ ≠ 0 → (∀ j, b j ≠ 0) →
  (∀ c, aux_sym_3558 e a β β' c = Δ * ∏ j, b j (c j)) → ∑ j, A.h (b j) ≤ ∑ i, (A.h (a i) + A.h (β i)) + ∑ j, A.h (β' j) + Real.log (2 * ρ).factorial
def finrankSubmoduleComplexDef_3 : Prop := ∀ (X : Type) ρ (β : X → Fin ρ → ℂ) (l : X → Fin 2 → ℂ) (S S' : Set X), (∀ x, l x 0 ≠ 0) → let V := Submodule.span ℂ (Set.range fun (k : Fin ρ × Fin 2) x => β x k.1 * l x k.2)
  (∀ f ∈ V, (∀ x ∈ S, f x = 0) → f = 0) → (∀ a : Fin ρ → ℂ, (∀ y ∈ S', ∑ k, a k * β y k = 0) → a = 0) →
  ∃ (n n' : ℕ) (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (x : Fin n → X) (y : Fin n' → X) (Δ : ℂ), n = Module.finrank ℂ V ∧ (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ S') ∧ Δ ≠ 0 ∧
    ∀ c, aux_sym_3558 e (fun i => ![l (x i) 1, - l (x i) 0]) (β ∘ x) (β ∘ y) c = Δ * ∏ j, l (y j) (c j)
def auxDef_3662 : Prop := aux_sym_3208 → auxDef_9379 → integrableIntegralMatrixDef → auxDef_3558 → complexLogSumDef → finrankSubmoduleComplexDef_3 → auxDef_3486
def complexNormLogDef_5 : Prop := ∀ (κ : Type) [Fintype κ] ρ (a : Fin ρ → κ → ℂ), (∀ i, a i ≠ 0) → ∃ ζ : κ → ℂ, (∀ k, ‖ζ k‖ = 1) ∧ (∀ i, ∑ k, ζ k * a i k ≠ 0) ∧
  ∑ i, Real.log ‖a i‖ ≤ ∑ i, Real.log ‖∑ k, ζ k * a i k‖ + ρ * Fintype.card κ
def auxDef_2392 : Prop := complexDef_23 → complexNormLogDef_5 → aux_sym_672
def auxDef_8589 : Prop := aux_sym_3208 → auxDef_9379 → integrableIntegralMatrixDef → aux_sym_4686 → auxDef_3558 → aux_sym_672 → measurableIntegralComplexDef_5
def auxDef_7005 : Prop := aux_sym_3208 → integrableIntegralMatrixDef → measurableIntegralComplexDef_5 → auxDef_10406
def measureIntegralComplexDef : Prop := ∀ r (ν : Measure (Fin r → ℂ)) c, aux_sym_6687 ν c → ∃ (T : ℕ → Finset (Fin r → ℂ)) (w : ℕ → (Fin r → ℂ) → NNReal),
  (∀ n, ∀ t ∈ T n, (∀ τ : AuxNs120, τ ∘ t ∈ T n ∧ w n (τ ∘ t) = w n t) ∧ ∀ i, ∃ a : ℤ, t i ^ (n + 1) = 2 ^ a) ∧
  (∀ δ > 0, ∀ᶠ n in atTop, ∑ t ∈ T n, w n t * ∑ i, |Real.log ‖t i‖| ≤ c + δ) ∧ ∀ φ : (Fin r → ℂ) → ℝ, (∃ b, ∀ t, |φ t| ≤ b) → (∀ᵐ t ∂ν, ContinuousAt φ t) →
    Tendsto (fun n => ∑ t ∈ T n, w n t * φ t) atTop (𝓝 (∫ t, φ t ∂ν))
def integralRingHomComplexDef_3 : Prop := auxDef_8334 fun ι _ p r => ∀ (q : Fin (r + 1) → aux_sym_360 ι) δ ν c (m : aux_sym_7172 ι), aux_sym_6058 p q → AuxNs5324 (aux_sym_251 p q) r δ → aux_sym_6687 ν c → (∀ τ, measurableMeasureIntegralDef_7 (mvpolyIdealRingHomDef_16 τ p) (aux_sym_8248 τ q) ν δ (m τ)) →
  ∀ g ∉ p, (∀ τ, m τ (aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p))ᶜ = 0 ∧ m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0) ∧ ∃ (Y : ℕ → Finset (ι → ℂ)) (w : ℕ → (ι → ℂ) → NNReal),
    (∀ n, ∀ y ∈ Y n, y ∈ aux_sym_1908 p ∧ eval y g ≠ 0) ∧ Tendsto (fun n => ∑ y ∈ Y n, (w n y : ℝ)) atTop (𝓝 1) ∧
    (∀ A : aux_sym_6599, ∀ δ > 0, ∀ᶠ n in atTop, ∑ y ∈ Y n, w n y * A.h (ev q y) ≤ c + δ) ∧
    ∀ (ψ : AuxNs790 ι) (τ : AuxNs120), Tendsto (fun n => ∑ y ∈ Y n, w n y * ψ.at τ (τ ∘ y)) atTop (𝓝 (∫ z, ψ.at τ z ∂m τ))
def auxDef_2648 : Prop := auxDef_6409 → aux_sym_3208 → integrableIntegralMatrixDef → ringHomComplexDef_57 → AuxNs3165 → measurableMeasureIntegralDef_5 → measureIntegralComplexDef → integralRingHomComplexDef_3
def auxDef_8268 : Prop := aux_sym_3208 → integralRingHomComplexDef_3 → eventuallyDef_15
end aux_sym_10601.A
