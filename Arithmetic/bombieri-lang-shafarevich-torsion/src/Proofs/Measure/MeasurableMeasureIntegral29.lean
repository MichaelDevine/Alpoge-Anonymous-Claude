import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.K
open MeasureTheory Filter Topology Metric Set
open scoped ComplexOrder ContDiff NNReal ENNReal
open Function (Injective Bijective update)

section aux_sym_4681
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def aux_sym_310 (u : (κ → ℂ) → ℂ) (a : κ) (z : κ → ℂ) : ℂ :=
  (fderiv ℝ u z (Pi.single a 1) - Complex.I * fderiv ℝ u z (Pi.single a Complex.I)) / 2
def aux_sym_5807 (u : (κ → ℂ) → ℝ) (z : κ → ℂ) : Matrix κ κ ℂ := fun a b => aux_sym_310 (fun y => star (aux_sym_310 (fun x => (u x : ℂ)) b y)) a z
def aux_sym_4646 (H : κ → Matrix κ κ ℂ) : ℝ := (2 / Real.pi) ^ Fintype.card κ *
  (∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, H i (σ i) (τ i)).re
def aux_decl_192 (u : κ → (κ → ℂ) → ℝ) (z : κ → ℂ) : ℝ := aux_sym_4646 fun i => aux_sym_5807 (u i) z
def AuxNs2056 (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ContDiffOn ℝ ∞ u U ∧ ∀ z ∈ U, (aux_sym_5807 u z).PosSemidef
def aux_sym_1633 (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) (w : ℕ → (κ → ℂ) → ℝ) : Prop := (∀ l, AuxNs2056 U (w l)) ∧ TendstoLocallyUniformlyOn w u atTop U
def auxDef_52 (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ∃ w, aux_sym_1633 U u w
def aux_sym_6296 (U : Set (κ → ℂ)) (h : (κ → ℂ) → ℝ) : Prop := AuxNs2056 U h ∧ AuxNs2056 U (-h)
def AuxNs147 {X : Type} [TopologicalSpace X] (U : Set X) (χ : X → ℝ) : Prop := Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U
def aux_sym_644 {X : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (m : Measure X) : Prop :=
  m Uᶜ = 0 ∧ ∀ K ⊆ U, IsCompact K → m K < ⊤
def measureIntegralTendstoDef {X I : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (F : Filter I) (m : I → Measure X) (m' : Measure X) : Prop :=
  ∀ χ, AuxNs147 U χ → Tendsto (fun i => ∫ z, χ z ∂m i) F (𝓝 (∫ z, χ z ∂m'))
def measureIntegralComplexDef_3 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)) : Prop := aux_sym_644 U m ∧
  ∀ w : κ → ℕ → (κ → ℂ) → ℝ, (∀ i, aux_sym_1633 U (u i) (w i)) → ∀ χ, AuxNs147 U χ →
    Tendsto (fun l => ∫ z, χ z * aux_decl_192 (w · l) z) atTop (𝓝 (∫ z, χ z ∂m))
def aux_sym_9440 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Measure (κ → ℂ) := Classical.epsilon (measureIntegralComplexDef_3 U u)
def AuxNs149 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Prop := IsOpen U ∧ ∀ i, auxDef_52 U (u i)
def aux_sym_273 {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2
def aux_decl_292 {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (aux_sym_273 z) / 2
def aux_sym_98 {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (1 + aux_sym_273 z) / 2
def AuxNs677 {ι : Type} [Fintype ι] (D : Set (κ → ℂ)) (γ : (κ → ℂ) → ι → ℂ) (M : Set (ι → ℂ)) : Prop :=
  IsOpen D ∧ AnalyticOnNhd ℂ γ D ∧ MapsTo γ D M
def aux_sym_332 {ι : Type} [Fintype ι] (γ : (κ → ℂ) → ι → ℂ) (z : κ → ℂ) : ℕ := Module.finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap)
end aux_sym_4681
def AuxNs366 (P : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Prop) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ], P κ

def auxDef_1415 : Prop := AuxNs366 fun κ _ _ => ∀ H : κ → Matrix κ κ ℂ, (∀ σ : Equiv.Perm κ, aux_sym_4646 (H ∘ σ) = aux_sym_4646 H) ∧ ((∀ i, (H i).PosSemidef) → 0 ≤ aux_sym_4646 H) ∧
  (∀ A : Matrix κ κ ℂ, aux_sym_4646 (fun i => A * H i * A.conjTranspose) = ‖A.det‖ ^ 2 * aux_sym_4646 H) ∧
  (∀ i A (c : ℝ), aux_sym_4646 (update H i (H i + (c : ℂ) • A)) = aux_sym_4646 H + c * aux_sym_4646 (update H i A)) ∧
  ∀ (s : Finset κ) (W : Submodule ℂ (κ → ℂ)), (∀ i, (H i).PosSemidef) → (∀ i ∈ s, ∀ v ∈ W, Matrix.vecMul v (H i) = 0) →
    (Fintype.card κ < Module.finrank ℂ W + s.card → aux_sym_4646 H = 0) ∧ ((∀ i ∉ s, (H i).PosDef) → (∀ i ∈ s, ∀ v, Matrix.vecMul v (H i) = 0 → v ∈ W) →
      Module.finrank ℂ W + s.card ≤ Fintype.card κ → 0 < aux_sym_4646 H)
def auxDef_1889 : Prop := AuxNs366 fun κ _ _ => AuxNs366 fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ u, IsOpen U → AuxNs677 D γ U →
  (ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ (u ∘ γ) D ∧ ∀ z ∈ D, ∀ A : Matrix κ ι ℂ, (∀ a i, A a i = fderiv ℂ γ z (Pi.single a 1) i) →
    aux_sym_5807 (u ∘ γ) z = A * aux_sym_5807 u (γ z) * A.conjTranspose) ∧ (AuxNs2056 U u → AuxNs2056 D (u ∘ γ)) ∧ (auxDef_52 U u → auxDef_52 D (u ∘ γ))
def matrixComplexNormDef_3 : Prop := AuxNs366 fun κ _ _ => (∀ z : κ → ℂ, aux_sym_5807 aux_sym_273 z = 1 ∧ (aux_sym_5807 aux_sym_98 z).PosDef) ∧ AuxNs2056 {z : κ → ℂ | z ≠ 0} aux_decl_292 ∧ AuxNs2056 (univ : Set (κ → ℂ)) (aux_sym_273 - aux_sym_98) ∧
  (∀ z : κ → ℂ, z ≠ 0 → ∀ v, Matrix.vecMul v (aux_sym_5807 aux_decl_292 z) = 0 ↔ v ∈ ℂ ∙ z) ∧ ∀ U : Set (κ → ℂ), IsOpen U →
  (∀ p : (κ → ℂ) → ℂ, AnalyticOnNhd ℂ p U → aux_sym_6296 U (fun z => (p z).re) ∧ ((∀ z ∈ U, p z ≠ 0) → aux_sym_6296 U fun z => Real.log ‖p z‖)) ∧
  ∀ u v, AuxNs2056 U u → AuxNs2056 U v → (∀ c ≥ (0 : ℝ), AuxNs2056 U (u + c • v)) ∧ ∀ ε > (0 : ℝ), AuxNs2056 U fun z => ε * Real.log (Real.exp (u z / ε) + Real.exp (v z / ε))
def auxDef_9282 : Prop := AuxNs366 fun κ _ _ => ∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : κ ⊕ κ → Derivation ℂ A A) (J : Ideal A) (φ : A →+ ℂ),
  (∀ c c' x, D c (D c' x) = D c' (D c x)) → (∀ c, ∀ x ∈ J, D c x ∈ J ∧ φ (D c x) = 0) →
    let aux_sym_4537 := fun u : κ → A => ∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ j, D (.inl (σ j)) (D (.inr (τ j)) (u j))
    ∀ a ∈ J, ∀ u i, φ (a * aux_sym_4537 u) = φ (u i * aux_sym_4537 (update u i a))
def integralComplexDef : Prop := AuxNs366 fun κ _ _ => ∀ (U : Set (κ → ℂ)) a (u : κ → (κ → ℂ) → ℝ) i, IsOpen U → AuxNs147 U a → ContDiff ℝ ∞ a →
  (∀ j, ContDiffOn ℝ ∞ (u j) U) → ∫ z, a z * aux_decl_192 u z = ∫ z, u i z * aux_decl_192 (update u i a) z
def integralComplexCompactDef : Prop := AuxNs366 fun κ _ _ => ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧ K ⊆ interior K' ∧
  ∀ (u : κ → (κ → ℂ) → ℝ) (M : κ → ℝ), (∀ i, AuxNs2056 (interior K') (u i) ∧ ∀ z ∈ interior K', |u i z| ≤ M i) → ∫ z in K, aux_decl_192 u z ≤ C * ∏ i, M i
def auxDef_37 : Prop := AuxNs366 fun κ _ _ => ∀ (U : Set (κ → ℂ)) χ, IsOpen U → AuxNs147 U χ → ContDiff ℝ ∞ χ → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧
  tsupport χ ⊆ interior K' ∧ ∀ (u u' : κ → (κ → ℂ) → ℝ) (M δ : ℝ), 0 ≤ M → 0 ≤ δ → (∀ i, AuxNs2056 (interior K') (u i) ∧ AuxNs2056 (interior K') (u' i) ∧
    ∀ z ∈ interior K', |u i z| ≤ M ∧ |u' i z| ≤ M ∧ (¬ (χ =ᶠ[𝓝 z] fun _ => χ z) → |u i z - u' i z| ≤ δ)) →
      |(∫ z, χ z * aux_decl_192 u z) - ∫ z, χ z * aux_decl_192 u' z| ≤ C * δ * (1 + M) ^ Fintype.card κ
def aux_sym_2533 : Prop := AuxNs366 fun κ _ _ => ∀ U : Set (κ → ℂ), IsOpen U → (∀ m m', aux_sym_644 U m → aux_sym_644 U m' →
    (∀ χ, AuxNs147 U χ → ContDiff ℝ ∞ χ → 0 ≤ χ → ∫ z, χ z ∂m ≤ ∫ z, χ z ∂m') → m ≤ m') ∧
  ∀ m : ℕ → Measure (κ → ℂ), (∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ l in atTop, m l K ≤ C) →
    ((∀ χ, AuxNs147 U χ → ContDiff ℝ ∞ χ → CauchySeq fun l => ∫ z, χ z ∂m l) → ∃ m', aux_sym_644 U m' ∧ measureIntegralTendstoDef U atTop m m') ∧
    ∀ m', aux_sym_644 U m' → measureIntegralTendstoDef U atTop m m' → (∀ O ⊆ U, IsOpen O → m' O ≤ liminf (m · O) atTop) ∧ ∀ K ⊆ U, IsCompact K → limsup (m · K) atTop ≤ m' K
def aux_sym_10643 : Prop := AuxNs366 fun κ _ _ => ∀ (U : Set (κ → ℂ)) u, AuxNs149 U u → measureIntegralComplexDef_3 U u (aux_sym_9440 U u) ∧ (∀ m, measureIntegralComplexDef_3 U u m → m = aux_sym_9440 U u) ∧
  (∀ V u', IsOpen V → V ⊆ U → (∀ i, aux_sym_6296 V (u' i - u i)) → AuxNs149 V u' ∧ aux_sym_9440 V u' = (aux_sym_9440 U u).restrict V) ∧
  (∀ σ : Equiv.Perm κ, aux_sym_9440 U (u ∘ σ) = aux_sym_9440 U u) ∧ ((∀ i, AuxNs2056 U (u i)) → aux_sym_9440 U u = (volume.restrict U).withDensity fun z => .ofReal (aux_decl_192 u z)) ∧
  ∀ i v (c c' : ℝ≥0), auxDef_52 U v → aux_sym_9440 U (update u i ((c : ℝ) • u i + (c' : ℝ) • v)) = c • aux_sym_9440 U u + c' • aux_sym_9440 U (update u i v)
def complexEventuallyFilterDef_2 : Prop := AuxNs366 fun κ _ _ => (∀ (U : ℕ → Set (κ → ℂ)) (u : ℕ → κ → (κ → ℂ) → ℝ) U' u', (∀ l, AuxNs149 (U l) (u l)) → AuxNs149 U' u' → (∀ K ⊆ U', IsCompact K → (∀ᶠ l in atTop, K ⊆ U l) ∧
    ∀ i, TendstoUniformlyOn (u · i) (u' i) atTop K) → measureIntegralTendstoDef U' atTop (fun l => aux_sym_9440 (U l) (u l)) (aux_sym_9440 U' u')) ∧
  ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ u (M : κ → ℝ), AuxNs149 U u → (∀ i, ∀ z ∈ U, |u i z| ≤ M i) → (aux_sym_9440 U u).real K ≤ C * ∏ i, M i
def auxDef_1957 : Prop := AuxNs366 fun κ _ _ => AuxNs366 fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ, IsOpen U → AuxNs677 D γ U →
  (∀ (e : κ ≃ ι) u, AuxNs149 U u → InjOn γ D → (∀ z ∈ D, Injective (fderiv ℂ γ z)) → ∀ A ⊆ D, MeasurableSet A → aux_sym_9440 D (fun i => u (e i) ∘ γ) A = aux_sym_9440 U u (γ '' A)) ∧
  ∀ (s : Finset κ) u, AuxNs149 D u → (∀ z ∈ D, aux_sym_332 γ z < s.card) → (∀ i ∈ s, ∃ v, auxDef_52 U v ∧ u i = v ∘ γ) → aux_sym_9440 D u = 0
def auxDef_9892 : Prop := AuxNs366 fun κ _ _ => ∀ (U : Set (κ → ℂ)) u (p : (κ → ℂ) → ℂ), AuxNs149 U u → AnalyticOnNhd ℂ p U → (∀ z ∈ U, ∃ᶠ y in 𝓝 z, p y ≠ 0) →
  aux_sym_9440 U u {z | p z = 0} = 0
def matrixComplexDef_172 : Prop := AuxNs366 fun κ _ _ => AuxNs366 fun ι _ _ => ∀ (H : κ → Matrix κ κ ℂ) (G : ι → Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ), (∀ a, (H a).IsHermitian) →
  aux_sym_4646 (Sum.elim (fun a => Matrix.fromBlocks (H a) 0 0 0) G) = aux_sym_4646 H * aux_sym_4646 fun i => (G i).toBlocks₂₂
def complexDef_172 : Prop := AuxNs366 fun κ _ _ => AuxNs366 fun ι _ _ => ∀ (U : Set (κ → ℂ)) (D : Set (κ ⊕ ι → ℂ)) v (u : ι → (κ ⊕ ι → ℂ) → ℝ), AuxNs149 U v → IsOpen D →
  MapsTo (· ∘ Sum.inl) D U → (∀ i, auxDef_52 D (u i)) → ∀ g : (κ ⊕ ι → ℂ) → ℝ≥0∞, Measurable g →
    ∫⁻ z, g z ∂aux_sym_9440 D (Sum.elim (fun a z => v a (z ∘ Sum.inl)) u) =
      ∫⁻ y, ∫⁻ x, g (Sum.elim y x) ∂aux_sym_9440 {x | Sum.elim y x ∈ D} (fun i x => u i (Sum.elim y x)) ∂aux_sym_9440 U v
def aux_sym_605 : Prop := AuxNs366 fun κ _ _ => (∃ c > (0 : ℝ), ∀ z : κ → ℂ, aux_decl_192 (fun _ => aux_sym_98) z = c / (1 + aux_sym_273 z) ^ (Fintype.card κ + 1) ∧
    aux_decl_192 (fun i z => ‖z i‖ ^ 2) z = (2 / Real.pi) ^ Fintype.card κ) ∧
  IsProbabilityMeasure (aux_sym_9440 (univ : Set (κ → ℂ)) fun _ => aux_sym_98) ∧ ∫⁻ z, .ofReal (∑ i, |Real.log ‖z i‖|) ∂aux_sym_9440 (univ : Set (κ → ℂ)) (fun _ => aux_sym_98) ≠ ⊤
def measureComplexNnrealDef : Prop := AuxNs366 fun κ _ _ => AuxNs366 fun ι _ _ => ∀ c : (ι → ℕ) → ℝ≥0, ∀ φ : κ → ι, ∃ c' : ℝ≥0, ∀ (U : Set (κ → ℂ)) (v : ι → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)),
  IsOpen U → (∀ j, auxDef_52 U (v j)) → (∀ s : ι → ℕ, aux_sym_9440 U (fun _ => ∑ j, ((s j + 1 : ℕ) : ℝ) • v j) = c s • m) → aux_sym_9440 U (v ∘ φ) = c' • m

end aux_sym_10601.K
