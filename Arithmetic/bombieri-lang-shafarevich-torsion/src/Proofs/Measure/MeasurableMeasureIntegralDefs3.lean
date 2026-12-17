import Proofs.Measure.MeasurableMeasureIntegral16
import Proofs.Measure.MeasurableMeasureIntegrable7

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

structure AuxNs4330 (A : aux_sym_6599) {ι κ : Type} [Fintype κ] (p : Ideal (aux_sym_360 ι)) (d : ℕ) (S : ℕ → κ → aux_sym_360 ι) (η : (ι → ℂ) → ℝ) (g : aux_sym_360 ι) (c : ℝ) : Prop where
  two : 2 ≤ d ∧ g ∉ p
  sub : ∀ l, Sub (aux_sym_251 p (S 0) ^ d ^ l) (aux_sym_251 p (S l)) ∧ aux_sym_251 p (S l) ≤ aux_sym_251 p (S 0) ^ d ^ l
  ht : ∀ x ∈ aux_sym_1908 p, eval x g ≠ 0 → 0 ≤ η x ∧ ∀ l, ev (S l) x ≠ 0 ∧ |A.h (ev (S l) x) - d ^ l * η x| ≤ c
def auxDef_5391 : Prop := ∀ (A : aux_sym_6599) (ι I : Type) [Fintype ι] [Fintype I] d (C : I → aux_sym_10149 d) (s : ∀ i, (C i).κ → aux_sym_360 ι),
  (∀ (τ : AuxNs120) l z k, ev (aux_sym_8248 τ (aux_sym_4751 C s l)) z k = ∏ i, (ev (aux_sym_8248 τ (C i).F))^[l] (ev (aux_sym_8248 τ (s i)) z) (k i)) ∧ ∀ p : Ideal (aux_sym_360 ι), p.IsPrime → aux_sym_7508 p C s →
    let η := fun x => ∑ i, aux_sym_260 A (C i) (ev (s i) x); ∃ g c, AuxNs4330 A p d (aux_sym_4751 C s) η g c ∧ ∀ p' : Ideal (aux_sym_360 ι), p ≤ p' → g ∉ p' → aux_sym_10448 A p' C s = gen p' ⊓ comap η (𝓝 0)
def auxDef_8710 : Prop := aux_sym_3208 → integrableIntegralMatrixDef → aux_decl_241 → auxDef_9379 → auxDef_10264 → auxDef_5391 → auxDef_3486 → auxDef_5734
def auxDef_11946 : Prop := ∀ (κ : Type) [Fintype κ] d (F : κ → aux_sym_360 κ) (K : Set (κ → ℂ)), 2 ≤ d → (∀ k, (F k).IsHomogeneous d) → IsClosed K → (∀ x ∈ K, ev F x ∈ K ∧ (ev F x = 0 → x = 0) ∧ ∀ c : ℂ, c • x ∈ K) →
  ContinuousOn (aux_sym_8744 F d) (K \ {0}) ∧ ∃ c : NNReal, ∀ l, LipschitzOnWith (c ^ l) (fun x => ‖(ev F)^[l] x‖⁻¹ • (ev F)^[l] x) (K ∩ Metric.sphere 0 1) ∧
    ∀ x ∈ K, x ≠ 0 → |Real.log ‖(ev F)^[l] x‖ - d ^ l * aux_sym_8744 F d x| ≤ c ∧ aux_sym_8744 F d (ev F x) = d * aux_sym_8744 F d x ∧ ∀ a : ℂ, a ≠ 0 → aux_sym_8744 F d (a • x) = aux_sym_8744 F d x + Real.log ‖a‖
abbrev aux_sym_8115 (r : ℕ) (κ : Type) (l : ℕ) := Fin (r + 1) → κ → Fin (2 ^ l ^ 2) × Fin (2 ^ l ^ 2)
def auxDef_4654 (P : ∀ (_ : aux_sym_6599) {ι κ : Type} [Fintype ι] [Fintype κ], Ideal (aux_sym_360 ι) → ℕ → ℕ → (ℕ → κ → aux_sym_360 ι) → ((ι → ℂ) → ℝ) → Prop) : Prop :=
  ∀ (A : aux_sym_6599) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (aux_sym_360 ι)) r d (S : ℕ → κ → aux_sym_360 ι) η g c, aux_sym_384 p r → AuxNs4330 A p d S η g c → aux_sym_6058 p (S 0) → P A p r d S η
def auxDef_10362 : Prop := auxDef_4654 fun _ _ _ _ _ p r d S _ => (∀ j, aux_sym_6058 p (S j) ∧ ∀ δ, AuxNs5324 (aux_sym_251 p (S 0)) r δ → AuxNs5324 (aux_sym_251 p (S j)) r (d ^ (j * r) * δ)) ∧
  ∀ B : aux_sym_5898 p, B.FG → ∃ u > 0, ∀ j, Sub (B ^ d ^ j) (aux_sym_251 p (S j) ^ u)
def measurableMvpolyTendstoDef : Prop := (∀ (ι : Type) [Fintype ι] u, ∃ (f : Fin 2 → aux_sym_360 ι) (c : AuxNs120 → Fin 2), Measurable c ∧ (∀ k, (f k).totalDegree ≤ 1) ∧
    ∀ (b : ℕ) (t : NNRat) τ, AuxNs790.at ⟨1, ![f (c τ)], ![b + 1], t⟩ τ = aux_sym_117 u b t) ∧ (∀ S T, AuxNs282 S → AuxNs282 T → AuxNs282 (S ∪ T)) ∧ (∀ S T, S ⊆ T → AuxNs282 T → AuxNs282 S) ∧
  ∀ (a : ℕ → ℝ) c, (∀ n, a n ∈ Set.Icc 0 c) → (∀ δ > 0, AuxNs282 {n | δ < a n}) → Tendsto (aux_sym_181 · a) atTop (𝓝 0)
def idealComplexNormDef_2 : Prop := (∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (aux_sym_360 ι)) (s : κ → aux_sym_360 ι) (q : κ' → aux_sym_360 ι) n (τ : AuxNs120), aux_sym_251 p s ^ (n + 1) ≤ aux_sym_251 p q * aux_sym_251 p s ^ n →
    ∃ c : ℝ, ∀ z ∈ aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p), ‖ev (aux_sym_8248 τ s) z‖ ≤ c * ‖ev (aux_sym_8248 τ q) z‖) ∧ ∀ (X I : Type) [MetricSpace X] [Fintype I] (μ : I → Type) [∀ i, Fintype (μ i)] (D : Set X)
  (γ : ∀ i, X → μ i → ℂ) (L : NNReal), let Γ := fun x (k : ∀ i, μ i) => ∏ i, γ i x (k i)
    (∀ x, ‖Γ x‖ = ∏ i, ‖γ i x‖) ∧ ((∀ i, LipschitzOnWith L (fun x => ‖γ i x‖⁻¹ • γ i x) D) → LipschitzOnWith (Fintype.card I * L) (fun x => ‖Γ x‖⁻¹ • Γ x) D)
def measureComplexNhdsDef_2 : Prop := auxDef_4654 fun A ι κ _ _ p r d S η => ∀ δ (ν : Measure (Fin r → ℂ)) c, (gen p ⊓ comap η (𝓝 0)).NeBot → AuxNs5324 (aux_sym_251 p (S 0)) r δ → aux_sym_6687 ν c → ∃ b : ℝ, ∀ l (a : aux_sym_8115 r κ l),
  ∃ (ζ : Fin (r + 1) → κ → ℂ) (m : aux_sym_7172 ι), let q := fun i => ∑ k, (8 * Fintype.card κ * (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) + ζ i k) • S l k
    (∀ i k, IsOfFinOrder (ζ i k)) ∧ aux_sym_6058 p q ∧ (∃ n, aux_sym_251 p (S l) ^ (n + 1) ≤ aux_sym_251 p q * aux_sym_251 p (S l) ^ n) ∧ (∀ τ, measurableMeasureIntegralDef_7 (mvpolyIdealRingHomDef_16 τ p) (aux_sym_8248 τ q) ν (d ^ (l * r) * δ) (m τ) ∧
      ∀ g ∉ mvpolyIdealRingHomDef_16 τ p, m τ {z | eval z g = 0} = 0) ∧
      ∀ j ≤ l, aux_sym_5257 A p (S j) (b + b * l ^ 2 * d ^ j / d ^ l) m
def aux_sym_4396 {ι : Type} (m : ℕ → Measure (ι → ℂ)) (μ : Measure (ι → ℂ)) : Prop := ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))
def measurableMeasureIntegralDef : Prop := ∀ (ι : Type) [Fintype ι] (m : ℕ → Measure (ι → ℂ)) μ (φ : (ι → ℂ) → ℝ) (Z : Set (ι → ℂ)), (∀ l, IsProbabilityMeasure (m l)) → IsProbabilityMeasure μ → aux_sym_4396 m μ → IsClosed Z →
  ((∀ l, m l Zᶜ = 0) → μ Zᶜ = 0) ∧ (μ Z = 0 → Measurable φ → (∃ c, ∀ z, |φ z| ≤ c) → ContinuousOn φ Zᶜ → Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ)))
def integralLogSqrtDef_2 : Prop := auxDef_4654 fun A ι _ _ _ p _ d S _ => (∀ ψ : AuxNs790 ι, ∃ c : ℝ, ∀ j η m m', aux_sym_5257 A p (S j) η m → aux_sym_5257 A p (S j) η m' →
    ∫ τ, |∫ z, ψ.at τ z ∂m τ - ∫ z, ψ.at τ z ∂m' τ| ∂A.P ≤ c * Real.sqrt (η / d ^ j)) ∧
  ∀ f : aux_sym_360 ι, ∃ c : ℝ, ∀ η m (b : ℕ), aux_sym_5257 A p (S 0) η m → (∫ τ, ∫ z, AuxNs790.at ⟨1, ![f], ![b + 1], 1⟩ τ z ∂m τ ∂A.P) * Real.log (b + 1) ≤ c * (η + 1)
def measurableMeasureIntegralDef_6 : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ → Type) [∀ l, Fintype (B l)] (a₀ : ∀ l, B l)
  (m : ∀ l, B l → Ω → Measure (ι → ℂ)) (ε : ℕ → ℝ), Summable ε → (∀ l a ω, IsProbabilityMeasure (m l a ω)) → let I := fun l a u b t ω => ∫ z, aux_sym_117 u b t z ∂m l a ω
  (∀ u b t, ∃ c : ℝ, ∀ l a, AEMeasurable (I l a u b t) P ∧ ∀ a', ∫ ω, |I l a u b t ω - I (l + 1) a' u b t ω| ∂P ≤ c * ε l) →
  (∀ u, ∃ c : ℝ, ∀ l a b, (∫ ω, I l a u b 1 ω ∂P) * Real.log (b + 1) ≤ c) → ∀ᵐ ω ∂P, ∃ μ, IsProbabilityMeasure μ ∧ aux_sym_4396 (fun l => m l (a₀ l) ω) μ ∧
    ∀ G : ∀ l, Set (B l), (∀ᶠ l in atTop, Fintype.card (B l) ≤ 2 * (G l).ncard) → ∃ a : ∀ l, B l, (∀ᶠ l in atTop, a l ∈ G l) ∧ aux_sym_4396 (fun l => m l (a l) ω) μ
def evalDef_25 : Prop := auxDef_8334 fun ι _ p _ => ∀ (A : aux_sym_6599) (κ : Type) [Fintype κ] (s : κ → aux_sym_360 ι) η (m : ℕ → aux_sym_7172 ι) (μ : aux_sym_7172 ι), aux_sym_6058 p s → (∀ l, aux_sym_5257 A p s η (m l)) →
  (∀ᵐ τ ∂A.P, IsProbabilityMeasure (μ τ) ∧ aux_sym_4396 (m · τ) (μ τ) ∧ ∀ g ∉ mvpolyIdealRingHomDef_16 τ p, m 0 τ {z | eval z g = 0} = 0) →
    aux_sym_5257 A p s η μ ∧ ∀ᵐ τ ∂A.P, ∀ g ∉ mvpolyIdealRingHomDef_16 τ p, μ τ {z | eval z g = 0} = 0
def measurableEvalDef : Prop := auxDef_4654 fun A ι _ _ _ p _ _ S η => ∀ c μ, (∀ j, aux_sym_5257 A p (S j) c μ) → ∀ (ψ : AuxNs790 ι), ∀ δ > 0, ∃ (ρ : ℕ) (β : Fin ρ → aux_sym_360 ι) (g : aux_sym_360 ι), g ∉ p ∧ AuxNs292 β (aux_sym_1908 p) ∧
  ∃ ε > 0, ∀ χ, Measurable χ → (∀ τ, |χ τ| ≤ 1) → ∀ T, AuxNs292 β T → (∀ x ∈ T, x ∈ aux_sym_1908 p ∧ eval x g ≠ 0 ∧ η x < ε) → ∃ x ∈ T, aux_sym_10411 A μ χ ψ x ≤ δ
def complexEventuallyFilterDef_3 : Prop := auxDef_927 → ∀ r (κ : Type) [Fintype κ] d (D : Set (Fin r → ℂ)) (γ : ℕ → (Fin r → ℂ) → κ → ℂ) (u : (Fin r → ℂ) → ℝ) (c : NNReal) (i : ℂ), 2 ≤ d → IsCompact D → i ^ 2 = -1 →
  (∀ l, LipschitzOnWith (c ^ (l + 1)) (fun z => ‖γ l z‖⁻¹ • γ l z) D ∧ ∀ z ∈ D, γ l z ≠ 0 ∧ |Real.log ‖γ l z‖ - (d : ℕ) ^ l * u z| ≤ c) →
  ∃ G : ∀ l, Set (aux_sym_8115 r κ l), (∀ᶠ l in atTop, Fintype.card (aux_sym_8115 r κ l) ≤ 2 * (G l).ncard) ∧ ∀ (a : ∀ l, aux_sym_8115 r κ l) (ζ : ℕ → Fin (r + 1) → κ → ℂ), (∀ᶠ l in atTop, a l ∈ G l) → (∀ l j k, ‖ζ l j k‖ = 1) →
    TendstoUniformlyOn (fun l z => Real.log ‖fun j => ∑ k, (8 * Fintype.card κ * (((a l j k).1 : ℕ) + ((a l j k).2 : ℕ) * i) + ζ l j k) * γ l z k‖ / d ^ l) u atTop D
def auxDef_12918 : Prop := aux_sym_3208 → auxDef_9379 → auxDef_10362 → measurableMvpolyTendstoDef → idealComplexNormDef_2 → ringHomComplexDef_57 → auxDef_927 → auxDef_5391 → auxDef_11946 → measureComplexNhdsDef_2 → integralLogSqrtDef_2 → measurableMeasureIntegralDef_6 → evalDef_25 → measurableEvalDef → complexEventuallyFilterDef_3 → aux_sym_9311
def auxDef_9937 : Prop := aux_sym_3208 → measurableMvpolyTendstoDef → complexDef_571 → auxDef_2013
def auxDef_6300 : Prop := aux_sym_3208 → integrableIntegralMatrixDef → auxDef_12972
def auxDef_11479 : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ → Ω → Measure (ι → ℂ)) (μ : Ω → Measure (ι → ℂ)) (S : Set ℕ)
  (D : ℕ → Ω → ℝ≥0∞) (B : ℝ), (∀ n ω, IsProbabilityMeasure (m n ω)) → (∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) → AuxNs282 Sᶜ → (∀ n, AEMeasurable (D n) P ∧ ∫⁻ ω, D n ω ∂P ≤ .ofReal B) →
  (∀ u b t, let e := fun n ω => |∫ z, aux_sym_117 u b t z ∂m n ω - ∫ z, aux_sym_117 u b t z ∂μ ω|; (∀ n ∈ S, AEMeasurable (e n) P) ∧ ∀ δ > 0, AuxNs282 {n ∈ S | δ < ∫ ω, e n ω ∂P}) →
  ∀ᵐ ω ∂P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, aux_sym_181 (N j) (fun n => (D n ω).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => aux_sym_181 (N j) fun n => |∫ z, φ z ∂m n ω - ∫ z, φ z ∂μ ω|) atTop (𝓝 0)
def auxDef_2633 : Prop := aux_sym_3208 → measurableMvpolyTendstoDef → integrableIntegralMatrixDef → aux_sym_6091 → auxDef_9379 → auxDef_5391 → auxDef_2013 → measurableEvalDef → auxDef_12972 → auxDef_11479 → auxDef_13518

def auxDef_1665 (P : ∀ (_ : aux_sym_6599) {I Ω : Type} [Fintype I] [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → aux_sym_10149 d), (∀ i, (C i).κ → Ω) → Prop) : Prop :=
  ∀ (A : aux_sym_6599) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → aux_sym_10149 d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d → (∀ i, y i ≠ 0 ∧ (C i).J ≤ aux_sym_10583.aux_sym_407 ℂ (y i)) → P A C y
def auxDef_5028 : Prop := auxDef_1665 fun A _ Ω _ _ _ _ C y => ∀ (ι : Type) [Fintype ι] (x : ι → Ω) (s : ∀ i, (C i).κ → aux_sym_360 ι) (c : _ → Ω), (∀ i, c i ≠ 0 ∧ (fun k => aeval x (s i k)) = c i • y i) →
  aux_sym_7508 (aux_sym_10583.aux_sym_407 ℂ x) C s ∧ ((aux_sym_10448 A (aux_sym_10583.aux_sym_407 ℂ x) C s).NeBot ↔ aux_sym_270 A C y)
def auxDef_691 : Prop := auxDef_8334 fun ι _ p _ => ∀ A : aux_sym_6599, ∃ c, ∃ᶠ x in gen p, A.h (ev (aux_sym_3151 ι) x) ≤ c
def auxDef_595 : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (y : κ → Ω),
  aux_sym_10583.aux_sym_79 ℂ (Set.range x ∪ Set.range y) = aux_sym_10583.aux_sym_79 ℂ (Set.range x) + aux_sym_10583.aux_sym_79 ℂ (Set.range y) → ∀ (S : Set (ι → ℂ)) (T : Set (κ → ℂ)), (∃ᶠ a in gen (aux_sym_10583.aux_sym_407 ℂ x), a ∈ S) → (∃ᶠ b in gen (aux_sym_10583.aux_sym_407 ℂ y), b ∈ T) →
    ∃ᶠ z in gen (aux_sym_10583.aux_sym_407 ℂ (Sum.elim x y)), z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T
def auxDef_8792 : Prop := aux_sym_3208 → integrableIntegralMatrixDef → aux_sym_6091 → aux_decl_241 → AuxNs3028 → auxDef_10264 → intermediateFieldComplexAevalDef → auxDef_9379 → auxDef_5734 → auxDef_5028 → auxDef_691 → auxDef_595 → algHomComplexAevalDef
end aux_sym_10601.A
