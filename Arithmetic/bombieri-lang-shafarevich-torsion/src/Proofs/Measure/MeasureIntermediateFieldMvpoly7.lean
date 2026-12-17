import Proofs.Measure.MeasureMvpolyFinrank3
import Proofs.Measure.MeasurableMeasureIntegralDefs3
import Proofs.Measure.MeasurableMeasureIntegral12

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.T
open MvPolynomial MeasureTheory Filter Topology Classical AuxNs5946 aux_sym_10601.A IntermediateField
open aux_sym_10583 (aux_sym_407 aux_sym_79 aux_sym_138)
open Complex (exp I)
open Module (finrank)
open scoped ComplexOrder

def aux_sym_7685 : Prop := ∀ A : aux_sym_6599, (∀ a : ℂ, a ≠ 0 → (A.h ![1, a] = 0 ↔ IsOfFinOrder a)) ∧ (∀ (J : Type) [Fintype J] (μ : J → Type) [∀ i, Fintype (μ i)] (x : ∀ i, μ i → ℂ),
    (∀ i, x i ≠ 0) → A.h (fun k : ∀ i, μ i => ∏ i, x i (k i)) = ∑ i, A.h (x i)) ∧
  (∀ (κ : Type) [Fintype κ] (x ζ : κ → ℂ), (∀ k, IsOfFinOrder (ζ k)) → A.h (ζ * x) = A.h x) ∧ ∀ d (C : aux_sym_10149 d), 2 ≤ d → ∀ x ∈ aux_sym_1908 C.J, x ≠ 0 →
    Tendsto (fun l => A.h ((ev C.F)^[l] x) / d ^ l) atTop (𝓝 (aux_sym_260 A C x)) ∧ 0 ≤ aux_sym_260 A C x ∧ aux_sym_260 A C (ev C.F x) = d * aux_sym_260 A C x ∧ ∀ c : ℂ, c ≠ 0 → aux_sym_260 A C (c • x) = aux_sym_260 A C x
def complexDef_568 : Prop := ∀ (A : AuxStruct122) (κ : Type) [Fintype κ] (a : κ → ℂ) (p : ℕ), p.Prime → ∑ k, a k = 0 → ∑ k, a k ^ p ≠ 0 →
  Real.log p ≤ Real.log (Fintype.card κ) + p * A.h a
def auxDef_12860 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (aux_sym_360 ι)) N (t : Fin N → aux_sym_360 ι) (Q : ℕ), p.IsPrime → (∀ i, t i ∉ p) → (∀ j, ¬ AuxNs292 (t ^ (1 + Q * j)) (aux_sym_1908 p)) →
  ∃ i i', i ≠ i' ∧ ∃ c : ℂ, t i ^ Q - C c * t i' ^ Q ∈ p
def aux_sym_556 : Prop := ∀ (A : aux_sym_6599) (ι : Type) [Fintype ι] (p : Ideal (aux_sym_360 ι)) N (t : Fin N → aux_sym_360 ι), p.IsPrime → (∀ i, t i ∉ p) → ¬ AuxNs292 t (aux_sym_1908 p) →
  (∀ ε > 0, ∃ᶠ x in gen p, A.h (ev t x) < ε) → ∃ i i', i ≠ i' ∧ ∃ n > 0, t i ^ n - t i' ^ n ∈ p
def auxDef_8005 : Prop := aux_sym_3208 → integrableIntegralMatrixDef → aux_sym_7685 → complexDef_568 → auxDef_12860 → aux_sym_556
def complexFrequentlyAevalDef : Prop := ∀ (A : aux_sym_6599) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → aux_sym_360 ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (aux_sym_407 ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ¬ AlgebraicIndependent ℂ (fun k => aeval y (a k) / aeval y (b k)) → ∃ n : κ → ℤ, n ≠ 0 ∧ ∏ k, (aeval y (a k) / aeval y (b k)) ^ n k = 1
def auxDef_2188 : Prop := aux_sym_3208 → integrableIntegralMatrixDef → aux_sym_7685 → aux_sym_556 → complexFrequentlyAevalDef
def auxDef_12175 : Prop := complexFrequentlyAevalDef → finrankSubmoduleComplexDef_2

def auxDef_144 : Prop := (∀ (ι : Type) [Fintype ι], (∀ p : Ideal (aux_sym_360 ι), p.IsPrime → (∃ r, aux_sym_384 p r) ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), aux_sym_407 ℂ y = p ∧ adjoin ℂ (Set.range y) = ⊤) ∧
    (∀ (p q : Ideal (aux_sym_360 ι)) r r', aux_sym_384 p r → aux_sym_384 q r' → p ≤ q → r ≤ r' → p = q) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (r : ℕ), aux_sym_384 (aux_sym_407 ℂ y) r ↔ aux_sym_79 ℂ (Set.range y) = r) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (S T : Set Ω), (aux_sym_9507 S T → aux_sym_79 ℂ T ≤ aux_sym_79 ℂ S) ∧ aux_sym_79 ℂ (S ∪ T) ≤ aux_sym_79 ℂ S + aux_sym_79 ℂ T ∧ (∀ U, aux_sym_9507 S T → aux_sym_9507 (S ∪ T) U → aux_sym_9507 S U) ∧
    ∀ (ι : Type) [Fintype ι] (y : ι → Ω), (AlgebraicIndependent (adjoin ℂ S) y → aux_sym_79 ℂ (S ∪ Set.range y) = aux_sym_79 ℂ S + Fintype.card ι) ∧
      ∃ J : Finset ι, AlgebraicIndependent (adjoin ℂ S) (fun j : J => y j) ∧ aux_sym_9507 (S ∪ y '' J) (Set.range y)
def auxDef_3965 : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → aux_sym_360 ι) (f g : aux_sym_360 ι), aeval y g ≠ 0 → ∀ U ∈ gen (aux_sym_407 ℂ y),
  (∀ a, ((fun x => eval x f / eval x g) '' {x ∈ U | ev s x = a}).Finite) → aux_sym_9507 (Set.range fun k => aeval y (s k)) {aeval y f / aeval y g}
def auxDef_3731 : Prop := ∀ (A : aux_sym_6599) (ι κ : Type) [Fintype ι] [Fintype κ] (J : Ideal (aux_sym_360 ι)) (s : κ → aux_sym_360 ι) o, s o = 1 → (∀ a, {x ∈ aux_sym_1908 J | ev s x = a}.Finite) →
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ aux_sym_1908 J, A.h (ev (aux_sym_3151 ι) x) ≤ c * A.h (ev s x) + c
def auxDef_11270 : Prop := aux_sym_3208 → integrableIntegralMatrixDef → aux_sym_6091 → auxDef_9379 → intermediateFieldComplexAevalDef → aux_sym_7685 → auxDef_144 → auxDef_3965 → auxDef_3731
def finrankLinearMapIdealDef : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] (γ : E → ι → ℂ),
  (∀ D, IsOpen D → IsConnected D → AnalyticOnNhd ℂ γ D → ∃ p : Ideal (aux_sym_360 ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ z ∈ D, eval (γ z) P = 0) ∧
  ∀ p r z, aux_sym_384 p r → AnalyticAt ℂ γ z → (∀ᶠ u in 𝓝 z, γ u ∈ aux_sym_1908 p) → finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap) ≤ r
def idealNormDef_2 {ι κ κ' : Type} [Fintype κ] [Fintype κ'] (p : Ideal (aux_sym_360 ι)) (α : κ → aux_sym_360 ι) (β : κ' → aux_sym_360 ι) : Prop := ∃ c : ℝ, ∀ x ∈ aux_sym_1908 p, ‖ev α x‖ ≤ c * ‖ev β x‖
def auxDef_6446 : Prop := ∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (aux_sym_360 ι)) (α : κ → aux_sym_360 ι) (β : κ' → aux_sym_360 ι), p.IsPrime →
  (∀ T ∈ gen p, aux_sym_1908 p ⊆ closure T) ∧ ∀ τ, idealNormDef_2 p α β ↔ idealNormDef_2 (mvpolyIdealRingHomDef_16 τ p) (aux_sym_8248 τ α) (aux_sym_8248 τ β)
def idealEventuallyFilterDef_2 : Prop := ∀ (A : aux_sym_6599) (ι : Type) [Fintype ι] n (p : Ideal (aux_sym_360 ι)) 𝓕 μ (α β : ℕ → Fin n → aux_sym_360 ι) (c : ℝ), 𝓕 ≤ gen p → 𝓕.NeBot → idealComplexTendstoDef A p 𝓕 μ →
  (∀ l, (∃ k, β l k ∉ p) ∧ ∀ᶠ y in 𝓕, A.h (ev (Sum.elim (α l) (β l)) y) ≤ c) → ∀ᵐ τ ∂A.P, ∀ᵐ z ∂μ τ, (∀ l, ev (aux_sym_8248 τ (β l)) z ≠ 0) ∧
    ∀ᶠ l : ℕ in atTop, ‖ev (aux_sym_8248 τ (α l)) z‖ ≤ Real.exp (l ^ 2) * ‖ev (aux_sym_8248 τ (β l)) z‖
def polyAlgHomComplexDef_4 : Prop := ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (a : κ → Ω) (f : Ω), aux_sym_9507 (Set.range a) {f} → ∃ χ : Polynomial (aux_sym_360 κ), 0 < χ.natDegree ∧
  χ.eval₂ (aeval a : aux_sym_360 κ →ₐ[ℂ] Ω) f = 0 ∧ ∀ T ∈ gen (aux_sym_407 ℂ fun o : Option κ => o.elim f a), ∀ᶠ x in gen (aux_sym_407 ℂ a), eval x χ.leadingCoeff ≠ 0 ∧
    ∀ s, χ.eval₂ (eval x) s = 0 → (fun o : Option κ => o.elim s x) ∈ T
def algHomDef_239 : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] (w : J → Ω), IsTranscendenceBasis K w →
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra K Ω') (σ : N → Ω →ₐ[K] Ω'), AlgebraicIndependent K fun k : N × J => σ k.1 (w k.2)
def prodDef_50 : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] [Fintype N] (w : N × J → Ω) (f : N → Ω), AlgebraicIndependent K w →
  (∀ i, IsAlgebraic (adjoin K (Set.range fun j => w (i, j))) (f i)) → ∏ i, f i = 1 → ∀ i, IsAlgebraic K (f i)

def auxDef_11963 : Prop := Z.auxDef_8334 fun k Y => ∀ O, IsOpen O → (O ∩ Y).Nonempty → ∃ (c : Fin k → ℂ) (e : ℝ) (γ : _), 0 < e ∧ Set.MapsTo γ (Metric.ball c e) O ∧
  ∀ D ⊆ Metric.ball c e, IsOpen D → IsConnected D → Z.AuxStruct76 Y D γ
def AuxNs300 : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), aux_sym_5642 q → (∀ v ≠ 0, 0 < aux_sym_3547 q v) → K.AuxNs2056 Set.univ q ∧ ∃ h : Matrix (Fin g) (Fin g) ℂ, h.PosDef ∧ ∀ z, K.aux_sym_5807 q z = h
def auxDef_2474 : Prop := K.AuxNs366 fun κ _ _ => ∀ M N : Matrix κ κ ℂ, M.PosDef → 0 < K.aux_sym_4646 (fun _ => M) ∧ ∃ c : ℝ, ∀ b : ℕ, K.aux_sym_4646 (fun _ => M + (b : ℂ) • N) ≤ c * (b + 1) ^ N.rank
def complexDerivNormDef : Prop := ∀ (η δ ε : ℂ → ℂ) (c : ℝ), Differentiable ℂ η → Differentiable ℂ δ → Differentiable ℂ ε → ε ≠ 0 → (∀ s, ε s ≠ 0 → ‖η s‖ ≤ c * ‖δ s‖) → ∃ a : ℂ, η = a • δ
def aux_sym_5368 : Prop := ∀ g (L : Submodule ℂ (Fin g → ℂ)) z₀ (δ : (Fin g → ℂ) → ℂ) N (η : ℕ → (Fin g → ℂ) → ℂ) k (c : ℝ), 0 < N → Differentiable ℂ δ → (∀ i, Differentiable ℂ (η i)) →
  aux_sym_5642 k → (∀ z, k (I • z) = k z) → let R := fun v (F : ℂ) => ∑ i ∈ Finset.range (N + 1), η i (z₀ + v) * F ^ i = 0
  (∀ v ∈ L, δ (z₀ + v) ≠ 0 → η N (z₀ + v) ≠ 0 ∧ ∀ F, R v F → F ≠ 0 ∧ |Real.log ‖F‖ - k (z₀ + v)| ≤ c) →
    ∃ (h : (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ v ∈ L, δ (z₀ + v) ≠ 0 → ∀ F, R v F → F * exp (-h v) ∈ G
def auxDef_2790 : Prop := complexDerivNormDef → aux_sym_5368
def submoduleLinearMapNormDef : Prop := ∀ (E F ι κ : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]
  (b : Module.Basis ι ℝ E) (b' : Module.Basis κ ℝ F) (φ : E →ₗ[ℝ] E) (φ' : F →ₗ[ℝ] F) (R : Set (E × F)), let Λ := Submodule.span ℤ (Set.range b); let Λ' := Submodule.span ℤ (Set.range b')
  IsClosed R → (∀ p, ∃ w, ∀ w', (p, w') ∈ R ↔ w' - w ∈ Λ') → (∀ l ∈ Λ, φ l ∈ Λ ∧ ∀ x ∈ R, (x.1 + l, x.2) ∈ R) → (∀ x ∈ R, (φ x.1, φ' x.2) ∈ R) →
  (∀ v, Bornology.IsBounded (Set.range (φ'^[·] v)) → v = 0) → ∃ (T : E →ₗ[ℝ] F) (o : F), ∀ p, (p, T p + o) ∈ R
def auxDef_3720 : Prop := ∀ g (Λ : Submodule ℤ (Fin g → ℂ)) (L : Submodule ℂ (Fin g → ℂ)) (ω : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ), (∀ v w, ω (I • v) (I • w) = ω v w) →
  (∀ v ≠ 0, ω v (I • v) ≠ 0) → (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, ω l l' = n) → L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ Λ) →
    ∃ (e : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) (N : ℕ), 0 < N ∧ (∀ l ∈ Λ, e l ∈ Λ) ∧ (∀ v ∈ L, e v = 0) ∧ ∀ z, e z - (N : ℂ) • z ∈ L
def finrankSubmoduleLinearMapDef_4 : Prop := ∀ g t (L : Submodule ℂ (Fin g → ℂ)) (J : Finset (Fin t)) (n : Fin t → Fin t → ℤ) (h : Fin t → (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite →
  (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) → ∃ (T : ((Fin g → ℂ) × (Fin t → ℂ)) →ₗ[ℂ] Fin t → ℂ) (Γ : Set (Fin t → ℂ)) (L' : Submodule ℂ ((Fin g → ℂ) × (Fin t → ℂ))),
    Γ.Countable ∧ finrank ℂ L' = finrank ℂ L + J.card ∧ (∀ p, p ∈ L' ↔ p.1 ∈ L ∧ ∃ u, p.2 = T (p.1, u)) ∧ (∀ p, ∀ j ∈ J, T p j = p.2 j) ∧
    ∀ v (u u' : Fin t → ℂ), (∀ j ∈ J, u' j = u j) → (∀ k ∉ J, exp (∑ j, n k j * u' j - h k v) ∈ G) → u' - T (v, u) ∈ Γ

section
variable {ι κ Ω : Type} [Field Ω] [Algebra ℂ Ω]
def aux_sym_6695 (x : ι → Ω) : Ideal (aux_sym_360 ι) := ⨅ a : Ω, aux_sym_407 ℂ (a • x)
def aux_sym_5289 (x : ι → Ω) (c : κ → Ω) : Ideal (aux_sym_360 (ι ⊕ κ)) := ⨅ (a : Ω) (b : Ω), aux_sym_407 ℂ (Sum.elim (a • x) (b • c))
def auxDef_250 (x : ι → Ω) : Set (ι → ℂ) := {y ∈ aux_sym_1908 (aux_sym_6695 x) | y ≠ 0}
def aux_sym_1288 (x : ι → Ω) (c : κ → Ω) : Set (ι ⊕ κ → ℂ) := {y ∈ aux_sym_1908 (aux_sym_5289 x c) | y ∘ Sum.inl ≠ 0 ∧ y ∘ Sum.inr ≠ 0}
def aux_sym_333 (F : ι → aux_sym_360 ι) (n : ℕ) (x : ι → Ω) : ι → Ω := (fun w i => aeval w (F i))^[n] x
def co (T : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ x ∈ T, ∃ c : ℂ, c ≠ 0 ∧ y = c • x}
end
def auxDef_13107 (P : ∀ {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω], (ι → Ω) → (κ → Ω) → Prop) : Prop :=
  ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (c : κ → Ω), x ≠ 0 → c ≠ 0 → P x c
def algHomComplexAevalDef_4 : Prop := auxDef_13107 fun {_ _ Ω _ _ _ _} x c => (∀ P, P ∈ aux_sym_5289 x c ↔ ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → aeval (Sum.elim (a • x) (b • c)) P = 0) ∧
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra ℂ Ω') (e : Ω →ₐ[ℂ] Ω') (a b : Ω'), a ≠ 0 ∧ b ≠ 0 ∧ aux_sym_407 ℂ (Sum.elim (a • e ∘ x) (b • e ∘ c)) = aux_sym_5289 x c ∧ aux_sym_407 ℂ (a • e ∘ x) = aux_sym_6695 x ∧ aux_sym_407 ℂ (b • e ∘ c) = aux_sym_6695 c ∧
    aux_sym_79 ℂ (Set.range (Sum.elim (a • e ∘ x) (b • e ∘ c))) = aux_sym_79 ℂ (aux_sym_138 x ∪ aux_sym_138 c) + 2 ∧ aux_sym_79 ℂ (Set.range (a • e ∘ x)) = aux_sym_79 ℂ (aux_sym_138 x) + 1 ∧ aux_sym_79 ℂ (Set.range (b • e ∘ c)) = aux_sym_79 ℂ (aux_sym_138 c) + 1
def complexDef_161 : Prop := auxDef_13107 fun {ι κ _ _ _ _ _} x c => ∃ g ∉ aux_sym_5289 x c, ∀ (k : Type) [Field k] [Algebra ℂ k] (x' : ι → k) (c' : κ → k), x' ≠ 0 → c' ≠ 0 → aux_sym_5289 x c ≤ aux_sym_5289 x' c' → g ∉ aux_sym_5289 x' c' →
  aux_sym_79 ℂ (aux_sym_138 x' ∪ aux_sym_138 c') + aux_sym_79 ℂ (aux_sym_138 c) ≤ aux_sym_79 ℂ (aux_sym_138 x ∪ aux_sym_138 c) + aux_sym_79 ℂ (aux_sym_138 c') ∧ aux_sym_79 ℂ (aux_sym_138 x' ∪ aux_sym_138 c') + aux_sym_79 ℂ (aux_sym_138 x) ≤ aux_sym_79 ℂ (aux_sym_138 x ∪ aux_sym_138 c) + aux_sym_79 ℂ (aux_sym_138 x')
def auxDef_1504 : Prop := auxDef_144 → algHomComplexAevalDef_4 → complexDef_161
def auxDef_8510 : Prop := ∀ d (C : aux_sym_10149 d) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : C.κ → Ω), 2 ≤ d → y ≠ 0 → C.J ≤ aux_sym_407 ℂ y → C.J ≤ aux_sym_6695 y ∧
  ∀ n, (∀ (σ : Ω ≃ₐ[ℂ] Ω) a (c : Ω), σ ∘ y = c • aux_sym_333 C.F a y → ∃ c' : Ω, c' ≠ 0 ∧ ⇑(σ ^ n) ∘ y = c' • aux_sym_333 C.F (a * n) y) ∧ aux_sym_333 C.F n y ≠ 0 ∧ C.J ≤ aux_sym_407 ℂ (aux_sym_333 C.F n y) ∧ aux_sym_9507 (aux_sym_138 (aux_sym_333 C.F n y)) (aux_sym_138 y) ∧ aux_sym_9507 (aux_sym_138 y) (aux_sym_138 (aux_sym_333 C.F n y)) ∧ ∀ a : Ω, aux_sym_333 C.F n (a • y) = a ^ d ^ n • aux_sym_333 C.F n y
def complexFrequentlyAevalDef_2 : Prop := ∀ N, (∀ S : Set (Fin (N + 1) → ℂ), AuxNs4790 S → ∀ o, (∃ y ∈ S, y o ≠ 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω),
    x o = 1 ∧ auxDef_250 x = S ∧ adjoin ℂ (Set.range x) = ⊤) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω), x ≠ 0 → AuxNs4790 (auxDef_250 x) ∧ aux_sym_79 ℂ (aux_sym_138 x) + 1 = dim (auxDef_250 x) ∧
  aux_sym_384 (aux_sym_6695 x) (dim (auxDef_250 x)) ∧ (∀ P, P ∈ aux_sym_6695 x ↔ ∀ y ∈ auxDef_250 x, eval y P = 0) ∧ (∀ S, AuxNs4790 S → (∀ e (P : aux_sym_360 _), P.IsHomogeneous e → (aeval x P = 0 ↔ ∀ y ∈ S, eval y P = 0)) → auxDef_250 x = S) ∧
  (∀ d (f : AuxNs1847 ℂ N d) n, 2 ≤ d → f.aux_sym_387^[n] '' auxDef_250 x = auxDef_250 (aux_sym_333 f.F n x)) ∧ ∀ o, x o = 1 → aux_sym_1908 (aux_sym_407 ℂ x) = {y ∈ auxDef_250 x | y o = 1} ∧ ∀ T,
    (T ∈ gen (aux_sym_407 ℂ x) → auxDef_250 x ⊆ closure (co T)) ∧ (auxDef_7163 (co T) (auxDef_250 x) ↔ ∃ᶠ y in gen (aux_sym_407 ℂ x), y ∈ co T)
def AuxNs488 : Prop := ∀ N M, (∀ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ), auxDef_1054 Z → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω),
    x ≠ 0 ∧ c ≠ 0 ∧ aux_sym_1288 x c = Z) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω), x ≠ 0 → c ≠ 0 → auxDef_1054 (aux_sym_1288 x c) ∧
  aux_sym_79 ℂ (aux_sym_138 x ∪ aux_sym_138 c) + 2 = dim (aux_sym_1288 x c) ∧ aux_sym_384 (aux_sym_5289 x c) (dim (aux_sym_1288 x c)) ∧ (∀ P, P ∈ aux_sym_5289 x c ↔ ∀ y ∈ aux_sym_1288 x c, eval y P = 0) ∧ (· ∘ Sum.inl) '' aux_sym_1288 x c = auxDef_250 x ∧ (· ∘ Sum.inr) '' aux_sym_1288 x c = auxDef_250 c
end aux_sym_10601.T
