import Proofs.Measure.MeasurableMeasureIntegral16
import Proofs.Measure.MeasurableMeasureIntegrable7
import Proofs.Measure.MeasurableMeasureIntegral12

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.V
open MvPolynomial Filter Topology Classical AuxNs5946 aux_sym_10601.A Metric
open Function (Injective)
open Module (finrank)

def aux_sym_5085 {ι : Type} (T : Set (ι → ℂ)) : Set (ι → ℂ) := {x | ∀ P : aux_sym_360 ι, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def complexEvalDef_2 {ι : Type} {n : ℕ} (Z : Set (ι → ℂ)) (c : Fin n → ι) : Prop := ∀ A : aux_sym_360 (Fin n), (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0
def auxDef_10271 : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ n (c : Fin n → ι), complexEvalDef_2 Z c → n ≤ dim Z) ∧ (Z.Nonempty → ∃ c : Fin (dim Z) → ι, complexEvalDef_2 Z c) ∧
  (∀ Z', Z' ⊆ aux_sym_5085 Z → dim Z' ≤ dim Z) ∧ (∀ p : Ideal (aux_sym_360 ι), p.IsPrime → (∀ P, P ∈ p ↔ ∀ x ∈ Z, eval x P = 0) → aux_sym_384 p (dim Z)) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), (∀ P : aux_sym_360 ι, aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0) → aux_sym_10583.aux_sym_79 ℂ (Set.range y) = dim Z
def complexAevalEvalDef_2 : Prop := ∀ (ι Ω : Type) [Fintype ι] [Field Ω] [Algebra ℂ Ω] (Z : Set (ι → ℂ)) (y : ι → Ω), y ≠ 0 → (∀ x ∈ Z, ∀ c : ℂ, c ≠ 0 → c • x ∈ Z) →
  (∀ e (P : aux_sym_360 ι), P.IsHomogeneous e → (aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0)) → aux_sym_10583.aux_sym_79 ℂ (aux_sym_10583.aux_sym_138 y) + 1 = dim Z
def auxDef_9058 (P : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], P E
def auxDef_4442 : Prop := auxDef_9058 fun E _ _ _ => (auxDef_9058 fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → AnalyticOnNhd ℂ f Set.univ) ∧ ∀ f : E → ℂ, Differentiable ℂ f →
  (f ≠ 0 → Dense {x | f x ≠ 0}) ∧ ∀ (M : AddSubgroup E) x, (∀ v ∈ M, ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ • v ∈ M) → (∀ v ∈ M, f (x + v) = 0) →
    ∀ v ∈ Submodule.span ℂ (M : Set E), f (x + v) = 0
def aux_sym_332 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (p : E) : ℕ :=
  finrank ℂ (LinearMap.range (fderiv ℂ f p).toLinearMap)
def auxDef_3104 : Prop := auxDef_9058 fun E _ _ _ => auxDef_9058 fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → ∃ (p : E) (π : F →L[ℂ] Fin (aux_sym_332 f p) → ℂ) (h : (Fin (aux_sym_332 f p) → ℂ) → F),
  AnalyticAt ℂ h (π (f p)) ∧ (∀ᶠ x in 𝓝 p, f x = h (π (f x))) ∧ ((∀ᶠ x in 𝓝 p, f x = f p → x = p) → Injective (fderiv ℂ f p))
def auxDef_10196 : Prop := auxDef_9058 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (f : E → ι → ℂ), Differentiable ℂ f → ∀ p, aux_sym_332 f p ≤ dim (Set.range f)
def aux_sym_1701 {X ι : Type} (f : X → ι → ℂ) (g : X → ℂ) : Prop := ∃ Q : Polynomial (aux_sym_360 ι), (∀ x, Q.eval₂ (eval (f x)) (g x) = 0) ∧ ∃ x, Q.map (eval (f x)) ≠ 0
def idealComplexDerivDef : Prop := auxDef_9058 fun E _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : E → ι → ℂ) (w : E → κ → ℂ), Differentiable ℂ f → Differentiable ℂ w →
  (∃ p : Ideal (aux_sym_360 ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ x, eval (f x) P = 0) ∧ ((∀ k, aux_sym_1701 f (w · k)) → dim (Set.range w) ≤ dim (Set.range f)) ∧
  dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) + Fintype.card κ ∧
  (dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) → ∀ k, aux_sym_1701 f (w · k)) ∧
  ∀ k, aux_sym_1701 f (w · k) → (∃ x, w x k ≠ 0) → ∃ P : aux_sym_360 ι, (∃ x, eval (f x) P ≠ 0) ∧ ∀ x, w x k = 0 → eval (f x) P = 0
def auxDef_13882 : Prop := auxDef_9058 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (p : Ideal (aux_sym_360 ι)), aux_sym_384 p (finrank ℂ E) → ∃ w ∉ p, ∀ (γ : E → ι → ℂ) z, AnalyticAt ℂ γ z →
  (∀ᶠ u in 𝓝 z, γ u ∈ aux_sym_1908 p) → Injective (fderiv ℂ γ z) → eval (γ z) w ≠ 0 → map γ (𝓝 z) = 𝓝[aux_sym_1908 p] γ z

abbrev AuxStruct50 (g : ℕ) := Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
abbrev AuxStruct291 {g : ℕ} (b : AuxStruct50 g) : Submodule ℤ (Fin g → ℂ) := .span ℤ (Set.range b)
section aux_sym_7758
variable {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι] (b : AuxStruct50 g) (χ : ι → τ → ℤ) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ)
def aux_sym_7328 (l : Fin g → ℂ) (a : (Fin g → ℂ) →ᵃ[ℂ] τ → ℂ) : Prop := ∀ z u, Ψ (z + l, u + a z) = Ψ (z, u)
structure aux_sym_9788 : Prop where
  aux_sym_5811 : Differentiable ℂ Ψ
  aux_sym_7358 : ∀ z u s i, Ψ (z, u + s) i = Complex.exp (∑ j, χ i j * s j) * Ψ (z, u) i
  aux_sym_5201 : ∀ l ∈ AuxStruct291 b, ∃ a, aux_sym_7328 Ψ l a
def aux_sym_5701 (x : ι → ℂ) : Prop := ∀ z (w : τ → ℝ), (∀ i, Ψ (z, 0) i ≠ 0 → ∑ j, χ i j * w j ≤ 0) → (∀ i, x i ≠ 0 → 0 ≤ ∑ j, χ i j * w j) → w = 0
end aux_sym_7758
def auxDef_11751 (P : ∀ {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι], AuxStruct50 g → (ι → τ → ℤ) → ((Fin g → ℂ) × (τ → ℂ) → ι → ℂ) → Prop) : Prop :=
  ∀ g (τ ι : Type) [Fintype τ] [Fintype ι] (b : AuxStruct50 g) (χ : ι → τ → ℤ) Ψ, aux_sym_9788 b χ Ψ → P b χ Ψ
def auxDef_12405 : Prop := ∀ g (τ ι : Type) (b : AuxStruct50 g) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ), (∀ l, ∃ a, aux_sym_7328 Ψ (b l) a) → ∀ l ∈ AuxStruct291 b, ∃ a, aux_sym_7328 Ψ l a
def mvpolyDistNormDef_2 : Prop := auxDef_11751 fun {_ _ ι _ _} _ _ Ψ => ∀ p, ∃ R > (0 : ℝ), ∃ C : ℕ, ∀ (P : aux_sym_360 ι) (M : ℝ), (∀ x ∈ closedBall p R, ‖eval (Ψ x) P‖ ≤ M) →
  ∀ x ∈ ball p (3 * R), ‖eval (Ψ x) P‖ ≤ 2 ^ (C * P.totalDegree) * M
def auxDef_13838 : Prop := auxDef_11751 fun _ _ Ψ => ∃ p, dim (Set.range Ψ) ≤ aux_sym_332 Ψ p
def auxDef_11383 : Prop := auxDef_10271 → auxDef_4442 → auxDef_3104 → mvpolyDistNormDef_2 → auxDef_13838
def complexDerivDef_26 : Prop := auxDef_11751 fun {_ τ _ _ _} b χ Ψ => ∀ p₀, Injective (fderiv ℂ Ψ p₀) → ∃ (J : _ → Unit → ℂ) (m : Unit → τ → ℤ),
  aux_sym_9788 b (Sum.elim χ m) (fun p => Sum.elim (Ψ p) (J p)) ∧ J p₀ () ≠ 0 ∧ ∀ p, J p () ≠ 0 → Injective (fderiv ℂ Ψ p)
def compactDef_4 : Prop := auxDef_11751 fun b χ Ψ => ∀ x, aux_sym_5701 χ Ψ x → (x ∈ closure (Set.range Ψ) → x ∈ Set.range Ψ) ∧ ∃ K, IsCompact K ∧ ∀ᶠ x' in 𝓝 x, ∀ z u, Ψ (z, u) = x' →
  ∃ l ∈ AuxStruct291 b, ∃ a, aux_sym_7328 Ψ l a ∧ (z + l, u + a z) ∈ K
def cardDef_56 : Prop := auxDef_11751 fun {g τ _ _ _} _ χ Ψ => dim (Set.range Ψ) = g + Fintype.card τ → (∃ x ∈ aux_sym_5085 (Set.range Ψ), aux_sym_5701 χ Ψ x) → aux_sym_5085 (Set.range Ψ) ⊆ closure (Set.range Ψ)
def auxDef_2136 : Prop := auxDef_10271 → auxDef_4442 → idealComplexDerivDef → auxDef_13882 → auxDef_13838 → complexDerivDef_26 → compactDef_4 → Z.auxDef_13077 → cardDef_56
def linearMapComplexDef_29 : Prop := ∀ g (b : AuxStruct50 g) (ψ : (Fin g → ℂ) →ₗ[ℝ] Fin g → ℂ), Injective ψ → (∀ l ∈ AuxStruct291 b, ψ l ∈ AuxStruct291 b) → ∃ N : ℕ, 0 < N ∧ ∀ z, ψ z ∈ AuxStruct291 b → N • z ∈ AuxStruct291 b
def submoduleComplexSumDef : Prop := ∀ t (L : Submodule ℂ (Fin t → ℂ)), ∃ (r N : ℕ) (n m : Fin r → Fin t → ℤ), 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ k, ∀ s ∈ L, ∑ j, n k j * s j = 0) ∧ ∀ s : Fin t → ℂ, (∀ k, ∑ j, n k j * s j = 0) → ∀ n' : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n' j * s' j = 0) → ∑ j, n' j * s j = 0
def auxDef_7057 : Prop := ∀ t (ι : Type) [Fintype ι] (χ : ι → Fin t → ℤ) (x : ι → ℂ) (L : Submodule ℂ (Fin t → ℂ)) (s : Fin t → ℂ),
  (∀ n : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n j * s' j = 0) → ∑ j, n j * s j = 0) → let e := fun (s : Fin t → ℂ) i => Complex.exp (∑ j, χ i j * s j) * x i; e s ∈ aux_sym_5085 (e '' L)

def algHomComplexEventuallyDef_3 : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → aux_sym_360 ι), 0 < d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) →
  (bind₁ F : aux_sym_360 ι →ₐ[ℂ] aux_sym_360 ι).toRingHom.IsIntegral ∧ ∀ x ≠ 0, ∀ᶠ x' in 𝓝 x, (∃ c : ℂ, ev F x' = c • ev F x) → ∃ c : ℂ, x' = c • x
def auxDef_11668 : Prop := ∀ (ι κ : Type) [Fintype κ] (w : ι → κ) (Q : Ideal (aux_sym_360 ι)), Q.IsPrime → ∃ Q' : Ideal (aux_sym_360 ι), Q'.IsPrime ∧
  ∀ P, P ∈ Q' ↔ ∀ c : κ → ℂ, (∀ k, c k ≠ 0) → bind₁ (fun i => C (c (w i)) * X i) P ∈ Q
def AuxStruct77 {R : Type} [CommRing R] (φ : R →+* R) : Prop := ∀ P Q : Ideal R, P.IsPrime → Q.IsPrime → Q ≤ P.comap φ → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap φ = Q
def AuxNs6120 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R), φ.toRingHom.IsIntegral →
  ∃ (R' : Type) (_ : CommRing R') (_ : Algebra ℂ R') (i : R →ₐ[ℂ] R') (φ' : R' →+* R'), Algebra.FiniteType ℂ R' ∧ Injective i ∧ i.toRingHom.IsIntegral ∧
    (∀ x, φ' (i x) = i (φ x)) ∧ AuxStruct77 φ'
def aux_sym_8204 {X : Type} (f : X → X) (x : X) : Prop := ∃ a b, a < b ∧ f^[b] x = f^[a] x
def AuxNs4987 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsNoetherianRing R] (j : A →+* R) (ψ : A →+* A) (φ : R →+* R) (m : Ideal A) (P : Ideal R),
  ψ.IsIntegral → (∀ x, φ (j x) = j (ψ x)) → AuxStruct77 φ → m.IsMaximal → aux_sym_8204 (Ideal.comap ψ) m → P ∈ (m.map j).minimalPrimes → aux_sym_8204 (Ideal.comap φ) P
def idealAlgHomComplexDef : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : aux_sym_360 κ →ₐ[ℂ] R) (θ : κ → aux_sym_360 κ)
  (Q : Ideal R), φ.toRingHom.IsIntegral → (bind₁ θ : aux_sym_360 κ →ₐ[ℂ] aux_sym_360 κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → Q ∈ ((Q.comap j).map j).minimalPrimes →
  (∃ᶠ s in gen (Q.comap j), aux_sym_8204 (ev θ) s) → ∀ a ∉ Q, ∃ P : Ideal R, P.IsPrime ∧ Q ≤ P ∧ a ∉ P ∧ aux_sym_8204 (Ideal.comap φ) P
def auxDef_7804 : Prop := aux_sym_3208 → AuxNs3028 → AuxNs6120 → AuxNs4987 → idealAlgHomComplexDef
def idealComplexFrequentlyDef_3 : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → aux_sym_360 ι) (p : Ideal (aux_sym_360 ι)), 2 ≤ d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) → p.IsPrime →
  (∀ x ∈ aux_sym_1908 p, ∀ c : ℂ, c • x ∈ aux_sym_1908 p) → p.comap (bind₁ F) = p → ∃ᶠ x in gen p, ∃ π > 0, ∃ c : ℂ, (ev F)^[π] x = c • x
def idealComplexComapDef : Prop := ∀ N d (f : AuxNs1847 ℂ N d) (p : Ideal (aux_sym_360 (Fin (N + 1)))), 2 ≤ d → p.IsPrime → aux_sym_8204 (Ideal.comap (bind₁ f.F)) p → ∀ A ∉ p,
  ∃ x ∈ f.aux_decl_996, eval x A ≠ 0 ∧ x ∈ aux_sym_5085 {y | ∃ c : ℂ, c ≠ 0 ∧ c • y ∈ aux_sym_1908 p}
def auxDef_6717 : Prop := aux_sym_3208 → AuxNs3028 → auxDef_11668 → idealComplexFrequentlyDef_3 → idealComplexComapDef
def idealComplexEvalDef : Prop := ∀ N M (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)) S, auxDef_1054 Γ → AuxNs4790 S → Maximal (fun Z' => auxDef_1054 Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z →
  ∀ Q : Ideal (aux_sym_360 _), Q.IsPrime → (∀ P, (∀ x ∈ Γ, eval x P = 0) → P ∈ Q) → (∀ P, (∀ x ∈ S, eval x P = 0) → rename Sum.inr P ∈ Q) → (∀ P ∈ Q, ∀ x ∈ Z, eval x P = 0) →
    ∀ P, (∀ x ∈ Z, eval x P = 0) → P ∈ Q
def auxDef_3277 : Prop := ∀ N d (f : AuxNs1847 ℂ N d) Y, 2 ≤ d → AuxNs4790 Y → (auxDef_7163 f.aux_decl_996 Y → auxDef_7163 {x | aux_sym_8204 f.aux_sym_387 x} Y) ∧
  ∀ n, auxDef_7163 f.aux_decl_996 (aux_sym_5085 (f.aux_sym_387^[n] '' Y)) → auxDef_7163 f.aux_decl_996 Y
def auxDef_11504 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] (L : Submodule ℂ R) n (G : Fin n → R), ∃ h : Fin n → R, (∀ i, h i ∈ L) ∧
  ∀ P : Ideal R, P.IsPrime → (∀ i, G i + h i ∈ P) → (∃ x ∈ L, x ∉ P) → n ≤ P.height
def auxDef_288 : Prop := auxDef_11504 → complexEventuallyFilterDef_9
end aux_sym_10601.V
