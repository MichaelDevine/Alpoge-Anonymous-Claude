import Proofs.Measure.MeasureIntermediateFieldMvpoly7
import Proofs.MvPolynomial.MvpolyPolyFinrank2
import Proofs.Measure.MeasureMvpolyIdeal

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.T
open MvPolynomial MeasureTheory Filter Topology Classical AuxNs5946 aux_sym_10601.A IntermediateField Metric
open aux_sym_10583 (aux_sym_407 aux_sym_79 aux_sym_138)
open Complex (exp I)
open Module (finrank)
open Function (Injective)
open scoped ComplexOrder Matrix

abbrev aux_sym_1945 {α β γ : Type} (x : α × β → γ) : α → β → γ := Function.curry x
def aux_sym_211 {κ : Type} [Fintype κ] [DecidableEq κ] {g : ℕ} (v : (κ → ℂ) → Fin g → ℂ) (z : κ → ℂ) : Matrix κ (Fin g) ℂ := fun a i => fderiv ℂ v z (Pi.single a 1) i
section
variable {M D : ℕ} {θ : AuxNs1847 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AuxNs70 θ B)
def aux_sym_8442 : Set (Fin (M + 1) → ℂ) := {x | ∃ z, ∃ c : ℂ, x = c • aux_sym_1303 H z}
def aux_decl_188 {R : Type} [Zero R] (J : Finset (Fin H.t)) (x : Fin (M + 1) → R) : Fin (M + 1) → R := fun i => if ∀ j ∉ J, H.χ i j = 0 then x i else 0
def aux_sym_9569 {R : Type} [Zero R] (m : Fin H.t → ℤ) (x : Fin (M + 1) → R) : Fin (M + 1) → R := fun i => if H.χ i = m then x i else 0
def aux_sym_6360 (j : Fin H.t) (x : Fin (M + 1) → ℂ) : ℝ := Real.log ‖aux_sym_9569 H (Pi.single j 1) x‖ - Real.log ‖aux_sym_9569 H 0 x‖
def aux_sym_9324 (L : Submodule ℂ (V.V H)) : Prop := L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ aux_sym_5846 H)
def aux_sym_1091 (e : V.V H →ₗ[ℂ] V.V H) : Prop := ∀ l ∈ aux_sym_5846 H, e l ∈ aux_sym_5846 H
def aux_sym_9112 (p : Ideal (aux_sym_360 (Fin (M + 1)))) (r : ℕ) : Prop := aux_sym_384 p r ∧ ∃ i, ∀ x ∈ aux_sym_1908 p, x ∈ aux_sym_8442 H ∧ x i = 1
def aux_sym_9779 (o : V.V H) (p : Ideal (aux_sym_360 (Fin (M + 1)))) (k : Fin (M + 1)) : Set (Fin 3 × Fin (M + 1) → ℂ) :=
  {x | aux_sym_1945 x ∈ aux_sym_3635 H o ∧ aux_sym_1945 x 0 ∈ aux_sym_1908 p ∧ aux_sym_1945 x 1 ∈ aux_sym_1908 p ∧ x (2, k) = 1}
def aux_sym_10258 {κ : Type} [Fintype κ] (U : Set (κ → ℂ)) (γ : (κ → ℂ) → Fin (M + 1) → ℂ) (v : (κ → ℂ) → V.V H) (a : (κ → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ v U ∧ AnalyticOnNhd ℂ a U ∧ ∀ z ∈ U, a z ≠ 0 ∧ γ z = a z • aux_sym_1303 H (v z)
structure AuxStruct196 (A : aux_sym_6599) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (x : Fin (M + 1) → Ω) (o : Fin (M + 1)) (e : Fin H.t → Fin (M + 1)) : Prop where
  ho : H.χ o = 0 ∧ x o = 1
  he : ∀ j, H.χ (e j) = Pi.single j 1 ∧ x (e j) ≠ 0
  sub : ∀ y ∈ aux_sym_1908 (aux_sym_407 ℂ x), y ∈ B ∧ ((∀ j, y (e j) ≠ 0) → ∃ p, ∃ c : ℂ, y = c • H.Φ p)
  small : ∀ ε > 0, ∃ᶠ y in gen (aux_sym_407 ℂ x), aux_sym_260 A (aux_decl_458 θ) y < ε
end
abbrev aux_decl_399 (A : aux_sym_6599) {M D : ℕ} (θ : AuxNs1847 ℂ M D) {ι : Type} (p : Ideal (aux_sym_360 ι)) (s : Fin (M + 1) → aux_sym_360 ι) := aux_sym_10448 A p (fun _ : Unit => aux_decl_458 θ) fun _ => s
def AuxNs1431 (P : ∀ {M D : ℕ} {θ : AuxNs1847 ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, AuxNs70 θ B → Prop) : Prop := auxDef_4582 fun H => Std H → P H
def auxDef_10688 (P : ∀ {M D : ℕ} {θ : AuxNs1847 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AuxNs70 θ B), aux_sym_6599 → ∀ {Ω : Type} [Field Ω] [Algebra ℂ Ω],
    (Fin (M + 1) → Ω) → (Fin H.t → Fin (M + 1)) → Prop) : Prop :=
  AuxNs1431 fun H => ∀ A (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : _ → Ω) o e, AuxStruct196 H A x o e → P H A x e

def complexDerivCompactDef : Prop := AuxNs1431 fun H => Differentiable ℂ (aux_sym_1303 H) ∧ (∀ z u, aux_sym_9569 H 0 (H.Φ (z, u)) = aux_sym_1303 H z ∧ ∀ j, aux_sym_9569 H (Pi.single j 1) (H.Φ (z, u)) ≠ 0) ∧
  (∀ l ∈ aux_sym_5846 H, ∃ b : V.V H →ᵃ[ℂ] ℂ, ∀ z, aux_sym_1303 H (z + l) = exp (b z) • aux_sym_1303 H z) ∧ (∀ z z' u (c : ℂ), aux_sym_1303 H z' = c • aux_sym_1303 H z → ∃ u', H.Φ (z', u') = c • H.Φ (z, u)) ∧
  (∃ Γ : Set ((V.V H × V.U H) →ᵃ[ℂ] V.V H × V.U H), Γ.Countable ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ Γ, p' = γ p) ∧
  aux_sym_9324 H ⊤ ∧ ∀ L, aux_sym_9324 H L → ∃ K ⊆ (L : Set _), IsCompact K ∧ ∀ v ∈ L, ∃ l ∈ aux_sym_5846 H, v - l ∈ K
def auxDef_4664 : Prop := V.auxDef_10560 → complexDerivCompactDef
def complexExpDef_18 : Prop := AuxNs1431 fun {_ D θ _} H => (∀ z, ∃ c : ℂ, c ≠ 0 ∧ θ.aux_sym_387 (aux_sym_1303 H z) = c • aux_sym_1303 H (H.φ z)) ∧ ∀ A, let η := aux_sym_260 A (aux_decl_458 θ)
  (∀ J p, aux_decl_188 H J (H.Φ p) ≠ 0 ∧ η (aux_decl_188 H J (H.Φ p)) ≤ η (H.Φ p)) ∧ (∀ z, η (aux_sym_1303 H (H.φ z)) = D * η (aux_sym_1303 H z)) ∧ ∀ z u, η (aux_sym_1303 H z) ≤ η (H.Φ (z, u)) ∧
    ∀ u', ((∀ j, IsOfFinOrder (exp (u j - u' j))) → η (H.Φ (z, u)) = η (H.Φ (z, u'))) ∧ ∀ j, A.h ![1, exp (u j - u' j)] ≤ η (H.Φ (z, u)) + η (H.Φ (z, u'))
def auxDef_5799 : Prop := integrableIntegralMatrixDef → aux_sym_7685 → V.auxDef_10560 → complexExpDef_18
def auxDef_13349 : Prop := AuxNs1431 fun {_ D θ _} H => ∃ q, aux_sym_5642 q ∧ (∀ z, aux_sym_8744 θ.F D (aux_sym_1303 H z) = q z) ∧ (∀ v ≠ 0, 0 < aux_sym_3547 q v) ∧
  ∀ v, Bornology.IsBounded (Set.range (H.φ^[·] v)) → v = 0
def auxDef_6427 : Prop := auxDef_11946 → auxDef_607 → V.aux_sym_4436 → complexDerivCompactDef → auxDef_13349
def auxDef_1299 : Prop := AuxNs1431 fun {_ D _ _} H => ∃ (κ : V.V H → Fin H.t → ℝ) (c : ℝ), (∀ j, aux_sym_5642 (κ · j)) ∧ ∀ z, κ (H.φ z) = (D : ℝ) • κ z ∧ κ (I • z) = κ z ∧
  ∀ u j, |aux_sym_6360 H j (H.Φ (z, u)) - ((u j).re - κ z j)| ≤ c
def auxDef_7237 : Prop := auxDef_11946 → auxDef_607 → V.aux_sym_4436 → V.auxDef_10560 → complexDerivCompactDef → auxDef_1299
def auxDef_9049 : Prop := AuxNs1431 fun H => ∃ ω : V.V H →ₗ[ℝ] V.V H →ₗ[ℝ] ℝ, (∀ v w, ω (I • v) (I • w) = ω v w) ∧ (∀ v ≠ 0, ω v (I • v) ≠ 0) ∧ ∀ l ∈ aux_sym_5846 H, ∀ l' ∈ aux_sym_5846 H, ∃ n : ℤ, ω l l' = n
def auxDef_7124 : Prop := auxDef_11946 → complexDerivCompactDef → auxDef_13349 → auxDef_9049
def submoduleComplexDef_10 : Prop := AuxNs1431 fun {M _ _ _} H => ∀ r n (ψ : Fin n → (Fin r → ℂ) →ᵃ[ℂ] V.V H) (Λ : Set (Fin r → ℂ)), Submodule.span ℝ Λ = ⊤ → (∀ i, ∀ l ∈ Λ, (ψ i).linear l ∈ aux_sym_5846 H) →
  (∀ v, (∀ i, (ψ i).linear v = 0) → v = 0) → aux_sym_223 Set.univ {x : Fin n × Fin (M + 1) → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * aux_sym_1303 H (ψ i z) j}
def auxDef_6613 : Prop := auxDef_11976 → V.auxDef_10196 → complexDerivCompactDef → submoduleComplexDef_10
def auxDef_3369 : Prop := AuxNs1431 fun {M _ _ _} H => (∀ z₀ L, aux_sym_9324 H L → aux_sym_223 Set.univ {x | ∃ v ∈ L, ∃ c : ℂ, x = c • aux_sym_1303 H (z₀ + v)}) ∧ aux_sym_223 Set.univ (aux_sym_8442 H) ∧ ∀ e e', aux_sym_1091 H e → aux_sym_1091 H e' →
  aux_sym_223 Set.univ {x : Fin 3 × Fin (M + 1) → ℂ | ∃ (z z' : _) (c : Fin 3 → ℂ), aux_sym_1945 x = ![c 0 • aux_sym_1303 H z, c 1 • aux_sym_1303 H z', c 2 • aux_sym_1303 H (e z - e' z')]}
def auxDef_12730 : Prop := complexDerivCompactDef → submoduleComplexDef_10 → auxDef_3369
def auxDef_8676 : Prop := V.auxDef_10560 → submoduleLinearMapNormDef → complexDerivCompactDef → complexExpDef_18 → auxDef_13349 → auxDef_3369 → complexDef_643
def complexDef_87 : Prop := AuxNs1431 fun {M D θ B} H => aux_sym_6157 H → ∀ τ : AuxNs120, ∃ (θ' : AuxNs1847 ℂ M D) (H' : AuxNs70 θ' ((τ ∘ ·) '' B)) (o : _), θ'.F = aux_sym_8248 τ θ.F ∧ Std H' ∧ aux_sym_8442 H' = (τ ∘ ·) '' aux_sym_8442 H ∧
  ∀ k, (aux_sym_1303 H 0 k ≠ 0 → aux_sym_1303 H' o k ≠ 0) ∧ ∀ p, p.IsPrime → aux_sym_9779 H' o (mvpolyIdealRingHomDef_16 τ p) k = (τ ∘ ·) '' aux_sym_9779 H 0 p k
def auxDef_12491 : Prop := ringHomComplexDef_57 → auxDef_144 → complexDerivCompactDef → complexDef_643 → complexDef_87
def auxDef_10987 : Prop := AuxNs1431 fun {M _ _ _} H => ∀ k (γ : (Fin k → ℂ) → Fin (M + 1) → ℂ) s, AnalyticAt ℂ γ s → γ s ≠ 0 → (∀ᶠ z in 𝓝 s, γ z ∈ aux_sym_8442 H) → ∃ v a, ∃ U ∈ 𝓝 s, aux_sym_10258 H U γ v a
def auxDef_12140 : Prop := V.auxDef_4442 → complexDerivCompactDef → auxDef_10987
def auxDef_4496 : Prop := AuxNs1431 fun {_ _ θ _} H => ∀ A, let η := fun z => aux_sym_260 A (aux_decl_458 θ) (aux_sym_1303 H z)
  (∃ c ≥ (0 : ℝ), ∀ z z', η (z - z') ≤ c * (η z + η z')) ∧ ∀ e, aux_sym_1091 H e → ∃ c ≥ (0 : ℝ), ∀ z, η (e z) ≤ c * η z + c
def auxDef_10408 : Prop := integrableIntegralMatrixDef → aux_decl_241 → aux_sym_7685 → auxDef_3731 → complexDerivCompactDef → complexExpDef_18 → auxDef_3369 → auxDef_4496

def aux_sym_6270 : Prop := AuxNs1431 fun {M D θ _} H => ∃ h : Matrix (Fin H.g) (Fin H.g) ℂ, h.PosDef ∧ Z.auxDef_8334 fun {ι _} k Y => ∀ (J : Type) [Fintype J] [Nonempty J] (s : J → Fin (M + 1) → aux_sym_360 ι)
  (U : Set (Fin k → ℂ)) γ (v : J → _) (a : J → _), let u := fun i z => aux_sym_8744 θ.F D (ev (s i) z); (∀ i, Z.aux_sym_5128 Y (u i) ∧ aux_sym_10258 H U (ev (s i) ∘ γ) (v i) (a i)) → Z.AuxStruct76 Y U γ →
    let ρ := fun z => K.aux_sym_4646 fun _ => ∑ i, aux_sym_211 (v i) z * h * (aux_sym_211 (v i) z)ᴴ; ContinuousOn ρ U ∧ (∀ z, 0 ≤ ρ z) ∧
      ∀ T ⊆ U, MeasurableSet T → (Z.aux_sym_3795 Y fun (_ : Fin k) z => ∑ i, u i z) (γ '' T) = ∫⁻ z in T, .ofReal (ρ z)
def auxDef_9708 : Prop := auxDef_11946 → K.auxDef_1415 → K.auxDef_1889 → K.matrixComplexNormDef_3 → K.aux_sym_10643 → Z.mvpolyComplexFilterDef → Z.auxDef_9209 → AuxNs300 → auxDef_13349 → aux_sym_6270
def auxDef_7716 : Prop := auxDef_2564 fun A _ _ _ _ _ p r C s => aux_sym_6058 p (aux_sym_4751 C s 0) → ∃ δ μ, AuxNs5324 (aux_sym_251 p (aux_sym_4751 C s 0)) r δ ∧ idealComplexTendstoDef A p (aux_sym_10448 A p C s) μ
def auxDef_8057 : Prop := auxDef_4962 → aux_sym_9311 → K.aux_sym_605 → K.matrixComplexNormDef_3 → K.aux_sym_10643 → auxDef_7716
def auxDef_6709 : Prop := AuxNs1431 fun {M _ θ _} H => aux_sym_6157 H → auxDef_8334 fun ι _ p _ => ∀ A (s : Fin (M + 1) → aux_sym_360 ι) o μ, (∀ x ∈ aux_sym_1908 p, ev s x ∈ aux_sym_8442 H ∧ ev s x o = 1) → aux_sym_6058 p s → (aux_decl_399 A θ p s).NeBot →
  idealComplexTendstoDef A p (aux_decl_399 A θ p s) μ → ∀ᵐ τ ∂A.P, ∀ O, IsOpen O → (O ∩ aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p)).Nonempty → μ τ O ≠ 0
def auxDef_2555 : Prop := aux_sym_3208 → ringHomComplexDef_57 → auxDef_9379 → auxDef_10264 → auxDef_4962 → ringHomComplexEvalDef_4 → Z.auxDef_6107 → auxDef_144 → auxDef_11963 → auxDef_2474 → complexDerivCompactDef → complexDef_87 → auxDef_10987 → aux_sym_6270 → auxDef_6709
def complexDerivDistDef_8 : Prop := AuxNs1431 fun H => ∀ p r o k, aux_sym_9112 H p r → aux_sym_1303 H o k ≠ 0 → ∃ (c : Fin r → ℂ) (e : ℝ) (γ v a : _), 0 < e ∧ Z.AuxStruct76 (aux_sym_1908 p) (ball c e) γ ∧ aux_sym_10258 H (ball c e) γ v a ∧
  ∀ s ∈ ball c e, Injective (fderiv ℂ v s) ∧ ∀ s' ∈ ball c e, aux_sym_1303 H (v s - v s' + o) k ≠ 0
def auxDef_13914 : Prop := aux_sym_3208 → auxDef_11963 → complexDerivCompactDef → auxDef_10987 → complexDerivDistDef_8
def complexDef_154 : Prop := AuxNs1431 fun {M _ _ _} H => ∀ p r o k, aux_sym_9112 H p r → aux_sym_1303 H o k ≠ 0 → ∃ (U : Set (Fin (r + r) → ℂ)) (Γ : _) (v : Fin 3 → _) (a : Fin 3 → _), K.AuxNs677 U Γ (aux_sym_9779 H o p k) ∧ IsConnected U ∧
  Set.InjOn Γ U ∧ (∀ z ∈ U, Injective (fderiv ℂ Γ z)) ∧ (∀ i, aux_sym_10258 H U (fun z => aux_sym_1945 (Γ z) i) (v i) (a i)) ∧
  (∃ z ∈ U, (aux_sym_211 (v 2) z).rank ≤ r ∧ ∀ ξ, ξ ᵥ* aux_sym_211 (v 0) z = 0 → ξ ᵥ* aux_sym_211 (v 1) z = 0 → ξ = 0) ∧ ∀ g : aux_sym_360 (Fin (M + 1) ⊕ Fin (M + 1)),
    (∀ z ∈ U, eval (Sum.elim (aux_sym_1945 (Γ z) 0) (aux_sym_1945 (Γ z) 1)) g = 0) → ∀ x ∈ aux_sym_1908 p, ∀ x' ∈ aux_sym_1908 p, eval (Sum.elim x x') g = 0
def auxDef_9819 : Prop := V.auxDef_4442 → complexDerivCompactDef → complexDerivDistDef_8 → complexDef_154
def idealComplexFrequentlyDef_2 : Prop := AuxNs1431 fun {M _ _ _} H => ∀ p r k, aux_sym_9112 H p r → aux_sym_1303 H 0 k ≠ 0 → ∃ P : Ideal (aux_sym_360 (Fin 3 × Fin (M + 1))), aux_sym_384 P (r + r) ∧ aux_sym_1908 P = aux_sym_9779 H 0 p k ∧
  aux_sym_6058 P (fun i : Fin (M + 1) × Fin (M + 1) => X (0, i.1) * X (1, i.2)) ∧ ∀ T : Set (Fin (M + 1) → ℂ), (∃ᶠ x in gen p, x ∈ T) → ∃ᶠ x in gen P, aux_sym_1945 x 0 ∈ T ∧ aux_sym_1945 x 1 ∈ T
def auxDef_11040 : Prop := aux_sym_3208 → AuxNs3028 → intermediateFieldComplexAevalDef → auxDef_144 → auxDef_3965 → finrankLinearMapIdealDef → auxDef_6446 → complexDerivCompactDef → auxDef_3369 → complexDef_154 → idealComplexFrequentlyDef_2
def auxDef_13670 (b : ℕ) : Fin 2 ⊕ Fin b → Fin 3 := Sum.elim Fin.castSucc fun _ => 2
def measureIdealComplexDef : Prop := AuxNs1431 fun {M D θ _} H => ∀ p r o k (P : Ideal (aux_sym_360 (Fin 3 × Fin (M + 1)))) (δ : ℕ → ℕ) (μ : Measure (Fin 3 × Fin (M + 1) → ℂ)), aux_sym_9112 H p r → aux_sym_1303 H o k ≠ 0 → aux_sym_384 P (r + r) → aux_sym_1908 P = aux_sym_9779 H o p k →
  let u := fun i (z : Fin 3 × Fin (M + 1) → ℂ) => aux_sym_8744 θ.F D (aux_sym_1945 z i); (∀ i, Z.aux_sym_5128 (aux_sym_1908 P) (u i)) →
  (∀ b, (Z.aux_sym_3795 (aux_sym_1908 P) fun (_ : Fin (r + r)) z => ∑ i, u (auxDef_13670 b i) z) = δ b • μ) → ∃ c : ℝ, ∀ b : ℕ, δ b ≤ c * (b + 1) ^ r
def auxDef_9699 : Prop := aux_sym_3208 → auxDef_144 → finrankLinearMapIdealDef → auxDef_2474 → aux_sym_6270 → complexDef_154 → measureIdealComplexDef
def idealFrequentlyDef : Prop := AuxNs1431 fun {M _ θ _} H => aux_sym_6157 H → ∀ A p r k, aux_sym_9112 H p r → aux_sym_1303 H 0 k ≠ 0 → (∀ ε > 0, ∃ᶠ y in gen p, aux_sym_260 A (aux_decl_458 θ) y < ε) →
  ∃ Q : Ideal (aux_sym_360 (Fin (M + 1))), ∃ j ≤ r, aux_sym_384 Q j ∧ ∀ x ∈ aux_sym_9779 H 0 p k, aux_sym_1945 x 2 ∈ aux_sym_1908 Q
def auxDef_4978 : Prop := aux_sym_3208 → ringHomComplexDef_57 → auxDef_9379 → auxDef_10264 → auxDef_4962 → auxDef_5734 → ringHomComplexEvalDef_4 → aux_sym_7685 → auxDef_144 → auxDef_7716 → complexDef_87 → auxDef_4496 → idealComplexFrequentlyDef_2 → measureIdealComplexDef → idealFrequentlyDef
def finrankSubmoduleIdealDef : Prop := AuxNs1431 fun {M _ _ _} H => ∀ p r k (Q : Ideal (aux_sym_360 (Fin (M + 1)))) j (S : Set (Fin (M + 1) → ℂ)), aux_sym_9112 H p r → aux_sym_1303 H 0 k ≠ 0 → j ≤ r → aux_sym_384 Q j → (∀ x ∈ aux_sym_9779 H 0 p k, aux_sym_1945 x 2 ∈ aux_sym_1908 Q) → AuxNs4790 S → aux_sym_1908 p ⊆ S →
  ∃ (z₀ : _) (L : Submodule ℂ (V.V H)), finrank ℂ L = r ∧ (∀ v ∈ L, aux_sym_1303 H (z₀ + v) ∈ S) ∧ ∃ᶠ y in gen p, y ∈ co ((aux_sym_1303 H <| z₀ + ·) '' L)
def auxDef_13013 : Prop := aux_sym_3208 → V.auxDef_4442 → finrankLinearMapIdealDef → complexDerivCompactDef → complexDerivDistDef_8 → finrankSubmoduleIdealDef
def finrankSubmoduleComplexDef : Prop := AuxNs1431 fun {M _ _ _} H => ∀ (S : Set (Fin (M + 1) → ℂ)) z₀ (L : Submodule ℂ (V.V H)), AuxNs4790 S → (∀ v ∈ L, aux_sym_1303 H (z₀ + v) ∈ S) → dim S ≤ finrank ℂ L + 1 → aux_sym_9324 H L
def auxDef_449 : Prop := auxDef_4220 → V.auxDef_10271 → V.auxDef_4442 → V.auxDef_10196 → complexDerivCompactDef → finrankSubmoduleComplexDef
def auxDef_2864 : Prop := AuxNs1431 fun {_ _ θ _} H => ∀ A z₀ L, aux_sym_9324 H L → (∀ ε > 0, ∃ v ∈ L, aux_sym_260 A (aux_decl_458 θ) (aux_sym_1303 H (z₀ + v)) < ε) → ∃ v ∈ L, V.aux_sym_9152 H (z₀ + v)
def auxDef_4504 : Prop := aux_decl_241 → aux_sym_7685 → V.linearMapComplexDef_29 → V.auxDef_10560 → auxDef_3720 → complexExpDef_18 → auxDef_13349 → auxDef_9049 → auxDef_4496 → auxDef_2864
def finrankSubmoduleComplexDef_7 : Prop := AuxNs1431 fun {_ _ θ _} H => aux_sym_6157 H → ∀ A S, S ⊆ aux_sym_8442 H → AuxNs4790 S → complexDef_386 A θ S →
  ∃ (z₀ : V.V H) (L : Submodule ℂ (V.V H)), V.aux_sym_9152 H z₀ ∧ aux_sym_9324 H L ∧ dim S = finrank ℂ L + 1 ∧ S = co ((aux_sym_1303 H <| z₀ + ·) '' L)
def auxDef_10689 : Prop := aux_sym_7685 → auxDef_144 → complexFrequentlyAevalDef_2 → auxDef_3369 → idealFrequentlyDef → finrankSubmoduleIdealDef → finrankSubmoduleComplexDef → auxDef_2864 → finrankSubmoduleComplexDef_7

def auxDef_7589 : Prop := auxDef_10688 fun H _ _ _ _ x e => auxDef_250 (aux_sym_9569 H 0 x) ⊆ aux_sym_8442 H ∧ ∀ i, aux_sym_9507 (Set.range (aux_sym_9569 H 0 x)) {x i / ∏ j, x (e j) ^ H.χ i j}
def auxDef_11844 : Prop := aux_sym_3208 → AuxNs3028 → auxDef_3965 → complexFrequentlyAevalDef_2 → complexDerivCompactDef → auxDef_3369 → auxDef_7589
def complexEventuallyDef_2 : Prop := auxDef_10688 fun {_ _ θ _} H A _ _ _ x _ => ∀ J, aux_sym_9507 (Set.range (aux_decl_188 H J x)) (Set.range x) → ∀ ε > 0, ∃ δ > 0, ∀ᶠ y in gen (aux_sym_407 ℂ x), aux_sym_260 A (aux_decl_458 θ) (aux_decl_188 H J y) < δ → aux_sym_260 A (aux_decl_458 θ) y < ε
def auxDef_4070 : Prop := aux_sym_3208 → auxDef_9379 → intermediateFieldComplexAevalDef → auxDef_5734 → aux_sym_7685 → auxDef_144 → complexExpDef_18 → complexEventuallyDef_2
def complexFrequentlyFinsetDef : Prop := auxDef_10688 fun {M _ _ _} H A _ _ _ x e => ∀ (J : Finset (Fin H.t)) N (k : Type) [Field k] [Algebra ℂ k] (y : Option (Fin N) × Fin (M + 1) → k), aux_sym_9507 (Set.range (aux_decl_188 H J x)) (Set.range x) →
  (∀ i, aux_sym_407 ℂ (aux_sym_1945 y i) = aux_sym_407 ℂ x ∧ aux_sym_9569 H 0 (aux_sym_1945 y i) = aux_sym_9569 H 0 (aux_sym_1945 y none)) →
  AlgebraicIndependent (adjoin ℂ (Set.range (aux_sym_1945 y none))) (fun i : Fin N × J => y (some i.1, e i.2) / y (none, e i.2)) →
    ∀ ε > 0, ∃ᶠ z in gen (aux_sym_407 ℂ y), ∀ i j, A.h ![z (some i, e j), z (none, e j)] < ε
def auxDef_7217 : Prop := aux_sym_3208 → AuxNs3028 → integrableIntegralMatrixDef → auxDef_595 → aux_sym_7685 → auxDef_144 → complexDerivCompactDef → complexExpDef_18 → complexEventuallyDef_2 → complexFrequentlyFinsetDef
def complexFinsetProdDef_7 : Prop := auxDef_10688 fun H _ _ _ _ x e => ∀ J : Finset (Fin H.t), let a := Set.range (aux_sym_9569 H 0 x); adjoin ℂ (Set.range x) = ⊤ → AlgebraicIndependent (adjoin ℂ a) (fun j : J => x (e j)) →
  aux_sym_9507 (a ∪ (x ∘ e) '' J) (Set.range x) → ∀ k ∉ J, ∃ n : Fin H.t → ℤ, n k ≠ 0 ∧ (∀ j ∉ J, j ≠ k → n j = 0) ∧ aux_sym_9507 a {∏ j, x (e j) ^ n j}
def auxDef_6102 : Prop := auxDef_144 → complexFrequentlyAevalDef → algHomDef_239 → prodDef_50 → complexFrequentlyFinsetDef → complexFinsetProdDef_7
def eventuallyFilterDef_7 : Prop := AuxNs1431 fun {_ _ θ B} H => ∀ τ : AuxNs120, ∃ c : ℝ, ∀ x ∈ (τ ∘ ·) '' B, ∀ j, let y := fun l : ℕ => (ev (aux_sym_8248 τ θ.F))^[l] x
  (∀ l, aux_sym_9569 H 0 (y l) ≠ 0 ∧ aux_sym_9569 H (Pi.single j 1) (y l) ≠ 0) → (∀ᶠ l : ℕ in atTop, |aux_sym_6360 H j (y l)| ≤ l ^ 2) → |aux_sym_6360 H j x| ≤ c
def auxDef_6704 : Prop := aux_sym_3208 → ringHomComplexDef_57 → auxDef_2037 → V.auxDef_10560 → auxDef_6446 → complexFrequentlyAevalDef_2 → complexDerivCompactDef → auxDef_1299 → eventuallyFilterDef_7
def complexDef_211 : Prop := auxDef_10688 fun {_ _ θ _} H A _ _ _ x _ => ∀ μ, idealComplexTendstoDef A (aux_sym_407 ℂ x) (aux_decl_399 A θ (aux_sym_407 ℂ x) X) μ → ∀ᵐ τ ∂A.P, ∃ c : ℝ, ∀ᵐ z ∂μ τ,
  aux_sym_9569 H 0 z ≠ 0 ∧ ∀ j, aux_sym_9569 H (Pi.single j 1) z ≠ 0 ∧ |aux_sym_6360 H j z| ≤ c
def auxDef_9296 : Prop := aux_sym_3208 → ringHomComplexDef_57 → integrableIntegralMatrixDef → aux_decl_241 → aux_sym_7685 → auxDef_144 → V.auxDef_10560 → idealEventuallyFilterDef_2 → complexDerivCompactDef → eventuallyFilterDef_7 → complexDef_211
def auxDef_9806 : Prop := auxDef_10688 fun {M _ θ _} H A _ _ _ x _ => aux_sym_6157 H → ∀ (κ : Type) [Fintype κ] (α β : κ → aux_sym_360 (Fin (M + 1))) k μ, aeval x (β k) ≠ 0 →
  aux_sym_9507 (Set.range (aux_sym_9569 H 0 x)) (Set.range fun i => aeval x (Sum.elim α β i) / aeval x (β k)) → idealComplexTendstoDef A (aux_sym_407 ℂ x) (aux_decl_399 A θ (aux_sym_407 ℂ x) X) μ →
  (∀ᵐ τ ∂A.P, ∃ c : ℝ, ∀ᵐ z ∂μ τ, ‖ev (aux_sym_8248 τ α) z‖ ≤ c * ‖ev (aux_sym_8248 τ β) z‖) → idealNormDef_2 (aux_sym_407 ℂ x) α β
def auxDef_2545 : Prop := aux_sym_3208 → AuxNs3028 → auxDef_9379 → intermediateFieldComplexAevalDef → auxDef_2013 → aux_sym_7685 → auxDef_144 → auxDef_6446 → complexFrequentlyAevalDef_2 → complexDerivCompactDef → complexExpDef_18 → auxDef_7716 → auxDef_6709 → auxDef_7589 → auxDef_9806
def aux_sym_2739 : Prop := auxDef_10688 fun H _ _ _ _ x e => aux_sym_6157 H → ∀ n : Fin H.t → ℤ, aux_sym_9507 (Set.range (aux_sym_9569 H 0 x)) {∏ j, x (e j) ^ n j} →
  ∃ c : ℝ, ∀ y ∈ aux_sym_1908 (aux_sym_407 ℂ x), (∀ j, y (e j) ≠ 0) → ∑ j, n j * aux_sym_6360 H j y ≤ c
def auxDef_8628 : Prop := aux_sym_3208 → auxDef_9379 → intermediateFieldComplexAevalDef → aux_sym_7685 → auxDef_144 → auxDef_7716 → auxDef_7589 → complexDef_211 → auxDef_9806 → aux_sym_2739
def auxDef_4329 : Prop := auxDef_10688 fun H _ _ _ _ x e => aux_sym_6157 H → ∀ z₀ (L : Submodule ℂ (V.V H)) (n : Fin H.t → ℤ), (∀ v ∈ L, aux_sym_1303 H (z₀ + v) ∈ auxDef_250 (aux_sym_9569 H 0 x)) → aux_sym_9507 (Set.range (aux_sym_9569 H 0 x)) {∏ j, x (e j) ^ n j} →
  ∃ (h : V.V H →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ᶠ y in gen (aux_sym_407 ℂ x), ∀ v ∈ L, ∀ (u : V.U H) (c : ℂ), y = c • H.Φ (z₀ + v, u) → exp (∑ j, n j * u j - h v) ∈ G
def auxDef_4757 : Prop := aux_sym_3208 → AuxNs3028 → V.aux_sym_4436 → polyAlgHomComplexDef_4 → aux_sym_5368 → complexFrequentlyAevalDef_2 → complexDerivCompactDef → auxDef_1299 → aux_sym_2739 → auxDef_4329
def auxDef_6581 : Prop := AuxNs1431 fun {M _ _ _} H => ∀ z₀ L (T : Set (Fin (M + 1) → ℂ)) (R : Set (V.V H × V.U H)), aux_sym_9324 H L → IsClosed R → (∀ y ∈ T, (∃ v ∈ L, ∃ u, ∃ c : ℂ, y = c • H.Φ (z₀ + v, u)) ∧
  ∀ v ∈ L, ∀ u (c : ℂ), y = c • H.Φ (z₀ + v, u) → (v, u) ∈ R) → ∀ p, H.Φ p ∈ closure T → ∃ v ∈ L, ∃ u, ∃ c : ℂ, H.Φ p = c • H.Φ (z₀ + v, u) ∧ (v, u) ∈ R
def auxDef_12563 : Prop := V.auxDef_10560 → complexDerivCompactDef → auxDef_6581
def auxDef_8262 : Prop := auxDef_10688 fun H _ _ _ _ x e => ∀ z₀ (L : Submodule ℂ (V.V H)) (J : Finset (Fin H.t)), auxDef_250 (aux_sym_9569 H 0 x) = co ((aux_sym_1303 H <| z₀ + ·) '' L) →
  AlgebraicIndependent (adjoin ℂ (Set.range (aux_sym_9569 H 0 x))) (fun j : J => x (e j)) → ∀ T ∈ gen (aux_sym_407 ℂ x), ∃ O : Set (V.V H × V.U H), IsOpen O ∧ (∃ p ∈ O, p.1 ∈ L) ∧
    ∀ p ∈ O, p.1 ∈ L → ∃ (u : V.U H) (c : ℂ), (∀ j ∈ J, u j = p.2 j) ∧ c • H.Φ (z₀ + p.1, u) ∈ T
def auxDef_4338 : Prop := aux_sym_3208 → AuxNs3028 → V.auxDef_10560 → complexFrequentlyAevalDef_2 → complexDerivCompactDef → auxDef_8262
def auxDef_11570 : Prop := auxDef_10688 fun {_ _ θ _} H _ _ _ _ x _ => ∀ J z₀ (u₀ u₁ : V.U H) (L : Submodule ℂ (V.V H × V.U H)), aux_sym_9507 (Set.range (aux_decl_188 H J x)) (Set.range x) → H.Φ (z₀, u₁) ∈ θ.aux_decl_996 → (∀ j ∈ J, u₀ j = u₁ j) →
  (∀ v ∈ L, H.Φ ((z₀, u₀) + v) ∈ auxDef_250 x) → auxDef_7163 {y | ∃ v ∈ L, ∃ c : ℂ, y = c • H.Φ ((z₀, u₀) + v)} (auxDef_250 x) → dim (auxDef_250 x) = finrank ℂ L + 1 → H.Φ (z₀, u₀) ∈ θ.aux_decl_996
def auxDef_12626 : Prop := aux_sym_3208 → integrableIntegralMatrixDef → aux_decl_241 → aux_sym_9258 → aux_sym_7685 → V.auxDef_10560 → complexFrequentlyAevalDef_2 → complexExpDef_18 → complexEventuallyDef_2 → auxDef_11570
def finrankSubmoduleLinearMapDef_5 : Prop := auxDef_10688 fun H _ _ _ _ x e => aux_sym_6157 H → adjoin ℂ (Set.range x) = ⊤ → ∃ (z₀ : V.V H) (L : Submodule ℂ (V.V H)) (J : Finset (Fin H.t)) (n : Fin H.t → Fin H.t → ℤ) (h : Fin H.t → V.V H →ₗ[ℂ] ℂ) (G : Set ℂ), V.aux_sym_9152 H z₀ ∧ aux_sym_9324 H L ∧
  auxDef_250 (aux_sym_9569 H 0 x) = co ((aux_sym_1303 H <| z₀ + ·) '' L) ∧ AlgebraicIndependent (adjoin ℂ (Set.range (aux_sym_9569 H 0 x))) (fun j : J => x (e j)) ∧ aux_sym_9507 (Set.range (aux_decl_188 H J x)) (Set.range x) ∧
  dim (auxDef_250 x) = finrank ℂ L + J.card + 1 ∧ G.Finite ∧ (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) ∧ ∀ᶠ y in gen (aux_sym_407 ℂ x), (∃ v ∈ L, ∃ u, ∃ c : ℂ, y = c • H.Φ (z₀ + v, u)) ∧
    ∀ v ∈ L, ∀ u (c : ℂ), y = c • H.Φ (z₀ + v, u) → ∀ k ∉ J, exp (∑ j, n k j * u j - h k v) ∈ G
def auxDef_2383 : Prop := aux_sym_3208 → AuxNs3028 → aux_sym_7685 → auxDef_144 → complexFrequentlyAevalDef_2 → complexDerivCompactDef → complexExpDef_18 → finrankSubmoduleComplexDef_7 → auxDef_7589 → complexFinsetProdDef_7 → auxDef_4329 → finrankSubmoduleLinearMapDef_5
def finrankComplexDef : Prop := AuxNs1431 fun {_ _ θ B} H => aux_sym_6157 H → ∀ A S, AuxNs4790 S → S ⊆ B → (∃ p, H.Φ p ∈ S) → complexDef_386 A θ S → H.AuxNs219 S ∧
  ∃ 𝒜 : Set (AffineSubspace ℂ (V.V H × V.U H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def auxDef_11335 : Prop := aux_sym_3208 → auxDef_2037 → aux_sym_8642 → auxDef_5738 → V.auxDef_10271 → V.auxDef_4442 → V.auxDef_10560 → aux_sym_7685 → auxDef_144 → finrankSubmoduleLinearMapDef_4 → complexFrequentlyAevalDef_2 → complexDerivCompactDef → auxDef_6581 → auxDef_8262 → auxDef_11570 → finrankSubmoduleLinearMapDef_5 → finrankComplexDef
end aux_sym_10601.T
