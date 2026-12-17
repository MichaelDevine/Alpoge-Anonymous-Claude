import Proofs.MvPolynomial.MvpolyPolyPowerSeries21
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomPrime2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix36
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162
open Matrix aux_sym_6671.aux_sym_4504 Filter Topology
open aux_sym_7836 (AuxNs5604 AuxNs34 Eqv aux_sym_3395 AuxNs781 aux_sym_83 aux_sym_225)
section
variable {D : AuxStruct54} (s : AuxStruct242)
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ}
def auxDef_12433 : Prop := auxDef_3111 → coprimeFinsetCardDef → auxDef_6037
def powerSeriesIdealRingHomDef_2 : Prop := AuxNs6407 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e _ => ∀ (R : Type) [CommRing R] (a : AuxStruct76 e.s.N e.s.m R) (x : R →+* e.w.V) (Z : aux_sym_3583 e.s.N e.w.V),
  a.AuxNs149 p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ aux_sym_9970 e.toAuxStruct242 a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, aux_sym_6522 e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      AuxNs6441 e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
variable [Fact p.Prime] {e : aux_sym_6649 D C p}
def auxDef_4198 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 15)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => (∀ P : aux_sym_3628 e, P.AuxNs149 → ∃ k y E, ∀ M, aux_sym_8586 M k P y E) ∧
  (∀ M k (P : aux_sym_3628 e) y E, AuxNs34 p M → aux_sym_8586 M k P y E →
    (∀ y' E', aux_sym_8586 M k P y' E' ↔ ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_47 γ y ∧ E' * AuxNs6498.aux_decl_38 (aux_sym_5088 γ) = E) ∧
    (∀ Q, aux_sym_22 P Q → Q.AuxNs149 → ∃ y' E', aux_sym_8586 M k Q y' E') ∧ ∀ j Q k' y' E', aux_sym_8306 (p ^ j) P Q → aux_sym_8586 M k' Q y' E' →
      ∃ α ∈ aux_sym_4240 D j M (k' * k⁻¹), y' = AuxNs6498.aux_sym_79 α y ∧ E' * AuxNs6498.aux_decl_38 α = E) ∧
  ∀ (P : aux_sym_3628 e) h, aux_sym_10258 P h → (∀ M k y E, aux_sym_8586 M k P y E → AuxNs30 e.toAuxStruct242 (h⁻¹ * E) 0 y) ∧ ∀ Z, aux_sym_10453 e 1 Z →
    (∃ Q, AuxNs11 P h Z Q) ∧ ∀ Q, AuxNs11 P h Z Q → aux_sym_10258 Q (h * ex e.H Z) ∧ ∀ Q', AuxNs11 P h Z Q' → aux_sym_4504.Eq Q Q'
def ringHomAlgHomDef_30 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 15)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ C p _} e _ => ∀ M k (P : aux_sym_3628 e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), AuxNs34 p M →
  aux_sym_6738 P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, AuxNs6498.AuxStruct9 c i f₀ → ∀ κ f, AuxNs781 C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, aux_sym_22 P Q →
      aux_sym_6738 Q c (ev.toRingHom.comp F) h' → aux_sym_8586 M k Q y E → AuxNs6498.AuxStruct76 e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def powerSeriesAlgHomDef : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 16)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ C p _} e _ => ∀ M k (P : aux_sym_3628 e) h y E Z w, AuxNs34 p M → aux_sym_10258 P h → aux_sym_8586 M k P y E → aux_sym_10453 e 1 Z →
  aux_sym_5109 e.toAuxStruct242 (h⁻¹ * E) Z w → ∃ i, AuxNs6498.AuxStruct76 e.w C i y ∧ ∀ κ f, AuxNs781 C e.v M κ f → ∃ S : PowerSeries e.w.V,
    aux_decl_553 (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      AuxNs11 P h ((ev .X).1 • Z) Q → aux_sym_8586 M k Q y' E' → AuxNs6498.AuxStruct76 e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def auxDef_9310 : Prop := aux_sym_4504.auxDef_6625 → auxDef_715 → ringHomDef_30 → complexAnalyticNhdsDef_3 → auxDef_3111 → mvpolyPolyComplexDef_4 → powerSeriesRingHomComplexDef_3 → powerSeriesRingHomComplexDef_2 → powerSeriesIdealRingHomDef_2 → ringHomAlgHomDef_9 → auxDef_4198 → ringHomAlgHomDef_30 → powerSeriesAlgHomDef
def ringHomDef_121 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 15)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e _ => ∀ Λ (P : aux_sym_3628 e) (Δ : AuxNs444 Λ P), (aux_sym_10258 P (e.C Δ.h) → ∃ ev, Δ.aux_sym_7508 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.aux_sym_7508 ρ U ev g → aux_sym_10258 U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, aux_sym_10453 e 1 Z → AuxNs11 U g Z Q → Z ∈ aux_sym_8722 e.toAuxStruct242 Λ →
    ∃ aux_sym_6025 g', Δ.aux_sym_7508 ρ Q aux_sym_6025 g') ∧ ∀ (B : ℕ) (aux_sym_6025 : _ →+* e.w.V), 0 < B → (∀ x, aux_sym_6025 (.C x) = e.ι x) →
      (∀ i, e.v.ν (aux_sym_6025 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', AuxNs1402 e.H e.μ Λ Z ∧ aux_sym_10453 e B Z ∧ AuxNs11 U g Z Q ∧ Δ.aux_sym_7508 ρ Q aux_sym_6025 g')
def auxDef_8325 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 17)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D C p _} e _ => ∀ M k Λ (P : aux_sym_3628 e) (Δ : AuxNs444 Λ P) ρ U ev g y E U' aux_sym_6025 g' y' E', AuxNs34 p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.aux_sym_7508 ρ U ev g → aux_sym_8586 M k U y E → Δ.aux_sym_7508 ρ U' aux_sym_6025 g' → aux_sym_8586 M k U' y' E' →
  (∀ S, aux_sym_2902.aux_sym_995 D M S → aux_sym_1905 e.toAuxStruct242 Λ (g⁻¹ * E) S → aux_sym_1905 e.toAuxStruct242 Λ (g'⁻¹ * E') S) ∧ ∀ κ f, AuxNs781 C e.v M κ f →
    (∀ m, aux_sym_83 D f y m → aux_decl_53 C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, AuxNs1402 e.H e.μ Λ Z → aux_sym_10453 e B Z →
      AuxNs11 U g Z Q → aux_sym_8586 M k Q x F → aux_decl_53 C e.v κ f x ≤ p ^ (-A)) → aux_decl_53 C e.v κ f y' ≤ ρ ^ (A / B)
def auxDef_12742 : Prop := aux_sym_4504.auxDef_6625 → complexAnalyticNhdsDef_3 → auxDef_3111 → ringHomAlgHomDef_9 → auxDef_4198 → ringHomAlgHomDef_30 → powerSeriesAlgHomDef → ringHomDef_121 → auxDef_8325
def auxDef_6735 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 17)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : aux_sym_3628 e) h h' y E y' E' d α Z x F x' F', AuxNs34 p M → aux_sym_10258 U h → aux_sym_10258 U' h' →
  aux_sym_8586 M k U y E → aux_sym_8586 M k' U' y' E' → AuxNs6498.aux_sym_10430 D D d α → y' = AuxNs6498.aux_sym_79 α y → E' * AuxNs6498.aux_decl_38 α = E → aux_sym_10453 e 2 Z → aux_sym_10453 e 2 ((h'⁻¹ * h) *ᵥ Z) →
  AuxNs11 U h Z Q → AuxNs11 U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → aux_sym_8586 M k Q x F → aux_sym_8586 M k' Q' x' F' →
    ∃ γ ∈ D.aux_sym_5807 M, ∃ γ' ∈ D.aux_sym_5807 M, x' = aux_sym_47 γ' (AuxNs6498.aux_sym_79 α (aux_sym_47 γ x))
def auxDef_9932 : Prop := complexAnalyticNhdsDef_3 → auxDef_3111 → ringHomAlgHomDef_9 → auxDef_4198 → powerSeriesAlgHomDef → auxDef_6735
def auxDef_12219 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 18)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D C p _} e c => ∀ M k k' Λ (P P' : aux_sym_3628 e) (Δ : AuxNs444 Λ P) (Δ' : AuxNs444 Λ P') (r j a : ℕ) A U U' A' h_step_44703 h_step_48971 h_step_22682
  h_step_12162 g₁ g₂ g₃ g₄ y E y' E', AuxNs34 p M → 0 < r → aux_sym_5258 C e.v j a → Δ.aux_sym_7508 (p ^ (-1 / r : ℝ)) A h_step_44703 g₁ → Δ.aux_sym_7508 (p ^ (-1 / r : ℝ)) U h_step_48971 g₂ →
  Δ'.aux_sym_7508 (p ^ (-1 / r : ℝ)) U' h_step_22682 g₃ → Δ'.aux_sym_7508 (p ^ (-1 / r : ℝ)) A' h_step_12162 g₄ → aux_sym_8306 (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → aux_sym_8586 M k A y E → aux_sym_8586 M k' A' y' E' → ∀ κ f m, AuxNs781 C e.v M κ f → aux_sym_83 D f y m →
    ∃ β ∈ aux_sym_4240 D j M (k * k'⁻¹), aux_decl_53 C e.v κ f (AuxNs6498.aux_sym_79 β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def auxDef_4197 : Prop := aux_sym_4504.auxDef_6625 → complexAnalyticNhdsDef_3 → auxDef_13684 → auxDef_4198 → ringHomDef_121 → auxDef_8325 → auxDef_6735 → auxDef_12219
def auxDef_4961 : Prop := aux_sym_4504.auxDef_6625 → auxDef_9384 → auxDef_715 → complexAnalyticNhdsDef_3 → auxDef_13910 → auxDef_6952 → eventuallyNhdsDef_12 → auxDef_13684 → auxDef_4198 → ringHomDef_121 → auxDef_8325 → auxDef_12219 → primeDef_134 → auxDef_13807
end aux_sym_6671.aux_sym_5162
