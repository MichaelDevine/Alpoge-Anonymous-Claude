import Proofs.Scheme.SchemeIntermediateFieldNumberField38
import Proofs.Scheme.SchemeMvpolyRingHomDefs

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671 Filter Topology Metric MvPolynomial AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_5591 mvpolyComplexDistDef_12 aux_sym_6188)
open aux_sym_9078.F (aux_sym_4243 mvpolyComplexCoeffDef_14 aux_sym_4014)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace AuxNs6218
variable {g r : ℕ} {B : AuxNs6218 g}
def aux_sym_192 (γ : aux_sym_9078.aux_sym_5458 (g + r)) (δ : aux_sym_5527 B.D.n) (x : B.P r) : B.P r := (aux_sym_9078.aux_sym_47 γ.1 x.1, aux_sym_47 δ x.2)
def aux_decl_368 (x : B.P r) : aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n → ℂ := Sum.elim (aux_sym_2832.aux_sym_261 x.1) (B.D.co B.D.y₀ x.2)
def aux_decl_380 (W : Set (B.P r)) (x : B.P r) : Submodule ℂ (aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n → ℂ) := Submodule.span ℂ
  {Δ | ∃ β : ℂ → B.P r, β 0 = x ∧ (∀ᶠ t in 𝓝 0, β t ∈ W) ∧ HasDerivAt (fun t => aux_decl_368 (β t)) Δ 0}
def aux_sym_22 (P : aux_sym_5527 B.E.n) (a : B.D.AuxNs3719) (c : ℝ) (x : B.P r) : Prop := aux_sym_2832.auxDef_12497 c x.1 ∧ x.2 ∈ a.set ∧ B.E.aux_sym_22 P c (B.aux_decl_311 x)
def up (B : AuxNs6218 g) {E' : AuxStruct54} {e' : Fin B.aux_sym_9779.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : aux_sym_2902.auxDef_688 e') : AuxNs6218 g := ⟨B.E, B.aux_sym_9779, E', B.ρ, B.π, e', B.aux_sym_10830, h⟩
def aux_sym_9112 (l : B.L r) (h_step_15204 : aux_sym_9078.Lie (g + r)) (t : aux_sym_3583 B.E.n ℤ) (x : B.P r) (x' : aux_sym_3628 (g + r) × aux_sym_3583 B.E.n ℝ) : Prop :=
  aux_sym_5787 l x ∧ x'.1 ∈ aux_sym_2832.aux_sym_179 l.1 x.1 ∧ aux_sym_2832.aux_sym_7570 h_step_15204 x'.1 ∧ x'.2 ∈ B.E.aux_sym_179 l.2 (B.aux_decl_311 x) ∧ aux_sym_2902.AuxNs2409 B.E l.2 t x'.2
end AuxNs6218
def auxDef_8165 (Q : ∀ (g _r : ℕ), AuxNs6218 g → Prop) : Prop := ∀ g r B, Q g r B

def auxDef_7238 : Prop := ∀ g (D : AuxStruct54), ∃ B : AuxNs6218 g, B.D = D
def auxDef_4049 : Prop := aux_sym_2902.auxDef_2564 fun g D ρ π => (∀ U, D.Sub U → ∃ 𝔥 : aux_sym_9078.Lie g, aux_sym_9078.auxDef_7669 𝔥 ∧ U = 𝔥.toSubmodule.comap ρ) ∧
  ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, D.aux_decl_364 (π τ) = (aux_sym_9078.aux_decl_364 τ).toSubmodule.comap ρ ∧ ∀ 𝔥 : aux_sym_9078.Lie g, aux_sym_9078.auxDef_7669 𝔥 →
    (aux_sym_9078.aux_sym_5787 𝔥 τ ↔ D.aux_sym_5787 (𝔥.toSubmodule.comap ρ) (π τ)) ∧ π '' aux_sym_9078.aux_sym_179 𝔥 τ = D.aux_sym_179 (𝔥.toSubmodule.comap ρ) (π τ) ∧
      aux_sym_9078.aux_sym_5355 𝔥 τ = D.aux_sym_5355 (𝔥.toSubmodule.comap ρ) (π τ)
def auxDef_6380 : Prop := auxDef_8165 fun g r B => (∀ γ, aux_sym_2832.AuxNs3229 γ → ∀ δ ∈ B.D.aux_sym_5807 3, ∃ η, aux_sym_6671.auxDef_4889 B.E.L B.E.y₀ η ∧
    (aux_sym_9078.AuxNs1940 3 (aux_sym_2832.aux_sym_8626 γ.1) 1 ∨ aux_sym_9078.AuxNs1940 3 (aux_sym_2832.aux_sym_8626 γ.1) (-1) → η ∈ B.E.aux_sym_5807 3) ∧
    (∀ x ∈ B.X r, aux_sym_192 γ δ x ∈ B.X r ∧ B.aux_decl_311 (aux_sym_192 γ δ x) = aux_sym_47 η (B.aux_decl_311 x)) ∧ ∀ l : B.L r, ∃ l' : B.L r, aux_sym_9078.aux_sym_8668 (aux_sym_9078.aux_sym_345 γ.1) l.1 l'.1 ∧
      l'.2 = l.2.map (aux_sym_5088 η).mulVecLin ∧ (∀ N, aux_sym_1601 l N → aux_sym_1601 l' N) ∧ ∀ x, aux_sym_5787 l x → aux_sym_5787 l' (aux_sym_192 γ δ x) ∧
        (aux_sym_7570 l x → aux_sym_7570 l' (aux_sym_192 γ δ x)) ∧ aux_sym_192 γ δ '' aux_sym_179 l x = aux_sym_179 l' (aux_sym_192 γ δ x) ∧ aux_sym_5355 l' (aux_sym_192 γ δ x) = aux_sym_5355 l x ∧
        ∀ 𝔲, l = aux_sym_2974 𝔲 x → l' = aux_sym_2974 𝔲 (aux_sym_192 γ δ x)) ∧
  ∀ η ∈ B.E.aux_sym_5807 3, ∃ γ : aux_sym_9078.aux_sym_5458 (g + r), aux_sym_2832.AuxNs3229 γ ∧ ∃ δ ∈ B.D.aux_sym_5807 3, ∀ x ∈ B.X r, B.aux_decl_311 (aux_sym_192 γ δ x) = aux_sym_47 η (B.aux_decl_311 x)
def auxDef_3978 : Prop := auxDef_8165 fun _ r B => ∃ (c : ℝ) (F : Set (aux_sym_5527 B.E.n × B.D.AuxNs3719)), 0 < c ∧ F.Finite ∧
  ∀ x ∈ B.X r, ∃ γ, aux_sym_2832.AuxNs3229 γ ∧ ∃ δ ∈ B.D.aux_sym_5807 3, ∃ p ∈ F, aux_sym_22 p.1 p.2 c (aux_sym_192 γ δ x)
def auxDef_7684 : Prop := complexDef_190 fun _ r _ _ B _ _ θ => ∀ W, aux_sym_2902.aux_sym_995 B.E 3 W → aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) {x ∈ B.X r | B.aux_decl_311 x ∈ W}
def ringHomComplexDef_7 (S : aux_sym_10109) : Prop := complexDef_642 S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', aux_sym_9078.F.AuxNs39 (B.X r) θ σ x x') ∧ ∀ x', aux_sym_9078.F.AuxNs39 (B.X r) θ σ x x' → ∃ u, (S.C B.E).AuxNs1714 σ (B.aux_decl_311 x) (B.aux_decl_311 x') u

def finrankDef_40 : Prop := auxDef_8165 fun g r B => (∀ 𝔲, aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲 → ∀ x ∈ B.X r, aux_sym_7570 (aux_sym_2974 𝔲 x) x ∧ aux_sym_5787 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) x ∧
    aux_sym_5355 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) x = Module.finrank ℚ 𝔲 ∧ aux_sym_5355 (aux_sym_2974 𝔲 x) x + aux_sym_9078.sd (aux_sym_2832.aux_sym_358 x.1) = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 𝔲 x.1) x.1 + B.E.sd (B.aux_decl_311 x)) ∧
  ∀ (l : B.L r) x, (aux_sym_7570 l x → aux_sym_5787 l x ∧ ∀ z, z ∈ aux_sym_179 l x ↔ aux_sym_7570 l z) ∧ (aux_sym_5787 l x → x ∈ aux_sym_179 l x ∧ aux_sym_179 l x ⊆ B.X r ∧
    (∀ z ∈ aux_sym_179 l x, aux_sym_5787 l z ∧ aux_sym_179 l z = aux_sym_179 l x ∧ aux_sym_5355 l z = aux_sym_5355 l x ∧ ∀ 𝔲, aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 →
      aux_sym_5355 (aux_sym_2974 𝔲 z) z + aux_sym_5355 (l ⊓ aux_sym_2974 𝔲 x) x ≤ aux_sym_5355 (aux_sym_2974 𝔲 x) x + aux_sym_5355 l x) ∧
    ∀ k, aux_sym_5787 k x → aux_sym_5787 (l ⊓ k) x ∧ aux_sym_179 (l ⊓ k) x = aux_sym_179 l x ∩ aux_sym_179 k x ∧ aux_sym_5355 (l ⊓ k) x ≤ aux_sym_5355 l x ∧
      (aux_sym_179 l x ⊆ aux_sym_179 k x ↔ aux_sym_5355 l x ≤ aux_sym_5355 (l ⊓ k) x))
def convexMvpolyDetDef : Prop := auxDef_8165 fun g r B => ∀ (l : B.L r) x, aux_sym_5787 l x → (∃ (Ω : Set (Fin (aux_sym_5355 l x) → ℂ)) (Φ : (Fin (aux_sym_5355 l x) → ℂ) → B.P r),
    IsOpen Ω ∧ Convex ℝ Ω ∧ 0 ∈ Ω ∧ Φ 0 = x ∧ Φ '' Ω = aux_sym_179 l x ∧ AnalyticOnNhd ℂ (fun w => aux_decl_368 (Φ w)) Ω ∧
    (∀ w ∈ Ω, Function.Injective (fderiv ℂ (fun w => aux_decl_368 (Φ w)) w)) ∧
    ∃ (Ξ : Fin (aux_sym_5355 l x) → aux_sym_3628 (g + r)) (b : Fin (aux_sym_5355 l x) → aux_sym_3583 B.D.n ℂ), ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔
      (∃ k : aux_sym_3628 (g + r), k.det ≠ 0 ∧ aux_sym_9078.aux_sym_1179 z.1 * k = aux_sym_2832.aux_sym_7649 x.1 * fromRows 1 (∑ i, w i • Ξ i)) ∧ B.D.co x.2 z.2 = ∑ i, w i • b i) ∧
  Module.finrank ℂ (aux_decl_380 (aux_sym_179 l x) x) = aux_sym_5355 l x ∧ (∀ k, aux_sym_5787 k x → aux_decl_380 (aux_sym_179 (l ⊓ k) x) x = aux_decl_380 (aux_sym_179 l x) x ⊓ aux_decl_380 (aux_sym_179 k x) x) ∧
  ∃ 𝒬 : Set (MvPolynomial (aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n) ℂ), (∀ P ∈ 𝒬, ∀ z ∈ aux_sym_179 l x, eval (aux_decl_368 z) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (aux_decl_368 x + t • Δ) P) 0 = 0) → Δ ∈ aux_decl_380 (aux_sym_179 l x) x
def complexEventuallyNhdsDef_6 : Prop := auxDef_8165 fun _ r B => ∀ (κ : Type) [Fintype κ] (Ω : Set (κ → ℂ)) (β : (κ → ℂ) → B.P r) (𝒳 : Set (Set (B.P r))),
  IsOpen Ω → IsConnected Ω → AnalyticOnNhd ℂ (fun w => aux_decl_368 (β w)) Ω → β '' Ω ⊆ B.X r → 𝒳.Countable →
  (∀ Z ∈ 𝒳, ∃ l x, aux_sym_5787 l x ∧ Z = aux_sym_179 l x) → (∃ w ∈ Ω, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ Z ∈ 𝒳, β '' Ω ⊆ Z
def auxDef_13348 : Prop := auxDef_8165 fun g r B => (∀ (l : B.L r) x, aux_sym_5787 l x → ∃ N, aux_sym_1601 l N) ∧ ∀ P a (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (B.L r),
  𝒩.Finite ∧ ∀ l x, aux_sym_22 P a c x → aux_sym_1601 l N → (aux_sym_7570 l x → l ∈ 𝒩) ∧ (aux_sym_5787 l x → ∃ l' ∈ 𝒩, l'.1 ≤ l.1 ∧ l'.2 = l.2 ∧ aux_sym_5787 l' x ∧
    aux_sym_2832.aux_sym_179 l'.1 x.1 = aux_sym_2832.aux_sym_179 l.1 x.1 ∧ ∀ 𝔲, aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 → aux_sym_2832.aux_decl_215 g 𝔲 ≤ l'.1)
def finrankDef_73 : Prop := auxDef_8165 fun g r B => ∀ (E' : AuxStruct54) e' (h : aux_sym_2902.auxDef_688 (E := E') e') (l : B.L r) 𝔮 h_step_15204 𝔲 aux_sym_2540 t (x : B.P r) (x' : (B.up h).P r),
  aux_sym_2832.AuxNs386 𝔮 l.1 h_step_15204 aux_sym_2540 → aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 → aux_sym_2832.aux_sym_7570 𝔮 x.1 → aux_sym_9112 l h_step_15204 t x x' →
    aux_sym_5355 (aux_sym_2974 aux_sym_2540 x') x' + aux_sym_5355 (l ⊓ aux_sym_2974 𝔲 x) x = aux_sym_5355 (aux_sym_2974 𝔲 x) x + Module.finrank ℚ aux_sym_2540 ∧
    B.E.sd x'.2 + B.E.aux_sym_5355 (l.2 ⊓ B.E.aux_decl_364 (B.aux_decl_311 x)) (B.aux_decl_311 x) = B.E.sd (B.aux_decl_311 x) ∧ ∀ x'', aux_sym_9112 l h_step_15204 t x x'' → x''.2 = x'.2
def auxDef_4440 : Prop := auxDef_8165 fun _ r B => ∀ (l : B.L r) x (k : aux_sym_5898 B.D.n), aux_sym_5787 l x → (∀ a, a ∈ k ↔ aux_sym_2902.aux_sym_297 B.e 0 a ∈ l.2) →
  B.D.aux_sym_5787 k x.2 ∧ aux_sym_5355 l x ≤ aux_sym_2832.aux_sym_5355 l.1 x.1 + B.D.aux_sym_5355 k x.2

def complexDistDef_17 : Prop := complexDef_190 fun g r M 𝔲 B _ _ θ => ∀ V (Z : aux_sym_2832.aux_sym_4509 g r M 𝔲) (x : ℂ → B.P r), aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) V → AuxNs4853 x →
  (x 0).1 ∈ Z.AuxStruct4 → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, aux_sym_5787 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 l (x 0)) → mvpolyComplexDistDef_12 (1 + aux_sym_5355 (l ⊓ aux_sym_2974 𝔲 (x 0)) (x 0)) fun t => aux_decl_368 (x t)) →
    aux_sym_9078.F.AuxNs156 (B.X r) θ (aux_sym_251 M 𝔲) V (x 0)
def auxDef_13669 : Prop := complexDef_190 fun _ r M 𝔲 B _ _ θ => ∀ V, aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) V → ∀ p ∈ V,
  ¬ aux_sym_9078.F.AuxNs156 (B.X r) θ (aux_sym_251 M 𝔲) V p → aux_sym_2832.aux_sym_7288.complexDistDef_24 𝔲 {T | (T, p.2) ∈ V} p.1
def mvpolyComplexDistDef_6 : Prop := auxDef_8165 fun g r B => ∀ (M δ : ℕ) (κ β : Type) [Fintype κ] [Fintype β] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) 𝒯 P a (c ε : ℝ),
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r)) (l : B.P r → B.L r)
    (f : β → MvPolynomial (aux_sym_2832.aux_sym_3063 g r M × κ) ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, aux_sym_22 P a c p ∧ aux_sym_7570 (l p) p ∧ aux_sym_1601 (l p) N ∧ ∀ k, eval (aux_sym_2838 (aux_sym_2832.co M) θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ aux_sym_179 (l p') p' ∧ ∃ x : ℂ → B.P r, AuxNs4853 x ∧ x 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (aux_sym_2838 (aux_sym_2832.co M) θ (x t)) (f k) = 0) ∧
      ∀ k, aux_sym_5787 k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 k p) → mvpolyComplexDistDef_12 (1 + aux_sym_5355 (k ⊓ l p') p) fun t => aux_decl_368 (x t)

def complexDef_191 (Q : ∀ (g r M : ℕ) (𝔲 : aux_sym_2832.Sub r) (_ : aux_sym_2832.AuxNs462 g r M 𝔲) (B : AuxNs6218 g) (κ : Type) [Fintype κ], (aux_sym_3583 B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  aux_sym_2832.aux_sym_9184 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def complexDef_334 : Prop := ∀ (A A' κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) 𝒯 h_step_53088,
  aux_sym_9078.F.AuxNs400 X θ 𝒯 → aux_sym_9078.F.AuxNs400 X' θ' h_step_53088 → (∃ h_step_18995, aux_sym_9078.F.AuxNs400 (X ×ˢ X') (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) h_step_18995) ∧
    ∀ (K : Subfield ℂ) (W : Set (A × A')), W ⊆ X ×ˢ X' → (aux_sym_9078.F.aux_sym_223 (X ×ˢ X') (mvpolyComplexCoeffDef_14 (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) W ↔
      ∃ 𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ), (∀ f ∈ 𝓡, aux_sym_2832.Over K f) ∧ ∀ p ∈ X, ∀ p' ∈ X', ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
        ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ' p')) f = 0) ↔ (p, p') ∈ W))
def finrankSubfieldComplexDef : Prop := complexDef_191 fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, aux_sym_9078.F.AuxNs400 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, aux_sym_9078.F.aux_sym_223 (B.X r) (mvpolyComplexCoeffDef_14 (aux_sym_2838 𝒟.θ θ) K) W ↔
      aux_sym_9078.F.aux_sym_223 (B.X r) (mvpolyComplexCoeffDef_14 (aux_sym_2838 (aux_sym_2832.co M) θ) K) W ∧ ∀ x ∈ W, aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, aux_sym_2832.aux_sym_332 K (aux_sym_2838 𝒟.θ θ x) ≤ aux_sym_2832.aux_sym_332 K (aux_sym_2838 (aux_sym_2832.co M) θ x) ∧
      aux_sym_2832.aux_sym_332 K (aux_sym_2838 (aux_sym_2832.co M) θ x) ≤ aux_sym_2832.aux_sym_332 K (aux_sym_2838 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) x ⊆ aux_sym_9078.F.aux_decl_367 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) θ) K x →
        aux_sym_2832.aux_sym_332 K (aux_sym_2838 (aux_sym_2832.co M) θ x) = aux_sym_2832.aux_sym_332 K (aux_sym_2838 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, aux_sym_2832.AuxNs3229 γ → ∀ δ ∈ B.D.aux_sym_5807 3, aux_sym_9078.F.AuxNs504 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = aux_sym_192 γ δ x
def auxDef_9456 : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => ∀ r (𝔩 : aux_sym_9078.Lie (g + r)) T, aux_sym_2832.aux_sym_5787 𝔩 T →
  aux_sym_9078.F.aux_sym_223 (aux_sym_2832.aux_sym_10858 g r) (aux_sym_4243 (aux_sym_2832.co M)) (aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔩 T))
def compactDef_2 : Prop := auxDef_8165 fun _ r B => ∀ M (l : B.L r) x, 0 < M → aux_sym_5787 l x → ∀ K ⊆ B.X r, IsCompact K →
  {Z | (∃ γ ∈ aux_sym_2832.aux_sym_5353 _ r M, ∃ δ ∈ B.D.aux_sym_5807 M, Z = aux_sym_192 γ δ '' aux_sym_179 l x) ∧ (Z ∩ K).Nonempty}.Finite ∧ IsClosed (aux_sym_179 l x ∩ K)
def subfieldComplexDef_13 : Prop := complexDef_191 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, aux_sym_5787 l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ aux_sym_179 l x, aux_sym_2832.aux_sym_332 K (aux_sym_2838 (aux_sym_2832.co M) θ z) ≤ aux_sym_5355 l x
def aux_decl_490 : Prop := auxDef_6380 → finrankDef_40 → convexMvpolyDetDef → finrankSubfieldComplexDef → compactDef_2 → subfieldComplexDef_13 → auxDef_11638
def auxDef_12661 : Prop := auxDef_8165 fun g r B => ∀ M c 𝒯, aux_sym_2832.aux_sym_8606 g M c 𝒯 → ∀ (l : B.L r) x, aux_sym_7570 l x →
  x ∈ closure {z ∈ aux_sym_179 l x | (∀ c₀ k, aux_sym_2832.co M z.1 k / aux_sym_2832.co M z.1 c₀ ∈ aux_sym_4014) ∧ B.D.aux_sym_3590 z.2}
def auxDef_11857 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M y, 0 < M → 3 ∣ M → D.aux_sym_3590 y → ∀ i j, C.θ M y i / C.θ M y j ∈ aux_sym_4014
def auxDef_14132 : Prop := finrankDef_51 → auxDef_6380 → auxDef_3978 → finrankDef_40 → convexMvpolyDetDef → complexEventuallyNhdsDef_6 → auxDef_13348 → auxDef_4306 → finrankSubfieldComplexDef → auxDef_11638 → auxDef_12661 → auxDef_11857 → ∀ S, ringHomComplexDef_7 S → schemeDef_63 S

def AuxNs21 {g r : ℕ} (B B' : AuxNs6218 g) {E₂ : AuxStruct54} (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (𝔥 : aux_sym_9078.Lie ((g + g) + (r + r))) (G : aux_sym_5898 E₂.n)
    (x : B.P r) (x' : B'.P r) : Prop := aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2832.aux_sym_2836 x.1 x'.1) ∧ E₂.aux_sym_7570 G (aux_sym_2902.aux_sym_297 e₂ (B.aux_decl_311 x) (B'.aux_decl_311 x'))
def aux_sym_7009 : Prop := ∀ g r (B B' : AuxNs6218 g) (B₂ : AuxNs6218 (g + g)) e (E₂ : AuxStruct54) e₂, aux_sym_2902.auxDef_688 (E := B₂.D) e → aux_sym_2902.auxDef_688 (E := E₂) e₂ →
  (∀ x ∈ B.X r, ∀ (k : B'.L r) x', aux_sym_5787 k x' → ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (aux_sym_2832.aux_sym_2836 x.1 z.1, aux_sym_2902.aux_sym_297 e x.2 z.2)
    aux_sym_5787 k₂ (j x') ∧ aux_sym_179 k₂ (j x') = j '' aux_sym_179 k x' ∧ aux_sym_5355 k₂ (j x') = aux_sym_5355 k x') ∧ ∃ c : ℕ,
  ∀ G : aux_sym_5898 E₂.n, ∃ U : aux_sym_5898 B₂.E.n, (∀ N y, E₂.aux_sym_5787 G y → E₂.AuxNs313 G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.AuxNs313 U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), aux_sym_7570 (B := B₂) (𝔥, U) (aux_sym_2832.aux_sym_2836 x.1 x'.1, aux_sym_2902.aux_sym_297 e x.2 x'.2) ↔ AuxNs21 B B' e₂ 𝔥 G x x'
def subfieldComplexDef_15 : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => 3 ∣ M → ∀ r 𝔲 h_step_2034 (𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲) (h_step_43268 : aux_sym_2832.AuxNs462 g r M h_step_2034) (B B' : AuxNs6218 g) (E₂ : AuxStruct54) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) (θ' : aux_sym_3583 B'.D.n ℝ → κ' → ℂ) 𝒯 h_step_53088 (K : Subfield ℂ),
  aux_sym_2902.auxDef_688 (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' h_step_53088 → aux_sym_4014 ≤ K → (∀ y, B.D.aux_sym_3590 y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.aux_sym_3590 y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, aux_sym_2832.aux_sym_7570 𝔥 Y → ∃ T T', Y = aux_sym_2832.aux_sym_2836 T T' ∧
    ∀ Z ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T, ∀ Z' ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g h_step_2034) T', aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2832.aux_sym_2836 Z Z')) →
  aux_sym_9078.F.aux_sym_223 (B.X r ×ˢ B'.X r) (mvpolyComplexCoeffDef_14 (fun x (i : _ × _) => aux_sym_2838 𝒟.θ θ x.1 i.1 * aux_sym_2838 h_step_43268.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ aux_sym_1032 M {p.1}, ∃ z' ∈ aux_sym_1032 M {p.2}, AuxNs21 B B' e₂ 𝔥 G z z'}
def auxDef_8844 : Prop := auxDef_7238 → auxDef_6380 → auxDef_3978 → finrankDef_40 → complexEventuallyNhdsDef_6 → auxDef_4306 → finrankSubfieldComplexDef → auxDef_11638 → aux_sym_7009 → complexDistDef_17 → mvpolyComplexDistDef_6 → finsetCardDef_58 ∧ auxDef_1095

structure aux_sym_6119 (g M : ℕ) where
  r : ℕ
  𝔲 : aux_sym_2832.Sub r
  𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲
  B : AuxNs6218 g
section
variable (S : aux_sym_10109) {g M : ℕ} (a : aux_sym_6119 g M)
abbrev aux_sym_6119.θ := aux_sym_2838 a.𝒟.θ ((S.C a.B.D).θ M)
def aux_sym_6119.AuxNs176 (c : ℕ) (p : a.B.P a.r) : Prop := aux_sym_2832.aux_sym_7288.auxDef_12950 a.𝔲 c p.1 ∨ H.aux_sym_270 a.B.D p.2 c
structure aux_sym_4940 where
  𝒯 : Finset (Finset (Fin a.𝒟.n × Fin ((S.C a.B.D).r M)))
  ζ : ℂ
  model : aux_sym_9078.F.AuxNs400 (a.B.X a.r) (a.θ S) 𝒯
  spec : aux_sym_9078.F.Spec (a.B.X a.r) (a.θ S) (aux_sym_1043 M a.𝔲) (aux_sym_251 M a.𝔲) (AuxStruct232 M) ζ
  alg : IsAlgebraic ℚ ζ
  orbit : aux_sym_9078.F.AuxNs139 (a.B.X a.r) (a.θ S) (aux_sym_251 M a.𝔲) (AuxStruct232 M)
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → aux_sym_9078.F.aux_sym_223 (a.B.X a.r) (mvpolyComplexCoeffDef_14 (a.θ S) K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    aux_sym_9078.F.AuxNs823 K d (a.θ S p) → ¬ aux_sym_9078.F.AuxNs156 (a.B.X a.r) (a.θ S) (aux_sym_251 M a.𝔲) V p → AuxStruct232 M (aux_sym_251 M a.𝔲 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : _), (∀ t ∈ K, σ t = t) ∧ aux_sym_9078.F.AuxNs39 (a.B.X a.r) (a.θ S) σ p p' ∧ a.AuxNs176 c p'
variable {S a}
def aux_sym_4940.aux_sym_251 (f : aux_sym_4940 S a) : AuxNs576 := ⟨_, _, _, _, _, _, _, _, _, a.AuxNs176, f.model, f.spec, f.alg, f.orbit, f.arith⟩
end
def auxDef_8161 (Q : ∀ (S : aux_sym_10109) (g M : ℕ), (∀ a : aux_sym_6119 g M, aux_sym_4940 S a) → aux_sym_6119 g M → Prop) : Prop :=
  ∀ (S : aux_sym_10109) g, aux_sym_9078.AuxNs1460 fun M => 3 ∣ M → ∀ f a, Q S g M f a
def finrankDef_24 : Prop := auxDef_8161 fun _ g M f a => ∀ (l : a.B.L a.r) x₀, aux_sym_5787 l x₀ → aux_sym_2832.aux_decl_215 g a.𝔲 ≤ l.1 →
  ∃ 𝔮 h_step_15204 aux_sym_2540 aux_sym_993 t, ∃ (E' : AuxStruct54), ∃ e', ∃ h : aux_sym_2902.auxDef_688 (E := E') e', aux_sym_2832.AuxNs386 𝔮 l.1 h_step_15204 aux_sym_2540 ∧
    (∀ x, aux_sym_5787 l x → aux_sym_2832.aux_sym_7570 𝔮 x.1 ∧ aux_sym_5355 l x = aux_sym_5355 l x₀ ∧ ∃ x', aux_sym_9112 l h_step_15204 t x x') ∧
    ∃ R : (f a).aux_sym_251.AuxNs297 (f ⟨a.r, aux_sym_2540, aux_sym_993, a.B.up h⟩).aux_sym_251, R.lam + Module.finrank ℚ a.𝔲 = aux_sym_5355 l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ aux_sym_1032 M {p}, ∃ x' ∈ aux_sym_1032 (B := a.B.up h) M {p'}, aux_sym_9112 l h_step_15204 t x x'
def auxDef_5187 : Prop := auxDef_8161 fun _ _ _ f a => auxDef_2668 (fun a => (f a).aux_sym_251) a
def auxDef_11123 : Prop := auxDef_8161 fun _ _ _ f a => aux_sym_7288 (fun a => (f a).aux_sym_251) a
def auxDef_9849 : Prop := auxDef_8161 fun _ _ _ f a => aux_sym_5237 (fun a => (f a).aux_sym_251) a
def iUnionDef_5 : Prop := complexDef_190 fun _ r M 𝔲 B _ _ θ => aux_sym_9078.F.auxDef_10868 (B.X r) (aux_sym_4243 θ) (aux_sym_10315 M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def auxDef_7260 : Prop := auxDef_6380 → finrankDef_40 → finrankDef_73 → auxDef_11638 → iUnionDef_5 → auxDef_2317 → finrankDef_24 → auxDef_5187
def auxDef_11978 : Prop := finrankDef_51 → auxDef_6380 → auxDef_3978 → finrankDef_40 → auxDef_13348 → finrankDef_73 → auxDef_11638 → (∀ S, ringHomComplexDef_7 S) → finrankDef_24 → auxDef_11123
def auxDef_8187 : Prop := finrankDef_40 → complexDef_334 → finrankSubfieldComplexDef → auxDef_11638 → auxDef_9849
def auxDef_7889 : Prop := auxDef_11668 → auxDef_2580 → auxDef_5187 → auxDef_11123 → auxDef_9849 → auxDef_6761
end AuxNs1671
