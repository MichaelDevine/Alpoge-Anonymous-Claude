import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix33
import Proofs.Derivation.DerivationMvpolyPolyDefs4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162
open Matrix aux_sym_6671.aux_sym_4504 Filter Topology
open aux_sym_7836 (AuxNs5604 AuxNs34 Eqv aux_sym_3395 AuxNs781 aux_sym_83 aux_sym_225)

def aux_decl_553 (φ : ℂ → ℂ) (S : PowerSeries ℂ) : Prop :=
  AnalyticAt ℂ φ 0 ∧ ∀ n, PowerSeries.coeff n S = iteratedDeriv n φ 0 / n.factorial
section
variable {D : AuxStruct54} (s : AuxStruct242)
abbrev aux_sym_2504 (D : AuxStruct54) := Matrix (Fin s.s.N) (Fin D.n) ℂ
def AuxNs30 (E : aux_sym_2504 s D) (Z : aux_sym_3583 s.s.N ℂ) (x : aux_sym_3583 D.n ℝ) : Prop := x ∈ D.X ∧ AuxNs6498.Frame s.s x (ex s.H (-Z) * E)
def aux_sym_5109 (E : aux_sym_2504 s D) (Z : aux_sym_3583 s.s.N ℂ) (w : ℂ → aux_sym_3583 D.n ℝ) : Prop := ad s.H.L ℂ Z ^ 3 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), AuxNs30 s E (z • Z) (w z)
def aux_sym_6424 (Λ : aux_sym_5566.AuxStruct24 s.l) (E : aux_sym_2504 s D) : Set (aux_sym_3583 D.n ℝ) := {x | ∃ Z, AuxNs1402 s.H s.μ Λ Z ∧ AuxNs30 s E Z x}
def aux_sym_1905 (Λ : aux_sym_5566.AuxStruct24 s.l) (E : aux_sym_2504 s D) (S : Set (aux_sym_3583 D.n ℝ)) : Prop :=
  ∀ Z w, AuxNs1402 s.H s.μ Λ Z → aux_sym_5109 s E Z w → ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S
def aux_sym_8722 (Λ : aux_sym_5566.AuxStruct24 s.l) : Set (aux_sym_3583 s.s.N ℂ) := {a | ∀ i, a i ≠ 0 → s.H.wt i ∈ Λ}
def matrixDef_109 (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (y : aux_sym_3583 D.n ℝ) (Λ : aux_sym_5566.AuxStruct24 s.l) (E : aux_sym_2504 s D) : Prop :=
  AuxStruct27 D U t y ∧ AuxNs30 s E 0 y ∧ E.mulVec '' aux_sym_4045 D U t y = aux_sym_8722 s Λ
def aux_decl_102 (Λ : aux_sym_5566.AuxStruct24 s.l) : ℕ := Nat.card {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
end
def auxDef_2306 (Q : ∀ (D : AuxStruct54) (s : AuxStruct242), aux_sym_2504 s D → aux_sym_3583 D.n ℝ → Prop) : Prop := ∀ D s E y, AuxNs30 s E 0 y → Q D s E y
def complexAnalyticNhdsDef_3 : Prop := auxDef_2306 fun D s E y => (∀ x, AuxNs30 s E 0 x → x = y) ∧ (∀ q, Lie.AuxNs120 s.H.L q → AuxNs6441 s.H s.μ q → AuxNs30 s (q * E) 0 y) ∧
  (∀ E', AuxNs30 s E' 0 y → ∃ q, Lie.AuxNs120 s.H.L q ∧ AuxNs6441 s.H s.μ q ∧ E' = q * E) ∧
  (∀ d α E', AuxNs6498.aux_sym_10430 D D d α → E' * AuxNs6498.aux_decl_38 α = E → AuxNs30 s E' 0 (AuxNs6498.aux_sym_79 α y)) ∧ ∀ Z, ad s.H.L ℂ Z ^ 3 = 0 → (∃ w, aux_sym_5109 s E Z w) ∧
    ∀ w, aux_sym_5109 s E Z w → AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 ∧ (fun z => w z - y) =O[𝓝 0] fun z => z
def mvpolyComplexEvalDef_3 : Prop := auxDef_2306 fun D s E _ => ∀ V y₁, D.aux_sym_5787 V y₁ → ∃ T : Set (MvPolynomial (Fin s.s.N) ℂ), ∀ Z x,
  AuxNs1402 s.H s.μ ⊤ Z → AuxNs30 s E Z x → (x ∈ D.aux_sym_179 V y₁ ↔ ∀ P ∈ T, MvPolynomial.eval Z P = 0)
def auxDef_13910 : Prop := auxDef_2306 fun D s E _ => ∀ Λ M U y₀, D.aux_sym_5787 U y₀ → aux_sym_1905 s Λ E (aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y₀)) →
  ∃ γ ∈ D.aux_sym_5807 M, aux_sym_6424 s Λ E ⊆ aux_sym_47 γ '' D.aux_sym_179 U y₀
def auxDef_6952 : Prop := auxDef_2306 fun _ s E _ => ∀ Λ, ∀ q ∈ aux_sym_5566.G s.H Λ ⊤, AuxNs6441 s.H s.μ q → aux_sym_1905 s Λ (q * E) (aux_sym_6424 s Λ E)
def eventuallyNhdsDef_12 : Prop := ∀ (D : AuxStruct54) s U t y Λ (E : aux_sym_2504 s D), matrixDef_109 s U t y Λ E → aux_sym_6424 s Λ E ⊆ D.aux_sym_179 U y ∧ aux_decl_102 s Λ = D.aux_sym_5355 U y ∧
  ∀ᶠ x in 𝓝[D.aux_sym_179 U y] y, x ∈ aux_sym_6424 s Λ E

variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ}
def aux_decl_53 (C : D.AuxNs171) (v : AuxNs5604 p) (κ : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : ℝ := v.ν (f y) / aux_sym_225 C v y ^ κ
def aux_sym_4240 (D : AuxStruct54) {p : ℕ} (j M : ℕ) (k : aux_sym_5046 D.n (aux_sym_1633 p)) : Set (aux_sym_5046 D.n ℚ) := {α | AuxNs6498.aux_sym_10430 D D (p ^ j) α ∧ normDef_41 M (aux_sym_4055 p α) k}
def auxDef_3111 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) p (v : AuxNs5604 p) k M, AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k → 0 < M → 3 ∣ M →
  (∀ κ f, (AuxNs781 C v M κ f → D.AuxStruct153 M (k * κ) f) ∧ (D.AuxStruct153 M (k * κ) f → ∃ a : ℂ, a ≠ 0 ∧ AuxNs781 C v M κ (a • f))) ∧
  (∀ y ∈ D.X, ∃ (κ : ℕ) (g : aux_sym_3583 D.n ℝ → ℂ), g y ≠ 0 ∧ ∀ a, AuxNs781 C v M κ fun x => g x * C.θ M x a) ∧
  (∀ S, aux_sym_2902.aux_sym_995 D M S → ∀ y ∈ D.X, y ∉ S → ∃ κ f, AuxNs781 C v M κ f ∧ f y ≠ 0 ∧ ∀ x ∈ S, f x = 0) ∧
  ∀ (w : AuxNs6498.aux_sym_360 p) κ f i, (∀ x, x ∈ w.V ↔ v.ν x ≤ 1) → AuxNs781 C v M κ f → AuxNs6498.aux_sym_5701 w C M i fun x => f x / C.θ 3 x i ^ κ
def mvpolyPolyComplexDef_4 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) k M κ f i, Top.auxDef_13952 D → AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k → 0 < M → 3 ∣ M → D.AuxStruct153 M (k * κ) f →
  ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → ∃ (n : ℕ) (g : Bool → aux_sym_3583 D.n ℝ → ℂ), (∀ x ∈ D.X, f x * C.θ 3 x i ^ n = g true x - g false x) ∧
    ∀ b, D.AuxStruct153 M (k * (κ + n)) (g b) ∧ ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ),
      (∀ x ∈ D.X, C.θ 3 x i ≠ 0 → P.eval₂ (MvPolynomial.eval (aux_sym_9078.F.aux_sym_138 (C.θ 3) i x)) (g b x / C.θ 3 x i ^ (κ + n)) = 0) ∧
      P.derivative.eval₂ (MvPolynomial.eval (aux_sym_9078.F.aux_sym_138 (C.θ 3) i y)) (g b y / C.θ 3 y i ^ (κ + n)) ≠ 0
def coprimeFinsetCardDef : Prop := ∀ (D : AuxStruct54) (d M : ℕ), 0 < M → (∃ T : Finset (aux_sym_5046 D.n ℚ), ∀ α, AuxNs6498.aux_sym_10430 D D d α → ∃ β ∈ T, ∃ γ ∈ D.aux_sym_5807 M,
    α = aux_sym_5088 γ * β) ∧ ∀ (p j : ℕ) (k : aux_sym_5046 D.n (aux_sym_1633 p)), M.Coprime p → ∃ T : Finset (aux_sym_5046 D.n ℚ), T.card ≤ p ^ (2 * j * D.n ^ 2) ∧
    ↑T ⊆ aux_sym_4240 D j M k ∧ ∀ α ∈ aux_sym_4240 D j M k, ∃! β, β ∈ T ∧ ∃ γ ∈ D.aux_sym_5807 M, α = aux_sym_5088 γ * β
def auxDef_13684 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (p : ℕ) [Fact p.Prime] (v : AuxNs5604 p) j a M κ f (k : aux_sym_5046 D.n (aux_sym_1633 p)), AuxNs34 p M → aux_sym_5258 C v j a →
  AuxNs781 C v M κ f → (aux_sym_4240 D j M k).Nonempty →
  ∃ (n : ℕ) (Ψ : aux_sym_3583 D.n ℝ → ℂ), 0 < n ∧ n ≤ p ^ (2 * j * D.n ^ 2) ∧ AuxNs781 C v M (n * κ) Ψ ∧ ∀ y ∈ D.X,
    (∀ β ∈ aux_sym_4240 D j M k, aux_decl_53 C v (n * κ) Ψ y ≤ aux_decl_53 C v κ f (AuxNs6498.aux_sym_79 β y) ∧ ∀ m, aux_sym_83 D f (AuxNs6498.aux_sym_79 β y) m → aux_sym_83 D Ψ y m) ∧
    ∃ β ∈ aux_sym_4240 D j M k, aux_decl_53 C v κ f (AuxNs6498.aux_sym_79 β y) ^ n ≤ p ^ ((a + 1) * κ * n) * aux_decl_53 C v (n * κ) Ψ y
def auxDef_13994 : Prop := auxDef_3111 → coprimeFinsetCardDef → auxDef_7494

def aux_sym_9970 (s : AuxStruct242) {m : ℕ} {R A : Type} [CommRing R] [CommRing A] (t : Fin m → R) (B : Fin m → aux_sym_3583 s.s.N R)
    (ψ : R →+* PowerSeries A) (Z : aux_sym_3583 s.s.N A) : Prop := ∃ Y : aux_sym_5046 s.s.N (PowerSeries A),
  Y.map PowerSeries.constantCoeff = 1 ∧ AuxNs6441 s.H s.μ (Y * ex s.H fun i => .X * .C (Z i)) ∧
    Y.map PowerSeries.derivativeFun = ad s.H.L _ (∑ j, (ψ (t j)).derivativeFun • fun c => ψ (B j c)) * Y
def powerSeriesRingHomComplexDef_3 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (s : AuxStruct242) K N (g : AuxNs6498.DerivationMatrixDetStruct C s.s K N) (ψ ψ' : g.R →+* PowerSeries ℂ) Z,
  (∀ r, (ψ r).constantCoeff = (ψ' r).constantCoeff) → (∀ a, ψ (g.o a) = ψ' (g.o a)) → aux_sym_9970 s g.t g.A ψ Z → aux_sym_9970 s g.t g.A ψ' Z → ψ = ψ'
def powerSeriesRingHomComplexDef_2 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (s : AuxStruct242) K N (g : AuxNs6498.DerivationMatrixDetStruct C s.s K N) x y E Z w, g.aux_sym_7508 x y E → aux_sym_5109 s E Z w →
  ∃ ψ : g.R →+* PowerSeries ℂ, (∀ r, (ψ r).constantCoeff = x r) ∧ (∀ a, ψ (g.o a) = .C (x (g.o a))) ∧ aux_sym_9970 s g.t g.A ψ Z ∧
    ∀ j, aux_decl_553 (fun z => aux_sym_9078.F.aux_sym_138 (C.θ 3) g.i (w z) j) (ψ (g.f j))
def powerSeriesIdealRingHomDef_3 : Prop := auxDef_3532 fun {p} e _ => ∀ (R : Type) [CommRing R] (a : AuxStruct76 e.s.N e.s.m R) (x : R →+* e.w.V) (Z : aux_sym_3583 e.s.N e.w.V),
  a.AuxNs149 p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ aux_sym_9970 e.toAuxStruct242 a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, aux_sym_6522 e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      AuxNs6441 e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
def ringHomAlgHomDef_9 : Prop := ∀ p (e : Loc p) (m : ℕ), (∀ τ : Fin m → e.w.V, (∀ i, e.v.ν (τ i).1 < 1) →
    ∃! ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ∀ i, ev (.X i) = τ i) ∧
  (∀ h_step_6852 : MvPowerSeries (Fin m) e.W →+* e.w.V, (∀ x, h_step_6852 (.C x) = e.ι x) →
    ∃ ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ev.toRingHom.comp (MvPowerSeries.map e.ι) = h_step_6852) ∧
  ∀ (G : MvPowerSeries (Fin m) e.w.V) (ev aux_sym_6025 : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V) (A ρ : ℝ) (B : ℕ), 0 < B →
    (p : ℝ)⁻¹ ^ B ≤ ρ → ρ < 1 → (∀ i, e.v.ν (aux_sym_6025 (.X i) - ev (.X i)).1 ≤ ρ) → (∀ h_step_55776 : _ →ₐ[e.w.V] e.w.V,
      (∀ i, e.v.ν (h_step_55776 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → e.v.ν (h_step_55776 G).1 ≤ p ^ (-A)) → e.v.ν (aux_sym_6025 G).1 ≤ ρ ^ (A / B)

variable [Fact p.Prime] {e : aux_sym_6649 D C p}
def aux_sym_8586 (M : ℕ) (k : aux_sym_5046 D.n (aux_sym_1633 p)) (P : aux_sym_3628 e) (y : aux_sym_3583 D.n ℝ) (E : AuxStruct153 e) : Prop :=
  k ∈ aux_sym_8795 D p 3 ∧ ∃ a ∈ aux_sym_8795 D p M, aux_sym_4504.Eq P ⟨y, a * k, E⟩
def aux_sym_10258 (P : aux_sym_3628 e) (h : aux_sym_5046 e.s.N ℂ) : Prop := IsUnit h ∧ ∃ c x, ∃ k : aux_sym_5046 e.s.N e.w.V, Lie.AuxNs120 e.H.L k ∧ AuxNs6441 e.H e.μ k ∧
  aux_sym_6738 P c x (h * k.map e.w.V.subtype)
def AuxNs11 (P : aux_sym_3628 e) (h : aux_sym_5046 e.s.N ℂ) (Z : aux_sym_3583 e.s.N ℂ) (Q : aux_sym_3628 e) : Prop := aux_sym_7106 P Q ∧ AuxNs30 e.toAuxStruct242 (h⁻¹ * Q.E) Z Q.y
variable (e) in
def aux_sym_10453 (B : ℕ) (Z : aux_sym_3583 e.s.N ℂ) : Prop := ad e.H.L ℂ Z ^ 3 = 0 ∧ ∀ i, e.v.ν (Z i) ≤ (p : ℝ)⁻¹ ^ B
def auxDef_2938 : Prop := primeDef_117 fun {D _ p _} e _ => (∀ P : aux_sym_3628 e, P.AuxNs149 → ∃ k y E, ∀ M, aux_sym_8586 M k P y E) ∧
  (∀ M k (P : aux_sym_3628 e) y E, AuxNs34 p M → aux_sym_8586 M k P y E →
    (∀ y' E', aux_sym_8586 M k P y' E' ↔ ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_47 γ y ∧ E' * AuxNs6498.aux_decl_38 (aux_sym_5088 γ) = E) ∧
    (∀ Q, aux_sym_22 P Q → Q.AuxNs149 → ∃ y' E', aux_sym_8586 M k Q y' E') ∧ ∀ j Q k' y' E', aux_sym_8306 (p ^ j) P Q → aux_sym_8586 M k' Q y' E' →
      ∃ α ∈ aux_sym_4240 D j M (k' * k⁻¹), y' = AuxNs6498.aux_sym_79 α y ∧ E' * AuxNs6498.aux_decl_38 α = E) ∧
  ∀ (P : aux_sym_3628 e) h, aux_sym_10258 P h → (∀ M k y E, aux_sym_8586 M k P y E → AuxNs30 e.toAuxStruct242 (h⁻¹ * E) 0 y) ∧ ∀ Z, aux_sym_10453 e 1 Z →
    (∃ Q, AuxNs11 P h Z Q) ∧ ∀ Q, AuxNs11 P h Z Q → aux_sym_10258 Q (h * ex e.H Z) ∧ ∀ Q', AuxNs11 P h Z Q' → aux_sym_4504.Eq Q Q'
def auxDef_13823 : Prop := primeDef_117 fun {_ C p _} e _ => ∀ M k (P : aux_sym_3628 e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), AuxNs34 p M →
  aux_sym_6738 P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, AuxNs6498.AuxStruct9 c i f₀ → ∀ κ f, AuxNs781 C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, aux_sym_22 P Q →
      aux_sym_6738 Q c (ev.toRingHom.comp F) h' → aux_sym_8586 M k Q y E → AuxNs6498.AuxStruct76 e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def auxDef_3078 : Prop := primeDef_117 fun {_ C p _} e _ => ∀ M k (P : aux_sym_3628 e) h y E Z w, AuxNs34 p M → aux_sym_10258 P h → aux_sym_8586 M k P y E → aux_sym_10453 e 1 Z →
  aux_sym_5109 e.toAuxStruct242 (h⁻¹ * E) Z w → ∃ i, AuxNs6498.AuxStruct76 e.w C i y ∧ ∀ κ f, AuxNs781 C e.v M κ f → ∃ S : PowerSeries e.w.V,
    aux_decl_553 (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      AuxNs11 P h ((ev .X).1 • Z) Q → aux_sym_8586 M k Q y' E' → AuxNs6498.AuxStruct76 e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def auxDef_9912 : Prop := aux_sym_4504.auxDef_12687 → auxDef_996 → ringHomDef_31 → complexAnalyticNhdsDef_3 → auxDef_3111 → mvpolyPolyComplexDef_4 → powerSeriesRingHomComplexDef_3 → powerSeriesRingHomComplexDef_2 → powerSeriesIdealRingHomDef_3 → ringHomAlgHomDef_9 → auxDef_2938 → auxDef_13823 → auxDef_3078
def ringHomDef_103 : Prop := primeDef_117 fun {_ _ p _} e _ => ∀ Λ (P : aux_sym_3628 e) (Δ : AuxNs444 Λ P), (aux_sym_10258 P (e.C Δ.h) → ∃ ev, Δ.aux_sym_7508 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.aux_sym_7508 ρ U ev g → aux_sym_10258 U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, aux_sym_10453 e 1 Z → AuxNs11 U g Z Q → Z ∈ aux_sym_8722 e.toAuxStruct242 Λ →
    ∃ aux_sym_6025 g', Δ.aux_sym_7508 ρ Q aux_sym_6025 g') ∧ ∀ (B : ℕ) (aux_sym_6025 : _ →+* e.w.V), 0 < B → (∀ x, aux_sym_6025 (.C x) = e.ι x) →
      (∀ i, e.v.ν (aux_sym_6025 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', AuxNs1402 e.H e.μ Λ Z ∧ aux_sym_10453 e B Z ∧ AuxNs11 U g Z Q ∧ Δ.aux_sym_7508 ρ Q aux_sym_6025 g')
def auxDef_12894 : Prop := primeDef_117 fun {D C p _} e _ => ∀ M k Λ (P : aux_sym_3628 e) (Δ : AuxNs444 Λ P) ρ U ev g y E U' aux_sym_6025 g' y' E', AuxNs34 p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.aux_sym_7508 ρ U ev g → aux_sym_8586 M k U y E → Δ.aux_sym_7508 ρ U' aux_sym_6025 g' → aux_sym_8586 M k U' y' E' →
  (∀ S, aux_sym_2902.aux_sym_995 D M S → aux_sym_1905 e.toAuxStruct242 Λ (g⁻¹ * E) S → aux_sym_1905 e.toAuxStruct242 Λ (g'⁻¹ * E') S) ∧ ∀ κ f, AuxNs781 C e.v M κ f →
    (∀ m, aux_sym_83 D f y m → aux_decl_53 C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, AuxNs1402 e.H e.μ Λ Z → aux_sym_10453 e B Z →
      AuxNs11 U g Z Q → aux_sym_8586 M k Q x F → aux_decl_53 C e.v κ f x ≤ p ^ (-A)) → aux_decl_53 C e.v κ f y' ≤ ρ ^ (A / B)
def auxDef_4444 : Prop := aux_sym_4504.auxDef_12687 → complexAnalyticNhdsDef_3 → auxDef_3111 → ringHomAlgHomDef_9 → auxDef_2938 → auxDef_13823 → auxDef_3078 → ringHomDef_103 → auxDef_12894
def auxDef_3675 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : aux_sym_3628 e) h h' y E y' E' d α Z x F x' F', AuxNs34 p M → aux_sym_10258 U h → aux_sym_10258 U' h' →
  aux_sym_8586 M k U y E → aux_sym_8586 M k' U' y' E' → AuxNs6498.aux_sym_10430 D D d α → y' = AuxNs6498.aux_sym_79 α y → E' * AuxNs6498.aux_decl_38 α = E → aux_sym_10453 e 2 Z → aux_sym_10453 e 2 ((h'⁻¹ * h) *ᵥ Z) →
  AuxNs11 U h Z Q → AuxNs11 U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → aux_sym_8586 M k Q x F → aux_sym_8586 M k' Q' x' F' →
    ∃ γ ∈ D.aux_sym_5807 M, ∃ γ' ∈ D.aux_sym_5807 M, x' = aux_sym_47 γ' (AuxNs6498.aux_sym_79 α (aux_sym_47 γ x))
def auxDef_12295 : Prop := complexAnalyticNhdsDef_3 → auxDef_3111 → ringHomAlgHomDef_9 → auxDef_2938 → auxDef_3078 → auxDef_3675
def auxDef_12855 : Prop := primeDef_117 fun {D C p _} e c => ∀ M k k' Λ (P P' : aux_sym_3628 e) (Δ : AuxNs444 Λ P) (Δ' : AuxNs444 Λ P') (r j a : ℕ) A U U' A' h_step_44703 h_step_48971 h_step_22682
  h_step_12162 g₁ g₂ g₃ g₄ y E y' E', AuxNs34 p M → 0 < r → aux_sym_5258 C e.v j a → Δ.aux_sym_7508 (p ^ (-1 / r : ℝ)) A h_step_44703 g₁ → Δ.aux_sym_7508 (p ^ (-1 / r : ℝ)) U h_step_48971 g₂ →
  Δ'.aux_sym_7508 (p ^ (-1 / r : ℝ)) U' h_step_22682 g₃ → Δ'.aux_sym_7508 (p ^ (-1 / r : ℝ)) A' h_step_12162 g₄ → aux_sym_8306 (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → aux_sym_8586 M k A y E → aux_sym_8586 M k' A' y' E' → ∀ κ f m, AuxNs781 C e.v M κ f → aux_sym_83 D f y m →
    ∃ β ∈ aux_sym_4240 D j M (k * k'⁻¹), aux_decl_53 C e.v κ f (AuxNs6498.aux_sym_79 β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def auxDef_9240 : Prop := aux_sym_4504.auxDef_12687 → complexAnalyticNhdsDef_3 → auxDef_13684 → auxDef_2938 → ringHomDef_103 → auxDef_12894 → auxDef_3675 → auxDef_12855
def primeDef_134 : Prop := ∀ (D : AuxStruct54) (p : ℕ) [Fact p.Prime] U t y j z, ∀ k ∈ aux_sym_8795 D p 3, 3 < p → AuxStruct27 D U t y →
  (∀ M, AuxNs34 p M → ∃ x ∈ D.aux_sym_179 U y, ∃ β ∈ aux_sym_4240 D j M k, z = AuxNs6498.aux_sym_79 β x) →
  ∃ x ∈ D.aux_sym_179 U y, ∃ (w : ℕ → aux_sym_5527 D.n), ∃ β₀ ∈ aux_sym_4240 D j 3 k, z = AuxNs6498.aux_sym_79 β₀ x ∧ AuxNs6770 (fun M => (w M).1) (k⁻¹ * aux_sym_4055 p β₀) ∧
    ∀ M, AuxNs34 p M → (w M ∈ D.aux_sym_5807 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, aux_sym_3395 (w M).1 *ᵥ a ∈ U) ∧
      ∃ β ∈ aux_sym_4240 D j M k, z = AuxNs6498.aux_sym_79 β (aux_sym_47 (w M) x)
def auxDef_5382 : Prop := aux_sym_4504.auxDef_12687 → auxDef_11107 → auxDef_996 → complexAnalyticNhdsDef_3 → auxDef_13910 → auxDef_6952 → eventuallyNhdsDef_12 → auxDef_13684 → auxDef_2938 → ringHomDef_103 → auxDef_12894 → auxDef_12855 → primeDef_134 → auxDef_6686

end aux_sym_6671.aux_sym_5162
