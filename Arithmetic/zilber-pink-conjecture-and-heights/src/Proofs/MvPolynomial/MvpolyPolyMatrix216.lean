import Proofs.MvPolynomial.MvpolyMatrixTrace4
import Proofs.Convex.ConvexMvpolyMatrixDefs
import Proofs.MvPolynomial.MvpolyPolyMatrix84
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962
open Matrix Complex Filter Topology
open aux_sym_9078 (aux_sym_5591)
open aux_sym_10665 (aux_sym_364)

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : ι → E → E)
def aux_sym_3308 (x : ι) (F : E → ℂ) : E → ℂ := fun p => fderiv ℂ F p (V x p)
def aux_sym_7230 (w : List ι) (F : E → ℂ) : E → ℂ := w.foldr (aux_sym_3308 V) F
def AuxNs4520 (σ : ℂ ≃+* ℂ) (τ : ι → ι) (p p' : E) (F F' : E → ℂ) : Prop :=
  AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p' ∧ ∀ w, σ (aux_sym_7230 V w F p) = aux_sym_7230 V (w.map τ) F' p'
def aux_sym_8188 (p : E) (F : E → ℂ) : Prop := ∃ (m : ℕ) (u : E → Fin m → ℂ) (i₀ : Fin m), F =ᶠ[𝓝 p] (u · i₀) ∧ ∀ i,
  AnalyticAt ℂ (u · i) p ∧ ∀ x, ∃ P : MvPolynomial (Fin m) ℂ, aux_sym_3308 V x (u · i) =ᶠ[𝓝 p] fun q => MvPolynomial.eval (u q) P
end
def auxDef_8334 (P : ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E], (ι → E → E) → Prop) : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (V : ι → E → E),
    (∀ x p, AnalyticAt ℂ (V x) p) → P V
structure AuxStruct76 (D : AuxStruct54) extends aux_sym_298.AuxStruct68 D where
  A : Matrix (Fin N) (Fin D.n) ℂ
  aux_sym_1303 : A * B = 1 ∧ B * A = D.pm D.y₀
section
variable {D : AuxStruct54} (K : AuxStruct76 D)
def AuxStruct76.V (x : ℂ × aux_sym_3583 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) :=
  (p.1 * (x.1 - (D.aux_sym_68 D.y₀ * ad D.L ℂ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)).trace), K.A *ᵥ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2))
def AuxStruct76.hat (k : ℕ) (f : aux_sym_6710 D) (p : ℂ × (Fin K.N → ℂ)) : ℂ := p.1 ^ k * f (K.pt p.2)
def AuxStruct76.aux_sym_6987 (k : ℕ) (x : aux_sym_3583 D.n ℂ) (f : aux_sym_6710 D) : aux_sym_6710 D := fun y => aux_sym_3308 K.V (0, x) (K.hat k f) (1, K.cd y)
def aux_sym_8668.τ (c : aux_sym_8668 D) (x : ℂ × aux_sym_3583 D.n ℂ) : ℂ × aux_sym_3583 D.n ℂ := (c.σ x.1, c.h *ᵥ (c.σ ∘ x.2))
def AuxStruct76.G (c : aux_sym_8668 D) := AuxNs4520 K.V c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
def AuxStruct76.J (c : aux_sym_8668 D) (k : ℕ) (f f' : aux_sym_6710 D) : Prop := K.G c (K.hat k f) (K.hat k f')
def AuxStruct76.aux_sym_733 (c : aux_sym_8668 D) {κ : Type} (k : ℕ) (θ θ' : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop := ∀ i, K.J c k (θ · i) (θ' · i)
def AuxStruct76.lam (c : aux_sym_8668 D) : ℂ := c.s * (K.A.map star * c.h * (D.e2 (D.co D.y₀ c.y) * K.B.map star).map c.σ).det
variable (D)
def aux_sym_192 (h : aux_sym_5046 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : aux_sym_3583 D.n ℝ := Classical.epsilon (N.complexDef_122 D h y)
def aux_decl_659 (h : aux_sym_5046 D.n ℂ) (k : ℕ) (f : aux_sym_6710 D) : aux_sym_6710 D := fun y => f (aux_sym_192 D h y) / D.aux_sym_9256 h y ^ k
def complexDef_94 {κ : Type} (g : aux_sym_5046 D.n ℚ) (k : ℕ) (f : aux_sym_3583 D.n ℝ → κ → ℂ) (y : aux_sym_3583 D.n ℝ) (i : κ) : ℂ := aux_sym_120 D (aux_sym_4062 g) k (f · i) y
def aux_decl_38 (g : aux_sym_5046 D.n ℚ) : aux_sym_5046 D.n ℂ := (aux_sym_4062 g).map ofReal
def AuxNs223 (k : ℕ) (G : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ) : Prop := (∀ i j, (G · i j) ∈ D.aux_sym_4913) ∧ ∀ y ∈ D.X,
  (1 - D.aux_sym_68 y) * G y * D.aux_sym_68 D.y₀ = 0 ∧ ∀ γ ∈ D.aux_sym_5807 3, G (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k • (aux_sym_364 D γ * G y)
def AuxNs231 (S : Set (aux_sym_3583 D.n ℝ)) : Prop := ∀ x ∈ S, x ∈ D.X ∧ S ∈ 𝓝[D.X] x
def AuxNs119 (α : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) (x : aux_sym_3583 D.n ℚ) : Prop := aux_sym_9710 D α ∧ aux_sym_4062 α *ᵥ y = y ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}
end
def auxDef_13107 (P : ∀ {D : AuxStruct54} (_ : AuxStruct76 D) (_ : ℕ) {r : ℕ}, (aux_sym_3583 D.n ℝ → Fin r → ℂ) → Prop) : Prop :=
  ∀ (D : AuxStruct54) K k r θ, AuxStruct50 (D := D) 3 k θ → @P D K k r θ

def subringComplexAnalyticDef : Prop := auxDef_8334 fun {E ι} _ _ V => ∀ σ τ p p', (∃ S : Subring ((E → ℂ) × (E → ℂ)), ∀ a, a ∈ S ↔ AuxNs4520 V σ τ p p' a.1 a.2) ∧
  (∀ a, AuxNs4520 V σ τ p p' (fun _ => a) fun _ => σ a) ∧ (∀ F F', AuxNs4520 V σ τ p p' F F' → (∀ x, AuxNs4520 V σ τ p p' (aux_sym_3308 V x F) (aux_sym_3308 V (τ x) F')) ∧
    (F p ≠ 0 → AuxNs4520 V σ τ p p' F⁻¹ F'⁻¹) ∧ (∀ G G', F =ᶠ[𝓝 p] G → F' =ᶠ[𝓝 p'] G' → AuxNs4520 V σ τ p p' G G') ∧
    ((Function.Surjective fun x => V (τ x) p') → F =ᶠ[𝓝 p] 0 → F' =ᶠ[𝓝 p'] 0)) ∧
  (∀ T : Set ((E → ℂ) × (E → ℂ)), (∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧ ∀ x,
    ∃ b ∈ Subring.closure T, aux_sym_3308 V x a.1 =ᶠ[𝓝 p] b.1 ∧ aux_sym_3308 V (τ x) a.2 =ᶠ[𝓝 p'] b.2) → ∀ a ∈ T, AuxNs4520 V σ τ p p' a.1 a.2) ∧
  ∀ Φ : E → E, AnalyticAt ℂ Φ p → Φ p = p' → (∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q)) →
    ∀ F, AnalyticAt ℂ F p' → AuxNs4520 V (.refl ℂ) τ p p' (F ∘ Φ) F
def auxDef_8225 : Prop := auxDef_8334 fun {_ ι} _ _ V => ∀ p F, aux_sym_8188 V p F → ∀ s : Finset ι, ∃ b : Finset ℂ,
  (∀ w, (∀ x ∈ w, x ∈ s) → aux_sym_7230 V w F p ∈ Subring.closure (b : Set ℂ)) ∧ ∀ R : ℝ, ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, ‖σ z‖ ≤ R) →
    ∀ w, (∀ x ∈ w, x ∈ s) → ‖σ (aux_sym_7230 V w F p)‖ ≤ C ^ (w.length + 1) * w.length.factorial
def auxDef_8715 : Prop := ∀ D, Nonempty (AuxStruct76 D)
def complexDef_624 : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D), (∀ x p, AnalyticAt ℂ (K.V x) p) ∧ (∀ p, IsLinearMap ℂ (K.V · p) ∧ ∀ v, K.V (0, K.B *ᵥ v) p = (0, v)) ∧
  (∀ x z p F, AnalyticAt ℂ F p → aux_sym_3308 K.V x (aux_sym_3308 K.V z F) p - aux_sym_3308 K.V z (aux_sym_3308 K.V x F) p = -aux_sym_3308 K.V (0, ad D.L ℂ x.2 *ᵥ z.2) F p) ∧
  (∀ k x, ∀ f ∈ D.aux_sym_4913, K.aux_sym_6987 k x f ∈ D.aux_sym_4913) ∧ ∀ y ∈ D.X, (∀ g, D.aux_sym_9256 g y = (K.A.map star * g * D.e2 (D.co D.y₀ y) * K.B.map star).det) ∧
    ∀ s, (∀ x, D.pm y *ᵥ x = 0 → K.V (0, x) (s, K.cd y) = K.V (-(D.aux_sym_68 y * ad D.L ℂ x).trace, 0) (s, K.cd y)) ∧
    ∀ k f, (s ≠ 0 → (complexEventuallyNhdsDef_25 D f y ↔ AnalyticAt ℂ (K.hat k f) (s, K.cd y))) ∧ (complexEventuallyNhdsDef_25 D f y → ∀ x,
      aux_sym_3308 K.V x (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * x.1) • f + K.aux_sym_6987 k x.2 f))
def aux_sym_7375 : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D) h, N.AuxNs120 D h → ∀ y ∈ D.X, ∀ y', N.complexDef_122 D h y y' → aux_sym_192 D h y = y' ∧
  (∀ O ∈ 𝓝[D.X] y', ∀ᶠ a in 𝓝 h ×ˢ 𝓝[D.X] y, N.AuxNs120 D a.1 → N.complexDef_122 D a.1 a.2 (aux_sym_192 D a.1 a.2) ∧ aux_sym_192 D a.1 a.2 ∈ O) ∧
  Tendsto (fun a : aux_sym_5046 D.n ℂ × aux_sym_3583 D.n ℝ => D.aux_sym_9256 a.1 a.2) (𝓝 h ×ˢ 𝓝[D.X] y) (𝓝 (D.aux_sym_9256 h y)) ∧
  ∀ k f, complexEventuallyNhdsDef_25 D f y' → complexEventuallyNhdsDef_25 D (aux_decl_659 D h k f) y ∧ ∀ x, K.aux_sym_6987 k x (aux_decl_659 D h k f) y = aux_decl_659 D h k (K.aux_sym_6987 k (h *ᵥ x) f) y
def mvpolyTraceRingHomDef : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D) (c : aux_sym_8668 D), K.lam c ≠ 0 ∧ Function.Bijective c.τ ∧
  (∀ x, (D.pm c.y *ᵥ x = 0 ↔ D.pm c.y' *ᵥ (c.τ (0, x)).2 = 0) ∧ (D.pm c.y *ᵥ x = 0 →
    c.σ (D.aux_sym_68 c.y * ad D.L ℂ x).trace = (D.aux_sym_68 c.y' * ad D.L ℂ (c.τ (0, x)).2).trace)) ∧
  (∀ k f f', K.J c k f f' → complexEventuallyNhdsDef_25 D f c.y ∧ complexEventuallyNhdsDef_25 D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    (∀ f'', K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'') ∧ ∀ l g g' a, K.J c l g g' → K.J c (k + l) (f * g) (f' * g') ∧
      (k = l → K.J c k (a • f + g) (c.σ a • f' + g'))) ∧
  (∀ (κ : Type) k j (θ θ' : aux_sym_3583 D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), K.aux_sym_733 c k θ θ' → P.IsHomogeneous j →
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ))) ∧
  (∀ t ≠ 0, ∃ d : aux_sym_8668 D, d.σ = c.σ ∧ d.y = c.y ∧ d.y' = c.y' ∧ d.h = c.h ∧ d.s = c.s * t ∧ ∀ k f f', K.J d k f f' ↔ K.J c k f (t ^ k • f')) ∧
  (∃ d : aux_sym_8668 D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧ c.σ (K.lam d) * K.lam c = 1 ∧
    ∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧
  (∀ d : aux_sym_8668 D, d.y = c.y' → ∃ e : aux_sym_8668 D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧ ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'') ∧
  (c.σ = .refl ℂ → N.complexDef_122 D c.h c.y c.y' ∧ ∀ k f f', K.J c k f f' ↔
    complexEventuallyNhdsDef_25 D f' c.y' ∧ f =ᶠ[𝓝[D.X] c.y] K.lam c ^ k • aux_decl_659 D c.h k f') ∧
  ∀ h, N.AuxNs120 D h → ∀ y ∈ D.X, ∀ y', N.complexDef_122 D h y y' → ∃ d : aux_sym_8668 D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = 1
def complexEventuallyNhdsDef_17 : Prop := ∀ (D : AuxStruct54) e, submoduleDef_111 D e → e * e = e ∧ (∀ x, e.map ofReal * ad D.L ℂ x = ad D.L ℂ (e.map ofReal *ᵥ x) ∧
    ad D.L ℂ x * e.map ofReal = ad D.L ℂ (e.map ofReal *ᵥ x)) ∧
  (∀ c : aux_sym_8668 D, (∀ i j, c.σ (e i j) = e i j) → c.h * e.map ofReal = e.map ofReal * c.h) ∧ ∀ y ∈ D.X,
    (∀ h h', h * e.map ofReal = h' * e.map ofReal → aux_sym_192 D h y = aux_sym_192 D h' y ∧ D.aux_sym_9256 h y = D.aux_sym_9256 h' y) ∧
    ∀ h, N.AuxNs120 D h → (∀ᶠ x in 𝓝[D.X] y, N.complexDef_122 D h x x) → h * e.map ofReal = e.map ofReal
def auxDef_4442 : Prop := ∀ (D : AuxStruct54) f, (D.aux_sym_8435 f ↔ ∀ y ∈ D.X, complexEventuallyNhdsDef_25 D f y) ∧ (∀ y ∈ D.X, complexEventuallyNhdsDef_25 D f y → ContinuousWithinAt f D.X y ∧
    (∀ᶠ x in 𝓝[D.X] y, complexEventuallyNhdsDef_25 D f x) ∧ ∀ g, complexEventuallyNhdsDef_25 D g y → f * g =ᶠ[𝓝[D.X] y] 0 → f =ᶠ[𝓝[D.X] y] 0 ∨ g =ᶠ[𝓝[D.X] y] 0) ∧
  ∀ g S, AuxNs231 D S → IsPreconnected S → (∀ y ∈ S, complexEventuallyNhdsDef_25 D f y ∧ complexEventuallyNhdsDef_25 D g y) → ∀ y ∈ S, f =ᶠ[𝓝[D.X] y] g → Set.EqOn f g S

def mvpolyPolyComplexDef_8 : Prop := auxDef_13107 fun {D} _ k {r} θ => (∀ j f, (aux_sym_9784 D (k * j) f → ∀ g, aux_sym_9710 D g → aux_sym_9784 D (k * j) (aux_sym_120 D (aux_sym_4062 g) (k * j) f)) ∧
    ∀ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic → D.aux_sym_8435 f →
      (∀ s, ∀ x ∈ D.X, (P.map (MvPolynomial.eval (s • θ x))).eval (s ^ j * f x) = 0) → aux_sym_9784 D (k * j) f) ∧
  ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → aux_sym_6710 D), (∀ i, aux_sym_9784 D (k * j i) (f i)) → ∀ y ∈ D.X, ∃ (j₁ : ℕ) (f₁ : aux_sym_6710 D)
    (𝒪 : Finset (aux_sym_5527 D.n)) (P : Polynomial (MvPolynomial (Fin r) ℂ)) (Q R : ι → Polynomial (MvPolynomial (Fin r) ℂ)),
    aux_sym_9784 D (k * j₁) f₁ ∧ 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ D.aux_sym_5807 3) ∧ Set.InjOn (aux_sym_10665.aux_sym_120 D · (k * j₁) f₁ y) 𝒪 ∧
    (∀ γ ∈ D.aux_sym_5807 3, ∃ β ∈ 𝒪, ∀ x ∈ D.X, aux_sym_10665.aux_sym_120 D γ (k * j₁) f₁ x = aux_sym_10665.aux_sym_120 D β (k * j₁) f₁ x ∧
      ∀ i, aux_sym_10665.aux_sym_120 D γ (k * j i) (f i) x = aux_sym_10665.aux_sym_120 D β (k * j i) (f i) x) ∧ (∀ i, (R i).Monic) ∧ ∀ s, ∀ x ∈ D.X,
    P.map (MvPolynomial.eval (s • θ x)) = ∏ β ∈ 𝒪, (Polynomial.X - Polynomial.C (s ^ j₁ * aux_sym_10665.aux_sym_120 D β (k * j₁) f₁ x)) ∧ ∀ i,
      ((R i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j i * f i x) = 0 ∧
      s ^ j i * f i x * (P.derivative.map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x) =
        ((Q i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x)
def auxDef_11178 : Prop := auxDef_13107 fun {D} K k {r} θ => (∃ 𝒢 : Set (ℕ × (aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ)), 𝒢.Finite ∧ (∀ a ∈ 𝒢, AuxNs223 D (k * a.1) a.2) ∧
    ∀ y ∈ D.X, ∃ a ∈ 𝒢, (a.2 y).det ≠ 0) ∧ ∀ m G, AuxNs223 D (k * m) G →
  let H := fun j (f : aux_sym_6710 D) => ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
  H (m * D.n) (fun y => (G y).det) ∧ H (k * m * K.N + 1) (fun y => (K.A.map star * G y * K.B.map star).det ^ k) ∧ ∀ a,
    (∀ i, H (m + 1) fun y => ∑ l, G y l a * K.aux_sym_6987 k (Pi.single l 1) (θ · i) y) ∧ ∀ i j,
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * of fun i j => ∑ l, G y l a * K.aux_sym_6987 (k * m) (Pi.single l 1) (G · i j) y) i j) ∧
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * ad D.L ℂ (fun l => G y l a) * G y) i j) ∧
    ∀ m' G', AuxNs223 D (k * m') G' → H (m * (D.n - 1) + m') fun y => ((G y).adjugate * G' y) i j
def aux_sym_7729 : Prop := auxDef_13107 fun {D} K k {_} _ => ∀ y ∈ D.X, ∀ j, (∀ f, aux_sym_9784 D (k * j) f → aux_sym_8188 K.V (1, K.cd y) (K.hat (k * j) f)) ∧
  ∀ G, AuxNs223 D (k * j) G → ∀ a b, aux_sym_8188 K.V (1, K.cd y) (K.hat (k * j) (G · a b))
def auxDef_11151 : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D) k f, ∀ y ∈ D.X, aux_sym_8188 K.V (1, K.cd y) (K.hat k f) → (∀ c : aux_sym_8668 D, c.y = y → ∃ f', K.J c k f f') ∧
  (∃ b : Finset ℂ, ∀ c : aux_sym_8668 D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f) ∧
  ∀ c : (ℂ ≃+* ℂ) → aux_sym_8668 D, (∀ᶠ σ in aux_sym_10648, (c σ).σ = σ ∧ (c σ).y = y ∧ (c σ).y' = y ∧ (c σ).s = 1) → Tendsto (fun σ => (c σ).h) aux_sym_10648 (𝓝 1) →
    ∃ O ∈ 𝓝[D.X] y, ∃ f', (∀ᶠ σ in aux_sym_10648, K.J (c σ) k f (f' σ) ∧ ∀ x ∈ O, complexEventuallyNhdsDef_25 D (f' σ) x) ∧ TendstoUniformlyOn f' f aux_sym_10648 O
def AuxStruct76.aux_sym_304 {D : AuxStruct54} (K : AuxStruct76 D) (p : ℂ × (Fin K.N → ℂ)) := D.e2 (K.B *ᵥ p.2) * K.B.map star
def aux_sym_10213 : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D) (c : aux_sym_8668 D), let n := fun p => (K.A.map star).map c.σ * c.h⁻¹ * K.aux_sym_304 p
  (n (c.s, K.cd c.y')).det ≠ 0 ∧ (∀ i a, K.G c (K.aux_sym_304 · i a) fun p => (c.h⁻¹ * K.aux_sym_304 p * (n p)⁻¹) i a) ∧
    K.G c Prod.fst fun p => p.1 / ((n p).det * K.lam c)
def auxDef_11956 : Prop := auxDef_13107 fun {D} K k {_} θ => ∀ (c : aux_sym_8668 D) θ' m G (G' : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ) S, AuxNs223 D (k * m) G → K.aux_sym_733 c k θ θ' →
  (∀ a b, K.J c (k * m) (G · a b) (G' · a b)) → AuxNs231 D S → IsPreconnected S → c.y' ∈ S →
  (∀ x ∈ S, (∀ i, complexEventuallyNhdsDef_25 D (θ' · i) x) ∧ ∀ a b, complexEventuallyNhdsDef_25 D (G' · a b) x) → ∀ x ∈ S,
    (∀ 𝒯, D.Base 3 θ 𝒯 → (∃ T ∈ 𝒯, ∏ i ∈ T, θ' x i ≠ 0) → θ' x ≠ 0 → ∃ y ∈ D.X, aux_sym_5591 (θ' x) (c.σ ∘ θ y)) ∧
    ∀ y ∈ D.X, (G' x).det ≠ 0 → aux_sym_5591 (θ' x) (c.σ ∘ θ y) → ∃ d : aux_sym_8668 D, d.σ = c.σ ∧ d.y = y ∧ d.y' = x ∧ K.aux_sym_733 d k θ θ' ∧
      d.h * (G y).map c.σ = d.s ^ (k * m) • (c.h * G' x) ∧ K.lam d ^ k = K.lam c ^ k
def auxDef_8522 : Prop := auxDef_13107 fun {D} K _ {r} θ => ∀ y ∈ D.X, ∃ I : Fin (K.N + 1) → Fin r,
  Function.Injective (fderiv ℂ (fun p a => K.hat 1 (θ · (I a)) p) (1, K.cd y)) ∧ ∀ i, ∃ (j : ℕ) (P : MvPolynomial (Option (Fin (K.N + 1))) ℂ),
    P.IsHomogeneous j ∧ (∀ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) P = 0) ∧
      ∃ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) (MvPolynomial.pderiv none P) ≠ 0
def auxDef_10752 : Prop := auxDef_13107 fun {D} K k {_} θ => ∀ e (c d : aux_sym_8668 D) θ', submoduleDef_111 D e → K.aux_sym_733 c k θ θ' → d.σ = c.σ → d.y' = c.y' → K.aux_sym_733 d k θ θ' →
  K.lam d ^ k = K.lam c ^ k ∧ ∃ β ∈ D.aux_sym_5807 3, d.y = aux_sym_47 β c.y ∧ c.h * (e.map ofReal).map c.σ = d.h * aux_sym_364 D β * (e.map ofReal).map c.σ ∧
    ∀ j f f', K.J d (k * j) f f' ↔ K.J c (k * j) (aux_sym_10665.aux_sym_120 D β (k * j) f) f'
def aux_sym_6738 {D : AuxStruct54} (K : AuxStruct76 D) (k : ℕ) {r : ℕ} (θ θ' : aux_sym_3583 D.n ℝ → Fin r → ℂ) (σ : ℂ ≃+* ℂ) (x : aux_sym_3583 D.n ℝ) (d : aux_sym_8668 D) : Prop :=
  d.σ = σ ∧ d.y' = x ∧ K.aux_sym_733 d k θ θ'
def auxDef_10205 : Prop := auxDef_13107 fun {D} K k {_} θ => ∀ (c : aux_sym_8668 D) θ' S (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → aux_sym_6710 D), AuxNs231 D S →
  ContractibleSpace S → (∀ x ∈ S, ∃ d, aux_sym_6738 K k θ θ' c.σ x d) → c.y' ∈ S → K.aux_sym_733 c k θ θ' → (∀ i, aux_sym_9784 D (k * j i) (f i)) →
  ∃ f' : ι → aux_sym_6710 D, (∀ i, K.J c (k * j i) (f i) (f' i)) ∧ ∀ x ∈ S, ∃ d, aux_sym_6738 K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * j i) (f i) (f' i)
def auxDef_1899 : Prop := auxDef_13107 fun {D} K k {_} θ => ∀ σ θ', (∀ x ∈ D.X, ∃ d, aux_sym_6738 K k θ θ' σ x d) → ∀ x d x' d',
  aux_sym_6738 K k θ θ' σ x d → aux_sym_6738 K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k

end aux_sym_6671.aux_sym_2962
