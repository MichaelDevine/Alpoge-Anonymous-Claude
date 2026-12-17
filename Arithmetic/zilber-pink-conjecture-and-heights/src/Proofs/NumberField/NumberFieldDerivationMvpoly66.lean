import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.NumberField.NumberFieldMvpolyMatrix124
import Proofs.Derivation.DerivationMvpolyMatrix89
import Proofs.NumberField.NumberFieldPlaceMvpoly148

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H Matrix MvPolynomial Filter Topology Metric
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8 aux_sym_138)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958 Indep)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3)
open Module (finrank)
section
variable {s : ℕ} {κ K : Type} [Field K] (R : ℕ)
def AuxNs4661 (w : Fin s → K) (z : K) : Prop := ∃ Q : MvPolynomial (Option (Fin s)) ℤ, aux_sym_4958 Q R (2 ^ R) ∧
  aeval (fun o : Option _ => o.elim z w) Q = 0 ∧ aeval (fun o : Option _ => o.elim z w) (pderiv none Q) ≠ 0
variable (η : κ → ℂ) (I : Fin s → κ)
def AuxStruct28 : Prop := AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, AuxNs4661 R (η ∘ I) (η j)
def aux_sym_4592 (a b : MvPolynomial κ ℂ) (S : Set κ) (Q : Polynomial (MvPolynomial S ℂ)) : Prop := Q.Monic ∧
  ∀ y ∈ aux_sym_3093 η, eval y b ≠ 0 → Q.eval₂ (eval fun j : S => y j) (eval y a / eval y b) = 0
def mvpolyDetComplexDef [Fintype κ] {ι : Type} (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (aux_sym_8737 s → κ → ℂ) → aux_sym_8737 s → ℂ) (m i e : ℕ) (C : ℝ), m + i + e ≤ R ∧ eval η h ≠ 0 ∧
    (∀ β w, aux_sym_4509 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → AuxNs251 A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, aux_sym_4509 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0
end
def auxDef_5044 (P : ∀ {s : ℕ} {κ : Type} [Fintype κ], (κ → ℂ) → (Fin s → κ) → ℕ → Prop) : Prop :=
  ∀ (s : ℕ) (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ) (R : ℕ), aux_sym_6058 R → Fintype.card κ ≤ R → AuxStruct28 R η I → P η I R

def auxDef_13442 : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (f : ℕ → ℕ) (R : ℕ), aux_sym_6058 R → (∀ j, IsAlgebraic ℚ (x j)) → (∀ n, A 1 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card κ, ∃ (s : ℕ) (I : Fin s → κ) (η : κ → ℂ), AuxStruct28 (A 1 (f^[i] R)) η I ∧ x ∈ aux_sym_3093 η ∧ Indep (x ∘ I) (f^[i + 1] R)
def complexDef_104 : Prop := auxDef_5044 fun η I R => ∀ z : ℂ, aux_sym_9152 ℂ R η z → AuxNs4661 (A 5 R) (η ∘ I) z
def auxDef_6252 : Prop := auxDef_5044 fun {s κ} _ η I R => ∀ (ι : Type) [Fintype ι] (π : ι → κ) (I' : Fin s → ι), π ∘ I' = I →
  ∀ x ∈ aux_sym_3093 (η ∘ π), Indep (x ∘ I') (A 1 R) → ∃ y ∈ aux_sym_3093 η, y ∘ π = x
def auxDef_7525 : Prop := auxDef_5044 fun η I R => ∀ x ∈ aux_sym_3093 η, Indep (x ∘ I) (A 9 R) → Eqv auxDef_12410 R () x () η
def auxDef_9806 : Prop := auxDef_5044 fun η _ R => ∃ τ : ℂ ≃+* ℂ, (∀ a ∈ aux_sym_4014, τ a = a) ∧ ∀ j, ‖τ (η j)‖ ≤ A 1 R
def idealDef_80 : Prop := auxDef_5044 fun η _ R => mvpolyIdealComplexDef_8 aux_sym_4014 η = Ideal.span {f ∈ mvpolyIdealComplexDef_8 aux_sym_4014 η | AuxNs30 (A 11 R) f}

def auxDef_6351 : Prop := auxDef_5044 fun η _ R => ∀ a b (C : ℝ), b ∉ mvpolyIdealComplexDef_8 aux_sym_4014 η →
  (∀ y ∈ aux_sym_3093 η, eval y b ≠ 0 → ‖eval y a / eval y b‖ ≤ C * (1 + ‖y‖) ^ R) →
  ∃ a' b', a'.totalDegree ≤ A 2 R ∧ b'.totalDegree ≤ A 2 R ∧ b' ∉ mvpolyIdealComplexDef_8 aux_sym_4014 η ∧ a * b' - a' * b ∈ mvpolyIdealComplexDef_8 aux_sym_4014 η
def mvpolyPolyCoeffDef_2 : Prop := auxDef_5044 fun η _ R => ∀ a b S Q, a.totalDegree ≤ R → b.totalDegree ≤ R → aux_sym_4592 η a b S Q →
  ∃ Q', aux_sym_4592 η a b S Q' ∧ Q'.natDegree ≤ A 20 R ∧ ∀ i, (Q'.coeff i).totalDegree ≤ A 20 R
def mvpolyPolyComplexDef_24 : Prop := auxDef_5044 fun {_ κ} _ η _ R => ∀ (τ : Type) [Fintype τ] a b (g : τ → MvPolynomial κ ℂ) (S : τ → Set κ),
  Fintype.card τ ≤ R → a.totalDegree ≤ R → b.totalDegree ≤ R → a * b ∉ mvpolyIdealComplexDef_8 aux_sym_4014 η →
  (∀ t, AuxNs30 R (g t) ∧ ∃ Q, aux_sym_4592 η (a * g t) b (S t) Q) → ∃ a' b', AuxNs30 (A 40 R) a' ∧ AuxNs30 (A 40 R) b' ∧ a' * b' ∉ mvpolyIdealComplexDef_8 aux_sym_4014 η ∧
    ∀ t, ∃ Q, aux_sym_4592 η (a' * g t) b' (S t) Q ∧ Q.natDegree ≤ A 40 R ∧ ∀ i, AuxNs30 (A 40 R) (Q.coeff i)
def auxDef_1254 : Prop := ∀ (k : AuxStruct297) (σ : Type) [Fintype σ] (R : ℕ) (Q : Polynomial (MvPolynomial σ ℂ)) (v : AbsoluteValue k ℝ) (s : ℝ)
  (y : σ → k) (ω : k), aux_sym_6058 R → Fintype.card σ ≤ R → (∀ z : ℂ, aux_sym_1701 R z → z ∈ k) → Q.Monic → Q.natDegree ≤ R → (∀ i, AuxNs30 R (Q.coeff i)) →
  0 ≤ s → (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → (∀ j, v (y j) ≤ 1) → Q.eval₂ (eval fun j => (y j : ℂ)) ω = 0 →
    v (R.factorial * ω) ≤ Real.exp (A 1 R * s)
def derivationMvpolyCardDef : Prop := ∀ (K κ : Type) [Field K] [CharZero K] [Fintype κ] (s R : ℕ) (δ : Fin s → Derivation ℚ K K) (e : κ → K) (I : Fin s → κ),
  aux_sym_6058 R → Fintype.card κ ≤ R → aux_sym_3900.AuxStruct23 δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) → (∀ j, AuxNs4661 R (e ∘ I) (e j)) → ∀ n ≤ R,
  let L := aux_sym_3900.aux_sym_899 δ (Set.range e ∪ Set.range e⁻¹) n
  L.ncard ≤ A 1 R ∧ ∀ q ∈ L, ∃ a b : MvPolynomial κ ℤ, AuxNs30 (A 1 R) a ∧ AuxNs30 (A 1 R) b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
def complexDef_655 : Prop := auxDef_5044 fun {_ κ} _ η I R => ∀ (ι : Type) [Fintype ι] (J : ι → κ) (k : AuxStruct297) [NumberField k] (y : κ → k),
  Fintype.card ι ≤ R → (∀ a, I a ∈ Set.range J) → (∃ c, η (J c) = 1) → mvpolyDetComplexDef R η I J → (fun j => (y j : ℂ)) ∈ aux_sym_3093 η →
  Indep (y ∘ I) (A 70 R) → (∀ z : ℂ, aux_sym_1701 (A 60 R) z → z ∈ k) → complexDef_631 (fun c => (y (J c) : ℂ)) ≤ A 70 R * (finrankLogDef_3 k + finrank ℚ k)
def auxDef_5203 : Prop := AuxNs893.H.numberFieldPlaceMvpolyDef_36 (aux_sym_3620.aux_sym_8248 20) → AuxNs893.H.numberFieldCardDef_7 → complexDef_104 → auxDef_6252 → auxDef_6351 → mvpolyPolyComplexDef_24 → auxDef_1254 → derivationMvpolyCardDef → complexDef_655

def auxDef_12860 : Prop := ∀ (ι : Type) (b : ι → ℂ) (i₀ : ι) (S : ℕ), Summable b → b i₀ ≠ 0 → ∑' i, ‖b i‖ ≤ S * ‖b i₀‖ →
  ∃ j, 0 < j ∧ j ≤ 8 * S ^ 2 ∧ ∑' i, b i ^ j ≠ 0
def mvpolyComplexAnalyticDef_5 : Prop := ∀ s N ρ (e : Fin ρ → aux_sym_8737 s → ℂ) (z : aux_sym_8737 s → aux_sym_8737 N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ᶠ q in 𝓝 p, ∃ (ρ' : ℕ) (σ : AuxNs133 s ρ ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    aux_decl_357 (aux_sym_8325 s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) q ≠ 0
def detComplexAnalyticDef_5 : Prop := ∀ s i, ∃ m ≤ A 1 (s + i), ∀ (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) (h : aux_sym_8737 s → ℂ) (f : AuxNs133 s i → aux_sym_8737 s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    aux_decl_357 A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (AuxNs133 s i) * aux_decl_357 (aux_sym_8325 s) f p
def complexAnalyticEventuallyDef_8 : Prop := ∀ (D : AuxStruct54) (c : AuxStruct68 D) U y₁, D.aux_sym_5787 U y₁ → ∃ ρ ≤ A 1 D.n, ∃ g : Fin ρ → aux_sym_5046 D.n ℂ,
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.aux_sym_179 U y₁, ∑ a, b a * D.aux_sym_9256 (g a) x = 0) → b = 0) ∧ ∀ y₂ ∈ D.aux_sym_179 U y₁,
    ∀ s i ρ' (σ : AuxNs133 s i ≃ Fin ρ ⊕ Fin ρ') P, ∃ C : ℝ, ∃ e ≤ A 2 (s + i + D.n), ∀ y ∈ D.aux_sym_179 U y₁, ∃ t, aux_sym_4497 D t ∧ t * t = 1 ∧ t *ᵥ y₂ = y ∧
      ∀ z w A (x : ℝ), AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.aux_sym_179 U y₁) → 1 ≤ x →
        (∀ j, AuxNs251 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₂ j) w x) → ‖aux_decl_357 A (aux_sym_6674 c g P σ z) w‖ ^ 2 ≤ C * aux_decl_156 D y * x ^ e
section
variable {D : AuxStruct54} (C : D.AuxNs171)
def aux_decl_598 (M M' : ℕ) (α : aux_sym_5046 D.n ℚ) (u : (Fin (C.r M) → ℂ) × (Fin (C.r M') → ℂ)) : Prop :=
  ∃ x ∈ D.X, aux_sym_9078.aux_sym_5591 (C.θ M x) u.1 ∧ aux_sym_9078.aux_sym_5591 (C.θ M' (aux_sym_192 D α x)) u.2
structure AuxNs591 (b M : ℕ) {a : ℕ} (𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ) : Prop where
  lv : AuxNs5727 M 𝒜 ∧ 𝒜 0 = 1
  sz : M + a + C.r M + C.r 3 + D.n ≤ b ∧ aux_sym_1701 b (C.ζ M) ∧ aux_sym_1701 b (C.ζ 3)
  aux_sym_3724 : (∀ i, aux_sym_7604 b (aux_decl_598 C M 3 (𝒜 i))) ∧ ∀ γ ∈ D.aux_sym_5807 3, aux_sym_7604 b (aux_decl_598 C M M (aux_sym_5088 γ))
structure aux_decl_639 (c : AuxStruct68 D) (F : ℕ → ℕ) (R : ℕ) : Prop where
  sz : aux_sym_6058 R ∧ D.n + C.r 3 ≤ R ∧ ∃ k ≤ R, ∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i
  con : ∀ y ∈ D.X, 1 ≤ R * (1 + ‖y‖) ^ R * aux_decl_156 D y ∧ ∃ γ ∈ D.aux_sym_5807 3, complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3) y * ‖aux_sym_47 γ y‖ ≤ R
  mul : ∃ e ≤ R, ∃ u : D.aux_sym_5807 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ R ∧ ∀ y ∈ D.X, ∀ γ : D.aux_sym_5807 3, aux_decl_156 D (aux_sym_47 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
  aux_sym_5457 : ∃ v₁ ∈ c.Ω, ∃ ε > (0 : ℝ), ∃ e ≤ R, ∀ t r, aux_sym_4497 D t → r = ε * complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) ^ e →
    ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖aux_sym_138 (C.θ 3) i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => aux_sym_138 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖aux_sym_138 (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => aux_sym_138 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
  dep : ∀ m, ∃ q ≤ F (R + m), ∃ a > (0 : ℝ), 0 < q ∧ ∀ y ∈ D.X, ∃ α, aux_sym_8996 D q α ∧
    a * complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3) y ≤ complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3) (aux_sym_192 D α y) ^ m
  fin : ∀ q, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ), AuxNs591 C (F (R + q)) M 𝒜 ∧
    ∀ α, aux_sym_8996 D q α → ∃ i, ∃ δ ∈ D.aux_sym_5807 3, α = aux_sym_5088 δ * 𝒜 i
end
def auxDef_3778 (P : ∀ {D : AuxStruct54}, D.AuxNs171 → AuxStruct68 D → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ (D : AuxStruct54) (C : D.AuxNs171) c F R, AuxStruct114 F → aux_decl_639 C c F R → P C c F R
def complexAnalyticNormDef_2 : Prop := auxDef_3778 fun {D} C c F R => ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (B : ℝ), 0 < q ∧ q + e ≤ F^[3] (R + i + m) ∧ ∀ t, aux_sym_4497 D t →
  ∃ (α : aux_sym_5046 D.n ℚ) (i₀ : _), aux_sym_8996 D q α ∧ (∀ j, ‖aux_sym_138 (C.θ 3) i₀ (aux_sym_192 D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) (v : aux_sym_8737 s → aux_sym_8737 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, AuxNs251 A i (fun w' => aux_sym_138 (C.θ 3) i₀ (aux_sym_192 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, AuxNs251 A i (fun w' => v w' j - v₁ j) w x') ∧ complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ e
def auxDef_6612 : Prop := auxDef_3778 fun {D} C _ F R => ∀ p₁ ∈ D.X, ∀ (c₁ : _) (s X : ℕ) (I : Fin s → _), C.θ 3 p₁ c₁ ≠ 0 → ‖p₁‖ ≤ X →
  AuxNs2654 (aux_sym_138 (C.θ 3) c₁ p₁) I → ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ mvpolyIdealComplexDef_8 aux_sym_4014 (aux_sym_138 (C.θ 3) c₁ p) = mvpolyIdealComplexDef_8 aux_sym_4014 (aux_sym_138 (C.θ 3) c₁ p₁) ∧
    ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ) (c₀ : _), AuxNs591 C (F^[9] R) M 𝒜 ∧ C.θ M p c₀ ≠ 0 ∧
      mvpolyDetComplexDef (F^[9] (R + X)) (aux_sym_36 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def auxDef_1196 : Prop := auxDef_12860 → mvpolyComplexAnalyticDef_5 → detComplexAnalyticDef_5 → complexAnalyticEventuallyDef_8 → complexAnalyticNormDef_2 → auxDef_6612

def auxDef_1665 (P : ∀ {D : AuxStruct54} (_ : D.AuxNs171) (_ _ : ℕ) {a : ℕ}, (Fin (a + 1) → aux_sym_5046 D.n ℚ) → Prop) : Prop :=
  ∀ (D : AuxStruct54) (C : D.AuxNs171) b M a (𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ), aux_sym_6058 b → AuxNs591 C b M 𝒜 → P C b M 𝒜
def auxDef_11346 : Prop := auxDef_1665 fun {D} C b M _ 𝒜 => ∀ c₁, (aux_sym_7604 (A 3 b) fun u => ∃ x ∈ D.X, C.θ 3 x c₁ ≠ 0 ∧ aux_sym_138 (C.θ 3) c₁ x = u) ∧
  ∀ p ∈ D.X, C.θ 3 p c₁ ≠ 0 → ∀ c₀ j, aux_sym_9152 ℂ (A 7 b) (aux_sym_138 (C.θ 3) c₁ p) (aux_sym_36 C M 𝒜 c₀ p j)
def auxDef_9714 : Prop := auxDef_1665 fun {D} C b M _ _ => Ab (A 30 b) fun _ O => ∀ x ∈ D.X, ∀ γ ∈ D.aux_sym_5807 3, ∀ c₀, ¬ aux_sym_9380 C x O → C.θ M x c₀ ≠ 0 →
  C.θ M (aux_sym_47 γ x) c₀ ≠ 0 → (∀ i, aux_sym_138 (C.θ M) c₀ x i ∈ O ∧ O.valuation (aux_sym_138 (C.θ M) c₀ (aux_sym_47 γ x) i - aux_sym_138 (C.θ M) c₀ x i) < 1) → γ ∈ D.aux_sym_5807 M
def numberFieldFinrankComplexDef_6 : Prop := auxDef_1665 fun {D} C b M _ 𝒜 => ∀ y (k : AuxStruct297) [NumberField k] (r : ℝ), C.AuxStruct101 k y → aux_sym_644 C k y r → ∀ x ∈ D.X,
  aux_sym_9078.aux_sym_5591 (C.θ 3 y) (C.θ 3 x) → ∀ c₀, ∃ (k' : AuxStruct297) (_ : NumberField k'), (∀ j, aux_sym_36 C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, aux_sym_1701 b z → z ∈ k') ∧
    finrankLogDef_3 k' + finrank ℚ k' ≤ (finrank ℚ k + 2) ^ A 33 b * (r + 1)
def aux_sym_7072 : Prop := auxDef_3778 fun C _ F R => ∃ c ≤ aux_sym_17 (aux_sym_8270 F) R, ∀ y (k : AuxStruct297) [NumberField k] (r : ℝ), C.AuxStruct101 k y → aux_sym_644 C k y r →
  C.AuxNs211 k y ((finrank ℚ k + 2) ^ c * (r + 1))
def auxDef_5894 : Prop := auxDef_13442 → complexDef_104 → auxDef_6252 → auxDef_7525 → auxDef_9806 → complexDef_655 → auxDef_6612 → auxDef_11346 → numberFieldFinrankComplexDef_6 → aux_sym_7072
end aux_sym_4729.Z
