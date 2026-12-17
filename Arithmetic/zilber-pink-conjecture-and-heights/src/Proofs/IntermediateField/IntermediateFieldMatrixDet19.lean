import Proofs.Derivation.DerivationMatrixDet49

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open scoped Classical

variable {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ)
abbrev aux_sym_5908 (T : aux_sym_6157) := T.R ≃ₐ[aux_sym_4014] T.R
abbrev aux_sym_2678 (T : aux_sym_6157) := T.R →ₐ[aux_sym_4014] AuxNs30 T ℂ
def AuxNs34 (A : Subgroup T.G) : Prop := A ∈ T.Op ∧ A ≤ m.Γ ∧ (A.subgroupOf m.Γ).Normal
abbrev aux_sym_4629 (g : T.G) (A : Subgroup T.G) : Subgroup T.G := A.comap (MulAut.conj g).toMonoidHom
structure aux_sym_10325 (q : ℕ) (s : ℂˣ) (g : T.G) (Φ : aux_sym_5908 T) (x : T.X) (I : aux_sym_6119 m) (τ : aux_sym_2678 T) : Prop where
  aux_sym_2728 : auxDef_1495 m V x I τ ∧ m.AuxNs243 aux_sym_4014 x
  pb : aux_sym_5800 s g Φ ∧ s • g • x = x
  fr : ∀ i, aux_sym_4592 V (τ (Φ (m.z i))) ∧ ∀ j, aux_sym_10453 V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def aux_sym_3981 (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a ^ q) < 1
def aux_sym_8053 (σ : ℂ ≃+* ℂ) (Ψ : T.R ≃+* T.R) (A : Subgroup T.G) (x : T.X) : Prop :=
  T.AuxNs6449 σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧ (∀ f, Ψ f ∈ T.aux_sym_35 A ↔ f ∈ T.aux_sym_35 A) ∧ T.aux_sym_8306 σ Ψ A x x
def aux_sym_7418 (τ : aux_sym_2678 T) (w : ValuationSubring T.Ω) : Prop :=
  m.AuxNs417 V w ∧ ∀ f, aux_sym_4592 V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ aux_sym_10453 V (τ f))
def aux_sym_7508 (w : ValuationSubring T.Ω) (A : Subgroup T.G) (y : T.X) : Prop :=
  m.aux_sym_3628 V y ∧ ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → V.valuation (T.ev y f) < 1
def aux_sym_7723 (Φ : aux_sym_5908 T) (A : Subgroup T.G) (y : T.X) : Prop := ∃ e ∈ m.B V A, V.valuation (T.ev y e) = 1 ∧ ∀ i, e * Φ (m.z i) ∈ m.B V A

namespace aux_sym_7922
def auxDef_3080 : Prop := auxDef_10322 fun _ m V p => ∀ A, AuxNs34 m A → ¬ p ∣ A.relIndex m.Γ → m.aux_sym_9612 V A
def auxDef_11297 : Prop := ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412) V p (g : T.G) A A', T.complexDef_576 → AuxStruct77 m V p → AuxStruct77 m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.aux_sym_9612 V A →
  m'.aux_sym_9612 V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.aux_sym_3628 V (s • x)) ↔ ∃ s : ℂˣ, m'.aux_sym_3628 V (s • g • x)) → m.AuxNs199 V m' g
def auxDef_11956 : Prop := ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412), (∀ g, aux_sym_3372 fun _ V => m.AuxNs199 V m' g) ∧ ∀ x, m.AuxNs243 aux_sym_4014 x → aux_sym_3372 fun _ V => m.aux_sym_3628 V x
def auxDef_5076 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412), T.complexDef_576 → aux_sym_3372 fun p V => AuxStruct77 m V p
end aux_sym_7922

def auxDef_3783 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) A, A ∈ T.Op → (∀ (L : Type) [CommRing L] [IsDomain L] (a b : T.R →+* L) B, B ≤ m.Γ →
    (∀ f ∈ T.aux_sym_35 B, a f = b f) → ∃ γ ∈ B, ∀ f ∈ T.aux_sym_35 A, a f = b (T.ρ γ f)) ∧
  ∀ a : T.R →ₐ[aux_sym_4014] ℂ, (∃ c ∈ m.χ, a (m.aux_sym_176 c) ≠ 0) → ∃ y, ∀ f ∈ T.aux_sym_35 A, a f = T.ev y f
def sumDef_197 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) A, AuxNs34 m A → ∀ c ∈ m.χ, ∃ (N l : ℕ) (d : Fin l → ℕ) (a b : Fin l → T.R),
  (∀ i, a i ∈ T.aux_sym_35 A ∧ b i ∈ T.aux_sym_35 A ∧ T.aux_sym_235 (d i) (a i)) ∧ ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (b i) = if γ ∈ A then m.aux_sym_176 c ^ N else 0
def auxDef_8059 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) (E : Set T.R) f, E.Finite → (∀ γ ∈ m.Γ, (∀ e ∈ E, T.ρ γ e = e) → T.ρ γ f = f) →
  T.ι f ∈ aux_sym_10258 T ⊤ (.range m.z ∪ E)
def auxDef_2013 : Prop := auxDef_10322 fun T m V _ => ∀ A x I τ, A ∈ T.Op → A ≤ m.Γ → auxDef_1495 m V x I τ → ∀ τ' : aux_sym_2678 T,
  (∀ f ∈ T.aux_sym_35 A, constantCoeff (τ' f) = T.ev x f) → (∀ b, τ' (m.z (I b)) = τ (m.z (I b))) → ∀ f ∈ T.aux_sym_35 A, τ' f = τ f
def ringHomComplexCoeffDef_4 : Prop := auxDef_10322 fun T m V _ => ∀ x I τ, auxDef_1495 m V x I τ → (m.AuxNs243 aux_sym_4014 x → ∀ f a, coeff a (τ f) ∈ aux_sym_4014) ∧
  ∀ σ Ψ, ∀ A ∈ T.Op, A ≤ m.Γ → T.AuxNs6449 σ Ψ → (∀ i, Ψ (m.z i) = m.z i) → T.aux_sym_8306 σ Ψ A x x → ∀ f ∈ T.aux_sym_35 A,
    τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f)
def complexCoeffDef_5 : Prop := ∀ (V : ValuationSubring ℂ) (r : ℕ) (F d : MvPowerSeries (Fin r) ℂ), d ≠ 0 → (∀ a, coeff a F ∈ aux_sym_4014 ∧ coeff a d ∈ aux_sym_4014) →
  (∀ n, aux_sym_4592 V (d * F ^ n)) → aux_sym_4592 V F
def idealRingHomDef_3 : Prop := auxDef_10322 fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.aux_sym_9612 V A → (∀ x I τ, auxDef_1495 m V x I τ → ∀ f ∈ m.B V A, aux_sym_4592 V (τ f)) ∧
  ∀ (L : Type) [CommRing L] [IsDomain L] (𝔪 : Ideal L) (a b : m.B V A →+* L), 𝔪 ≠ ⊤ → (∀ f, f.1 ∈ m.A V ⊤ → a f = b f) →
    (∃ c ∈ m.χ, ∀ f, f.1 = m.aux_sym_176 c → IsUnit (a f)) → (∀ f, a f - b f ∈ 𝔪) → a = b
def finsetSumDef_22 : Prop := auxDef_10322 fun T m V _ => m.B V m.Γ = m.A V ⊤ ∧ ∀ A f, (f ∈ m.B V A ↔ f ∈ T.aux_sym_35 A ∧ IsIntegral (m.A V ⊤) f) ∧
  (f ∈ m.B V A → ∃ (N : ℕ) (u : ℕ → T.R), (∀ j, T.aux_sym_235 j (u j) ∧ u j ∈ m.B V A) ∧ f = ∑ j ∈ Finset.range N, u j)
def auxDef_5237 : Prop := auxDef_10322 fun _ m V _ => ∀ x I τ, auxDef_1495 m V x I τ → ∃ w, aux_sym_7418 m V τ w
def auxDef_1029 : Prop := auxDef_10322 fun T m V _ => ∀ w, m.AuxNs417 V w → ∀ A ∈ T.Op, ∀ y, m.aux_sym_3628 V y → ∃ γ ∈ m.Γ, aux_sym_7508 m V w A (γ • y)

def finsetDef_129 : Prop := auxDef_10322 fun T m V _ => ∀ x I τ, auxDef_1495 m V x I τ → m.AuxNs243 aux_sym_4014 x → ∀ E : Finset T.R,
  (∀ f ∈ E, ∀ γ ∈ m.Γ, aux_sym_4592 V (τ (T.ρ γ f))) → ∃ A, AuxNs34 m A ∧ m.aux_sym_9612 V A ∧ ∀ f ∈ E, f ∈ T.aux_sym_35 A
def complexListProdDef_2 : Prop := auxDef_13107 fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ, AuxStruct302 p r x s δ Φ φ →
  (∀ j l, (List.ofFn φ).prod (r (aux_sym_5491 m V j) / r (aux_sym_5491 m V l)) = (r (aux_sym_5491 m V j) / r (aux_sym_5491 m V l)) ^ p) → ∀ (t : ℂˣ) I τ,
    auxDef_1495 m V (t • x) I τ → m.AuxNs243 aux_sym_4014 (t • x) → ∃ s' Φ', aux_sym_10325 m V p s' (List.ofFn δ).prod Φ' (t • x) I τ

def aux_sym_4497 : Prop := auxDef_10322 fun T m V p => ∀ s g Φ x I τ A, aux_sym_10325 m V p s g Φ x I τ → AuxNs34 m A →
  (∀ γ ∈ m.Γ, (∀ f ∈ T.aux_sym_35 A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) → m.aux_sym_9612 V A
def auxDef_9744 (P : ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) (_ : ValuationSubring ℂ) (_ : ℕ) (_ : ℂˣ) (_ : T.G) (_ : aux_sym_5908 T) (_ : aux_sym_2678 T)
    (_ : ℂ ≃+* ℂ) (_ : T.R ≃+* T.R), Subgroup T.G → Prop) : Prop := auxDef_10322 fun T m V p => ∀ (e : ℕ) s g Φ x I τ σ Ψ A,
  aux_sym_10325 m V (p ^ e) s g Φ x I τ → aux_sym_3981 V (p ^ e) σ → aux_sym_8053 m σ Ψ A x → AuxNs34 m A → m.aux_sym_9612 V A → P T m V (p ^ e) s g Φ τ σ Ψ A
def auxDef_8122 : Prop := auxDef_9744 fun T m V q _ _ Φ τ _ Ψ A => (∀ f, Ψ f ∈ m.B V A ↔ f ∈ m.B V A) ∧ ∀ j, ∀ f ∈ m.B V A, T.aux_sym_235 j f →
  aux_sym_4592 V (τ (Φ (Ψ f))) ∧ ∀ i, aux_sym_10453 V (τ (m.z i ^ (q * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ q))
def auxDef_1261 : Prop := auxDef_9744 fun T m V _ _ g _ _ _ Ψ A => m.auxDef_5809 V → ∀ γ ∈ m.Γ, ∃ d ∈ m.Γ ⊓ aux_sym_4629 g m.Γ,
  d⁻¹ * γ ^ (aux_sym_9982 m m g).factorial ∈ A ∧ ∀ f ∈ T.aux_sym_35 A, Ψ (T.ρ d f) = T.ρ (g * d * g⁻¹) (Ψ f)
def complexDef_511 : Prop := auxDef_9744 fun T m V q s g Φ τ σ Ψ A => ∀ w A' y y', aux_sym_7418 m V τ w → A' ≤ A ⊓ aux_sym_4629 g A → aux_sym_7508 m V w A' y → m.aux_sym_3628 V (s • g • y) →
  aux_sym_7723 m V Φ A' y → T.aux_sym_8306 σ Ψ A y y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev y f) - T.ev y f ^ q) < 1) →
    ∃ t : ℂˣ, m.aux_sym_2711 V A (t • g • y) y'

variable {m} in
def aux_sym_3558 (x : T.X) (I : aux_sym_6119 m) (τ : aux_sym_2678 T) (F : aux_sym_5908 T) : Matrix (Fin T.n) (Fin T.n) ℂ := of fun b c =>
  coeff (.single c.succ 1) (τ (F (m.z (I b.succ)))) - T.ev x (m.z (I b.succ)) * coeff (.single c.succ 1) (τ (F (m.z (I 0))))
def aux_sym_3340 (p : ℕ) (Φ : aux_sym_5908 T) (τ : aux_sym_2678 T) : Prop := ∀ i j a, coeff a (τ (Φ (m.z i) * m.z j ^ p - Φ (m.z j) * m.z i ^ p)) / p ∈ V
def auxDef_12607 : Prop := auxDef_10322 fun T m V _ => ∀ x I τ v, auxDef_1495 m V x I τ → T.ev x (m.z (I 0)) = 1 → aux_sym_3127 m x v → ∃ P : Matrix _ _ ℂ, P.det ≠ 0 ∧
  ∀ s g F (l : Fin T.n → ℂ), aux_sym_5800 s g F → s • g • x = x → (∀ i f, v i (F f) = l i * v i f) → aux_sym_3558 x I τ F * P = P * diagonal l
def primeComplexDef_12 : Prop := ∀ (V : ValuationSubring ℂ) (p : ℕ) (a : ℂ), p.Prime → V.valuation p < 1 → a ∈ aux_sym_4014 → V.valuation a < 1 →
  (∀ σ, aux_sym_3981 V 1 σ → σ a = a) → a / p ∈ V
def ringHomDef_24 : Prop := ∀ (V : ValuationSubring ℂ) (p r : ℕ) (π : ℂ) (ψ : Fin r → MvPowerSeries (Fin r) ℂ) (S₀ : Fin r → ℂ)
  (𝒪 : Subring (MvPowerSeries (Fin r) ℂ)), p.Prime → V.valuation p < 1 → π ^ (p - 1) = -p →
  (∀ F, F ∈ 𝒪 ↔ aux_sym_4592 V F ∧ ∀ a, coeff a F ∈ aux_sym_4014) → (∀ b, ψ b ∈ 𝒪 ∧ constantCoeff (ψ b) = 0 ∧ S₀ b ∈ V ∧ S₀ b ∈ aux_sym_4014 ∧
    V.valuation (S₀ b ^ p - ∑ c, coeff (.single c 1) (ψ b) * S₀ c) < 1) →
  V.valuation (of fun b c => coeff (.single c 1) (ψ b)).det = 1 → ∃ ε : 𝒪 →+* ℂ, (∀ F a, F.1 = C a → ε F = a) ∧
    (∀ F G : 𝒪, F.1 = subst (fun b => MvPowerSeries.X b ^ p + p • ψ b) G.1 → ε F = constantCoeff G.1) ∧ ∀ F, ε F ∈ aux_sym_4014 →
      V.valuation ((ε F - constantCoeff F.1) / π - ∑ c, coeff (.single c 1) F.1 * S₀ c) < 1
def detComplexCoeffDef : Prop := auxDef_10322 fun T m V p => ∀ s g Φ x I τ A (π : ℂ) (S₀ : Fin T.n → ℂ), aux_sym_10325 m V p s g Φ x I τ → aux_sym_3340 m V p Φ τ →
  T.ev x (m.z (I 0)) = 1 → V.valuation ((p : ℂ)⁻¹ • aux_sym_3558 x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ → (∀ f ∈ m.B V A, aux_sym_4592 V (τ f)) →
  π ^ (p - 1) = -p → (∀ b, S₀ b ∈ V ∧ S₀ b ∈ aux_sym_4014 ∧ V.valuation (S₀ b ^ p - (((p : ℂ)⁻¹ • aux_sym_3558 x I τ Φ) *ᵥ S₀) b) < 1) →
  ∃ y, (∃ a ∈ A, ∃ t : ℂˣ, t • g • y = a • x) ∧ m.AuxNs243 aux_sym_4014 y ∧ ∀ f ∈ T.aux_sym_35 A, aux_sym_4592 V (τ f) →
    V.valuation ((T.ev y f - T.ev x f) / π - ∑ c : Fin T.n, coeff (.single c.succ 1) (τ f) * S₀ c) < 1
def auxDef_7541 : Prop := auxDef_10322 fun T m V p => ∀ s g Φ x I τ A (π : ℂ) s' θ Θ σ, aux_sym_10325 m V p s g Φ x I τ → aux_sym_3340 m V p Φ τ → T.ev x (m.z (I 0)) = 1 →
  V.valuation ((p : ℂ)⁻¹ • aux_sym_3558 x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ ⊓ aux_sym_4629 θ m.Γ → (∀ f ∈ m.B V A, aux_sym_4592 V (τ f)) → π ^ (p - 1) = -p →
  aux_sym_5800 s' θ Θ → s' • θ • x = x → (∀ i, aux_sym_4592 V (τ (Θ (m.z i)))) → aux_sym_3981 V 1 σ → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
  (∀ a ∈ A, ∃ t : ℂ, ∀ i, σ (T.ev (g⁻¹ • a • x) (m.z i)) = t * T.ev (θ • g⁻¹ • a • x) (m.z i)) →
    ∀ b c, V.valuation (aux_sym_3558 x I τ Θ b c - if b = c then σ π / π else 0) < 1

def AuxNs6466 (Δ : Subgroup T.G) (x : T.X) (f : T.R) : Prop := ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → V.valuation (T.ev (t • η • x) f) < 1
def aux_sym_10647 (Δ : Subgroup T.G) (x : T.X) : Prop := ∀ a : m.A V ⊤, AuxNs6466 V Δ x a.1 → a ∈ m.aux_sym_251 V ⊤
def auxDef_2385 (f : T.R) : Prop := ∀ w, m.AuxNs417 V w → w.valuation (T.ι f) < 1
def aux_sym_7328 (Δ : Subgroup T.G) : Prop := ∀ η ∈ Δ, m.AuxNs199 V m η ∧ ∀ y I τ, auxDef_1495 m V y I τ → ∀ i, aux_sym_4592 V (τ (T.ρ η (m.z i)))
def coeffDef_22 : Prop := auxDef_10322 fun T m V _ => ∀ Δ x I τ, aux_sym_7328 m V Δ → auxDef_1495 m V x I τ → (∀ j, ∀ f ∈ m.B V ⊥, T.aux_sym_235 j f →
  (∀ y I τ, auxDef_1495 m V y I τ → aux_sym_4592 V (τ f)) → AuxNs6466 V Δ x f → ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → aux_sym_10647 m V Δ x
def subgroupDef_21 : Prop := auxDef_10322 fun T m V _ => (∀ f ∈ m.B V ⊥, auxDef_2385 m V f → ∀ y, m.aux_sym_3628 V y → V.valuation (T.ev y f) < 1) ∧
  ∀ Δ x, aux_sym_7328 m V Δ → m.Γ ≤ Δ → m.aux_sym_3628 V x → aux_sym_10647 m V Δ x → (∀ f ∈ m.B V ⊥, AuxNs6466 V Δ x f → auxDef_2385 m V f) ∧
    (m.auxDef_5809 V → m.AuxNs243 aux_sym_4014 x → ∀ Δ' : Subgroup T.G, Δ'.relIndex Δ ≠ 0 → ∀ f ∈ m.B V ⊥, ∀ f' ∈ m.B V ⊥,
      (∀ y I τ, auxDef_1495 m V y I τ → m.AuxNs243 aux_sym_4014 y → aux_sym_4592 V (τ f) ∧ aux_sym_4592 V (τ f')) → AuxNs6466 V Δ' x (f * f') → auxDef_2385 m V f ∨ auxDef_2385 m V f')
structure aux_sym_8736 (T T₁ : aux_sym_6157) where
  l : T₁.X → T.X
  N : ℕ
  lam : Fin N → T.R →ₐ[aux_sym_4014] T₁.R
  s : Fin N → T₁.X → ℂ
  b : ℕ
  ev : 0 < b ∧ ∀ a j f, T.aux_sym_235 j f → T₁.aux_sym_235 (b * j) (lam a f) ∧ ∀ y, T₁.ev y (lam a f) = s a y ^ j * T.ev (l y) f
  aux_sym_5928 : ∀ y, ∃ a, s a y ≠ 0
def auxDef_11408 : Prop := ∀ (T T₁ : aux_sym_6157) (m : T.aux_sym_6412) (m₁ : T₁.aux_sym_6412) (L : aux_sym_8736 T T₁), (aux_sym_3372 fun _ V => (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧
    ∀ y, m₁.aux_sym_3628 V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.aux_sym_3628 V (t • L.l y)) ∧
  ∀ V p x I τ a y (t : ℂˣ) (τ₁ : aux_sym_2678 T₁), AuxStruct77 m V p → auxDef_1495 m V x I τ → t.1 = L.s a y → x = t • L.l y →
    (∀ f, constantCoeff (τ₁ f) = T₁.ev y f) → ∀ f c, coeff (.single c 1) (τ₁ (L.lam a f)) =
      ∑ b, coeff (.single b 1) (τ f) * coeff (.single c 1) (τ₁ (L.lam a (m.z (I b))))

def auxDef_12477 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) (E : Finset T.R), aux_sym_3372 fun _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.aux_sym_3628 V x →
  m.AuxNs243 k x → (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    ∀ f ∈ E, σ (T.ev x f) = T.ev x f
structure Ext {T' : aux_sym_6157} (m' : T'.aux_sym_6412) where
  x : T'.X ≃ T.X
  g : T'.G ≃* T.G
  r : T.R →ₐ[aux_sym_4014] T'.R
  κ : m'.κ ≃ m.κ
  n : T'.n = T.n
  act : ∀ y, (∀ t : ℂˣ, x (t • y) = t • x y) ∧ (∀ a, x (a • y) = g a • x y) ∧ ∀ f, T'.ev y (r f) = T.ev (x y) f
  aux_sym_5355 : (∀ i, m'.z i = r (m.z (κ i))) ∧ (∀ a, a ∈ m'.Γ ↔ g a ∈ m.Γ) ∧ (∀ c, c ∈ m'.χ ↔ c.mapDomain κ ∈ m.χ) ∧
    ∀ I, m'.J I = r (m.J fun b => κ (I (b.cast (congrArg (· + 1) n.symm))))
def comapDef_17 : Prop := ∀ (T T' : aux_sym_6157) (m : T.aux_sym_6412) (m' : T'.aux_sym_6412) (e : Ext m m') V p, AuxStruct77 m V p → AuxStruct77 m' V p →
  (∀ y, m'.aux_sym_3628 V y ↔ m.aux_sym_3628 V (e.x y)) ∧ (m.auxDef_5809 V → m'.auxDef_5809 V) ∧ ∀ Δ, (aux_sym_7328 m V Δ → aux_sym_7328 m' V (Δ.comap e.g.toMonoidHom)) ∧
    ∀ y, aux_sym_10647 m V Δ (e.x y) → aux_sym_10647 m' V (Δ.comap e.g.toMonoidHom) y

end aux_sym_6671.aux_sym_3000
