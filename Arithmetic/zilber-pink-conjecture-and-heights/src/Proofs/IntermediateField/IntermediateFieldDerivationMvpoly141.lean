import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly136

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157

section
variable {Ω : Type} [Field Ω] (K L : Subfield Ω) (w : ValuationSubring Ω)
def AuxNs6552 (N : ℕ) : Prop := K ≤ L ∧ ∃ b : Fin N → Ω, ∀ y ∈ L, y ∈ Submodule.span K (Set.range b)
def AuxNs2621 (π : Ω) : Prop := π ∈ K ∧ π ≠ 0 ∧ w.valuation π < 1 ∧ (∀ a ∈ K, w.valuation a < 1 → w.valuation a ≤ w.valuation π) ∧
  ∀ y, ∃ j : ℕ, π ^ j * y ∈ w
def AuxNs292 {f : ℕ} (x : Fin f → Ω) : Prop := (∀ i, x i ∈ L ∧ x i ∈ w) ∧ ∀ c : Fin f → Ω, (∀ i, c i ∈ K ∧ c i ∈ w) →
  w.valuation (∑ i, c i * x i) < 1 → ∀ i, w.valuation (c i) < 1
def aux_sym_644 (p : ℕ) (π : Ω) {ι : Type} (t : ι → Ω) : Prop := (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
  (∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y ^ p - a) < 1) ∧ ∃ b, ∀ a ∈ K, 1 ≤ w.valuation (t b - a)
end
def aux_sym_672 : Prop := ∀ (Ω : Type) [Field Ω] (S : Subring Ω) (w : ValuationSubring Ω) (P : Polynomial Ω) y, (∀ i, P.coeff i ∈ S ∧
  P.coeff i ∈ w) → (∃ i, w.valuation (P.coeff i) = 1) → P.eval y = 0 → y ∈ w → ∃ s ∈ Subring.closure (insert y (S : Set Ω)),
    w.valuation s = 1 ∧ ∀ O : ValuationSubring Ω, (∀ i, P.coeff i ∈ O) → s ∈ O ∧ s * y ∈ O
def aux_sym_5238 : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) N, AuxNs6552 K L N → ∀ (r : ℕ) (w : Fin r → ValuationSubring Ω)
  (f : Fin r → ℕ) (x : ∀ i, Fin (f i) → Ω), (∀ i j, ∀ a ∈ K, a ∈ w i → a ∈ w j) →
  (∀ i j, (∀ y ∈ L, y ∈ w i ↔ y ∈ w j) → i = j) → (∀ i, AuxNs292 K L (w i) (x i)) → ∑ i, f i ≤ N
def auxDef_691 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π N, AuxNs6552 K L N → AuxNs2621 K w π → ∀ θ : Ω →+ Ω,
  (∀ a ∈ L, ∀ b ∈ L, a ∈ w → b ∈ w → θ (a * b) - a * θ b - b * θ a ∈ w) → (∀ a ∈ K, a ∈ w → θ a ∈ w) →
    ∃ C : ℕ, ∀ y ∈ L, y ∈ w → π ^ C * θ y ∈ w
def auxDef_11659 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π (p : ℕ), p.Prime → AuxNs6552 K L (p + 1) → AuxNs2621 K w π →
  w.valuation p < 1 → ∀ (r : ℕ) (D : Fin r → Derivation ℤ Ω Ω) (t : Fin r → Ω), (∀ i, D i π = 0 ∧ t i ∈ L ∧ t i ∈ w ∧
    ∀ a ∈ K, a ∈ w → D i a ∈ w) → w.valuation (p * (of fun i b => D i (t b)).det) ≤ 1 ∧
  (w.valuation (p * (of fun i b => D i (t b)).det) = 1 → aux_sym_644 K L w p π t ∧ ∀ P : MvPolynomial (Fin r) ℤ,
    w.valuation (MvPolynomial.aeval t P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)

variable {T : aux_sym_6157} (m m' : T.aux_sym_6412) (V : ValuationSubring ℂ)
abbrev aux_sym_6119 := Fin (T.n + 1) → m.κ
abbrev AuxNs30 (T : aux_sym_6157) (R : Type) := MvPowerSeries (Fin (T.n + 1)) R
def AuxStruct77 (p : ℕ) : Prop := p.Prime ∧ ∃ K π s, m.AuxNs111 K ∧ m.aux_sym_8606 V K π s p
def aux_sym_260 (c : m.κ →₀ ℕ) (I : aux_sym_6119 m) : T.R := m.aux_sym_176 c * (m.z (I 0) * m.J I)
def aux_sym_3296 (x : T.X) (I : aux_sym_6119 m) (τ : T.R →ₐ[aux_sym_4014] AuxNs30 T ℂ) : Prop :=
  (∀ f, constantCoeff (τ f) = T.ev x f) ∧ ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b
def aux_sym_4592 {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, coeff a F ∈ V
def aux_sym_10453 {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, V.valuation (coeff a F) < 1
def auxDef_1495 (x : T.X) (I : aux_sym_6119 m) (τ : T.R →ₐ[aux_sym_4014] AuxNs30 T ℂ) : Prop :=
  m.aux_sym_3628 V x ∧ (∃ c ∈ m.χ, V.valuation (T.ev x (aux_sym_260 m c I)) = 1) ∧ aux_sym_3296 m x I τ
def aux_sym_5800 (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[aux_sym_4014] T.R) : Prop := ∀ x f, T.ev x (Φ f) = T.ev (s • g • x) f
def aux_sym_6869 (Φ : T.R ≃ₐ[aux_sym_4014] T.R) (w : ValuationSubring T.Ω) : ValuationSubring T.Ω := w.comap (T.ext Φ.toRingEquiv).toRingHom
def aux_sym_10258 (T : aux_sym_6157) (K : IntermediateField ℚ ℂ) (u : Set T.R) : Subfield T.Ω := .closure (T.ι '' ((T.aux_sym_2745 ⊤ K : Set T.R) ∪ u))
abbrev aux_decl_458 (T : aux_sym_6157) (a : aux_sym_4014) : T.Ω := T.ι (algebraMap aux_sym_4014 T.R a)
def aux_sym_5128 (P : IntermediateField ℚ ℂ → aux_sym_4014 → Prop) : Prop := ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
  FiniteDimensional ℚ K → ∀ π : aux_sym_4014, π.1 ∈ K → π ≠ 0 → V.valuation π.1 < 1 → (∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V) → P K π
def auxDef_10322 (P : ∀ (T : aux_sym_6157) (_ : T.aux_sym_6412), ValuationSubring ℂ → ℕ → Prop) : Prop := ∀ T m V p, AuxStruct77 m V p → P T m V p

def auxDef_9884 : Prop := ∀ T : aux_sym_6157, (∀ f, (∀ x, T.ev x f = 0) → f = 0) ∧ (∃ γ : T.R →ₐ[aux_sym_4014] Polynomial T.R,
  ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f) ∧ ∀ (s : ℂˣ) (g : T.G), s.1 ∈ aux_sym_4014 → ∃ Φ, aux_sym_5800 s g Φ
def aux_sym_2654 : Prop := auxDef_10322 fun T m V p => (∃ w, m.AuxNs417 V w) ∧ (∀ f : T.R, (∃ j : ℕ, IsIntegral (m.A V ⊤) (p ^ j * f)) ∧
    ((∀ w, m.AuxNs417 V w → T.ι f ∈ w) → IsIntegral (m.A V ⊤) f) ∧ (IsIntegral (m.A V ⊤) f → ∃ N : ℕ,
      ∀ w, m.AuxNs417 V w → w.valuation (T.ι f) < 1 → w.valuation (T.ι f) ^ N ≤ w.valuation p)) ∧
  ∀ w, m.AuxNs417 V w → ∀ y, ∃ c : aux_sym_4014, w.valuation y = w.valuation (aux_decl_458 T c)
def aux_sym_8992 : Prop := auxDef_10322 fun _ m V p => ∀ (L : Type) [Field L] (χ : m.A V ⊤ →+* L) (y : Fin (_ + 1) → m.A V ⊤) (I : aux_sym_6119 m),
  (∀ b, (y b).1 = m.z (I b)) → (∀ a ∈ m.aux_sym_251 V ⊤, χ a = 0) → (∀ P : MvPolynomial _ ℤ, χ (MvPolynomial.aeval y P) = 0 →
    ∀ μ, (p : ℤ) ∣ P.coeff μ) → ∀ a, χ a = 0 → a ∈ m.aux_sym_251 V ⊤
def aux_sym_7338 : Prop := auxDef_10322 fun T m V _ => ∀ c ∈ m.χ, ∀ I (M : Type) [AddCommGroup M],
  (∀ [Module T.R M] (δ : T.R →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) → (∀ a, δ (algebraMap aux_sym_4014 T.R a) = 0) →
    (∀ b, δ (m.z (I b)) = 0) → ∀ f, ∃ N : ℕ, aux_sym_260 m c I ^ N • δ f = 0) ∧
  ∀ [Module (m.A V ⊤) M] (δ : m.A V ⊤ →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) →
    (∀ a, a.1 ∈ T.aux_sym_2745 V ⊤ ∨ a.1 ∈ Set.range (m.z ∘ I) → δ a = 0) → ∀ f h : m.A V ⊤, h.1 = aux_sym_260 m c I → ∃ N : ℕ, h ^ N • δ f = 0
structure aux_sym_4578 (c : m.κ →₀ ℕ) (I : aux_sym_6119 m) (Θ : T.Ω →+* AuxNs30 T T.Ω) : Prop where
  c0 : ∀ y, constantCoeff (Θ y) = y
  cs : ∀ a, Θ (aux_decl_458 T a) = C (aux_decl_458 T a)
  co : ∀ b, Θ (T.ι (m.z (I b))) = C (T.ι (m.z (I b))) + X b
  reg : ∀ f a, ∃ (N : ℕ) (g : T.R), T.ι (aux_sym_260 m c I ^ N) * coeff a (Θ (T.ι f)) = T.ι g ∧ (f ∈ m.A V ⊤ → g ∈ m.A V ⊤)
  ev : ∀ x, T.ev x (aux_sym_260 m c I) ≠ 0 → ∃ τ, aux_sym_3296 m x I τ ∧ ∀ f a h g, T.ι h * coeff a (Θ (T.ι f)) = T.ι g →
    T.ev x h * coeff a (τ f) = T.ev x g
def auxDef_502 : Prop := auxDef_10322 fun _ m V _ => ∀ c ∈ m.χ, ∀ I, aux_sym_260 m c I ≠ 0 → ∃ Θ, aux_sym_4578 m V c I Θ
def auxDef_6731 : Prop := auxDef_10322 fun T m _ _ => ∀ c ∈ m.χ, ∀ x I τ, T.ev x (aux_sym_260 m c I) ≠ 0 → aux_sym_3296 m x I τ → ∀ (r : ℕ)
  (σ : T.R →ₐ[aux_sym_4014] MvPowerSeries (Fin r) ℂ), (∀ f, constantCoeff (σ f) = T.ev x f) →
    ∀ f, σ f = subst (fun b => σ (m.z (I b)) - C (T.ev x (m.z (I b)))) (τ f)
def auxDef_3965 : Prop := auxDef_10322 fun _ m V _ => ∀ x, (m.aux_sym_3628 V x → ∃ I τ, auxDef_1495 m V x I τ) ∧ ∀ I τ, auxDef_1495 m V x I τ →
  ∀ a : m.A V ⊤, aux_sym_4592 V (τ a.1) ∧ (aux_sym_10453 V (τ a.1) ↔ a ∈ m.aux_sym_251 V ⊤)
def auxDef_6107 : Prop := ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412) s g Φ s' g' Φ' (a a' : aux_sym_4014), T.complexDef_576 → aux_sym_5800 s g Φ → aux_sym_5800 s' g' Φ' → a.1 = s.1 → a'.1 = s'.1 →
  ∀ (I : aux_sym_6119 m) (I' : aux_sym_6119 m') (D : Fin (T.n + 1) → Derivation ℤ T.Ω T.Ω), (of fun i b => D i (T.ι (Φ (m.z (I b))))) = 1 →
    aux_decl_458 T a * T.ι (Φ' (m'.J I')) = aux_decl_458 T a' * T.ι (Φ (m.J I)) * (of fun i b => D i (T.ι (Φ' (m'.z (I' b))))).det ^ T.k
def AuxNs4880 : Prop := (∀ (T : aux_sym_6157) V (p : ℕ) P, p.Prime → V.valuation p < 1 → aux_sym_5128 V P → ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ aux_sym_10258 T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ aux_sym_10258 T K (u i)) ∧
  auxDef_10322 fun T m V _ => ∀ A ∈ T.Op, ∀ u ⊆ T.aux_sym_35 A, u.Finite → aux_sym_5128 V fun K π =>
    AuxNs6552 (aux_sym_10258 T K (.range m.z)) (aux_sym_10258 T K (.range m.z ∪ u)) (A.relIndex m.Γ) ∧
      ∀ w, m.AuxNs417 V w → AuxNs2621 (aux_sym_10258 T K (.range m.z)) w (aux_decl_458 T π) ∧ ∀ y ∈ aux_sym_10258 T K (.range m.z), y ∈ w →
        ∃ a b : m.A V ⊤, b ∉ m.aux_sym_251 V ⊤ ∧ y * T.ι b.1 = T.ι a.1

end aux_sym_6671.AuxNs64
