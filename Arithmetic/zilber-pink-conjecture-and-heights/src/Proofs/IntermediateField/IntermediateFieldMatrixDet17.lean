import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicDefs
import Proofs.Derivation.DerivationPolyMatrix4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : aux_sym_360 p) {D : AuxStruct54} (C : D.AuxNs171) (s : AuxNs38) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l)
  (𝒜 : ∀ M, Set (AuxStruct121 v C s M)) (Φ : ∀ {M} (a : AuxStruct121 v C s M), (a.R →+* a.R) → aux_sym_5046 s.N a.R)
def ringHomDef_52 : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), Lift a φ →
  ∃ g ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def aux_sym_4990 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.auxDef_8896 σ ∨ v.AuxNs3849 σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : aux_sym_5046 s.N ℂ), aux_sym_10430 D D d α → a.aux_sym_7508 x y E → b.aux_sym_7508 x₁ (aux_sym_79 α y) E₁ → C.AuxNs1714 σ y y' u →
    C.AuxNs1714 σ (aux_sym_79 α y) (aux_sym_79 β y') u₁ → aux_sym_5838 u u₁ α β → a.aux_sym_7508 (σ'.comp x) y' E' → b.aux_sym_7508 (σ'.comp x₁) (aux_sym_79 β y') E₁' →
    E₁ * aux_decl_38 α = k * E → E₁' * aux_decl_38 β = k.map σ * E'
def ringHomComplexDef_43 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V) M, v.auxDef_8896 σ → (∀ x, (σ' x : ℂ) = σ x) →
  ∀ a ∈ 𝒜 M, ∀ a' ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ b' ∈ 𝒜 M, ∀ (ι : b.R ≃+* a.R) (ι' : b'.R ≃+* a'.R),
  (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) → (∀ i, ι' (b'.t i) = a'.t i ∧ ∀ c, ι' (b'.A i c) = a'.A i c) →
  ∀ u₀ h_step_4147, (∀ x y E y' u, a.aux_sym_7508 x y E → C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) u₀ → ∃ E', b.aux_sym_7508 ((σ'.comp x).comp ι.toRingHom) y' E') →
  (∀ x y E y' u, a'.aux_sym_7508 x y E → C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) h_step_4147 → ∃ E', b'.aux_sym_7508 ((σ'.comp x).comp ι'.toRingHom) y' E') →
  ∀ d α β x y E x' E' y₁ u u' E₁ E₁' (Γ : aux_sym_5046 s.N ℂ), aux_sym_10430 D D d α → a.aux_sym_7508 x y E → a'.aux_sym_7508 x' (aux_sym_79 α y) E' → C.AuxNs1714 σ y y₁ u →
    C.AuxNs1714 σ (aux_sym_79 α y) (aux_sym_79 β y₁) u' → aux_sym_5838 u u' α β → aux_sym_2711 M (u M) u₀ → aux_sym_2711 M (u' M) h_step_4147 →
    b.aux_sym_7508 ((σ'.comp x).comp ι.toRingHom) y₁ E₁ → b'.aux_sym_7508 ((σ'.comp x').comp ι'.toRingHom) (aux_sym_79 β y₁) E₁' →
    E' * aux_decl_38 α = Γ * E → E₁' * aux_decl_38 β = Γ.map σ * E₁
structure IntermediateFieldMatrixDetStruct {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (DerivationMatrixDetStruct C s K N)) (c : aux_sym_3583 D.n ℝ) (δ : aux_sym_5046 D.n ℚ) : Prop
    extends IdealRingHomStruct C s v H 𝒢 δ 𝒜 Φ where
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → aux_sym_10430 D D d α → a.aux_sym_7508 x (aux_sym_79 α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  aux_sym_8267 : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → AuxNs6441 (Φ a φ) → Nat.Coprime d p → aux_sym_10430 D D d β → a.aux_sym_7508 x (aux_sym_79 β c) E →
    ∃ γ ∈ D.aux_sym_5807 3, ∃ β', aux_sym_10430 D D d β' ∧ δ * aux_sym_3395 γ.1 * β = β' * δ ∧ aux_sym_6738 a a p φ (Φ a φ) (δ * aux_sym_3395 γ.1) x (aux_sym_79 β c)
  inr : ringHomDef_52 v C s H 𝒜 Φ
  sg : aux_sym_4990 v C s 𝒜
  aux_sym_5463 : ringHomComplexDef_43 v C s 𝒜
  tg : AuxNs3998 𝒜
  aux_sym_3869 : idealRingHomSubringDef_3 𝒜
def intermediateFieldIdealPrimeDef (S : aux_sym_10109) : Prop := ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (DerivationMatrixDetStruct (S.C D) s K N₀)), s.L = H.L ∧ aux_sym_5566.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ AuxNs1678 (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : aux_sym_360 p, (∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, CoprimeStruct2 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, IntermediateFieldMatrixDetStruct v (S.C D) s H 𝒜 Φ 𝒢 c δ))

end aux_sym_6671.AuxNs6498
