import Proofs.Derivation.DerivationMatrixDet49

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
open AuxNs6498 (aux_sym_10430 Eqv AuxNs104 finrankDef_2 aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79)

def aux_sym_2733 {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (p : ℕ) : Prop := (∀ β ∈ 𝓗, β⁻¹ ∈ 𝓗 ∧ (∀ γ ∈ Γ, γ * β ∈ 𝓗) ∧
  ∃ γ ∈ Γ, β⁻¹ * γ * β ∉ Γ) ∧ ∃ S : Finset G, S.card ≤ p + 1 ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def auxDef_13267 : Prop := auxDef_13107 fun T m _ V p _ _ _ _ r _ => T.complexDef_576 → m.auxDef_5809 V → ∀ 𝓗, aux_sym_2733 m.Γ 𝓗 p → ∀ δ ∈ 𝓗, ∀ (s : ℂˣ) x, s.1 ∈ aux_sym_4014 →
  V.valuation (s.1 * p ^ T.k) = 1 → aux_sym_9112 m m V s δ x → (∃ Φ φ, aux_sym_8188 p s δ Φ r r φ) ∧ ∀ N ≤ m.Γ, (N.subgroupOf m.Γ).Normal →
    ¬ p ∣ N.relIndex m.Γ → ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ N, β⁻¹ * γ * β' ∈ m.Γ
def zmodPrimeDef_12 : Prop := ∀ (n p : ℕ) (κ B B' : aux_sym_5046 n ℤ) (x : aux_sym_3583 n (ZMod p)), p.Prime → p ≠ 2 → κᵀ = κ →
  (∀ A ∈ ({B, B'} : Set (aux_sym_5046 n ℤ)), aux_sym_2711 (p ^ 2) (Aᵀ * κ * A) 0 ∧ ∃ u, u ≠ 0 ∧ A.map Int.cast = vecMulVec x u) → aux_sym_2711 (p ^ 2) (Bᵀ * κ * B') 0
def finrankSubmoduleZmodDef_2 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (κ : aux_sym_5046 n (ZMod p)) (W : Submodule (ZMod p) (aux_sym_3583 n (ZMod p))), p ≠ 2 → κᵀ = κ →
  Module.finrank (ZMod p) W ≤ 3 → (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ κ *ᵥ y = 0) → x = 0) → (∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → x ⬝ᵥ κ *ᵥ x = 0 →
    x ⬝ᵥ κ *ᵥ y = 0 → y ⬝ᵥ κ *ᵥ y = 0 → ∃ c : ZMod p, y = c • x) ∧ ∃ S : Finset (aux_sym_3583 n (ZMod p)), S.card ≤ p + 1 ∧
      ∀ y ∈ W, y ⬝ᵥ κ *ᵥ y = 0 → y ≠ 0 → ∃ x ∈ S, ∃ c : ZMod p, y = c • x
structure aux_sym_9152 (D : AuxStruct54) (𝔱 : aux_sym_5898 D.n) where
  r : ℕ
  e : Module.Basis (Fin r × Fin 3) ℂ (aux_sym_3583 D.n ℂ)
  alg : ∀ i j, IsAlgebraic ℚ (e i j)
  tor : ∀ σ, e (σ, 1) ∈ aux_sym_13 𝔱
  wt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i
  ω : aux_sym_5046 D.n ℤ
  a : Fin r → ℂ
  aux_sym_5619 : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ e i = a i.1 • e i
  J : Fin (aux_sym_3558 D.L D.y₀) ↪ Fin r
  aux_sym_1338 : Complex.I • aux_sym_135 D.y₀ = ∑ j, e (J j, 1)
def One (D : AuxStruct54) (𝔱 : aux_sym_5898 D.n) : Prop := aux_sym_6058 D D.y₀ 𝔱 ∧ finrankDef_2 D.y₀ 𝔱 ⊤
def auxDef_1136 : Prop := ∀ D 𝔱, One D 𝔱 → Nonempty (aux_sym_9152 D 𝔱)
def auxDef_5158 : Prop := ∀ (D : AuxStruct54) M, 0 < M → 3 ∣ M → D.AuxNs458 ⊤ D.y₀ → ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (aux_sym_5088 '' (D.aux_sym_5807 M : Set (aux_sym_5527 D.n)))
def aux_sym_9152.H {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} (ρ : aux_sym_9152 D 𝔱) (V : ValuationSubring ℂ) (p M : ℕ) (σ : Fin ρ.r) : Set (aux_sym_5046 D.n ℚ) :=
  {β | aux_sym_10430 D D p β ∧ Eqv p M β 1 ∧ Commute β (aux_sym_3395 ρ.ω) ∧ (∀ i j, ((ρ.ω.map Int.cast - ρ.a σ • 1) * aux_decl_38 β : aux_sym_5046 D.n ℂ) i j ∈ V) ∧ ∃ i j, aux_decl_38 β i j ∉ V}
def aux_sym_4453 : Prop := ∀ D 𝔱 (ρ : aux_sym_9152 D 𝔱) M, 0 < M → 3 ∣ M → D.AuxNs458 ⊤ D.y₀ → aux_sym_3372 fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* aux_sym_5046 D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.aux_sym_5807 M, μ g = aux_sym_3395 γ.1) → (∀ γ ∈ D.aux_sym_5807 M, aux_sym_3395 γ.1 ∈ Set.range μ) →
      aux_sym_2733 Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → aux_sym_10430 D D d η → η * η' = 1 → Commute η (aux_sym_3395 ρ.ω) →
    AuxNs104 ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def AuxNs1431 (P : ∀ (D : AuxStruct54) (𝔱 : aux_sym_5898 D.n) (_ : aux_sym_9152 D 𝔱) (_ : ℕ) (T : aux_sym_6157), AuxNs895 T D → T.aux_sym_6412 → Prop) : Prop :=
  ∀ D 𝔱 ρ (C : D.AuxNs171) M T o m, One D 𝔱 → 0 < M → 3 ∣ M → Is o 1 C M m → P D 𝔱 ρ M T o m
def auxDef_2600 : Prop := AuxNs1431 fun _ _ _ _ _ _ m => aux_sym_3372 fun _ V => m.auxDef_5809 V
def auxDef_13972 : Prop := AuxNs1431 fun D _ ρ _ T o m => ∃ x, o.pr x = D.y₀ ∧ m.AuxNs243 aux_sym_4014 x ∧ ∀ d f, T.aux_sym_235 d f →
  (∀ g, Commute (o.mat g) (aux_sym_3395 ρ.ω) → T.ev (g • x) f = 0) → f = 0
def auxDef_10400 : Prop := AuxNs1431 fun D 𝔱 ρ _ T o m => ∀ x, o.pr x = D.y₀ → ∃ v, aux_sym_3127 m x v ∧ ∀ δ, (∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) →
  ∃ (s : ℂˣ) (l : Fin ρ.r → ℂ), (∀ σ, aux_decl_38 (o.mat δ) *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0)) ∧ s.1 * (∏ j, l (ρ.J j)) ^ T.k = 1 ∧
    s • δ • x = x ∧ (∀ Φ, aux_sym_5800 s δ Φ → ∀ i f, v i (Φ f) = l (ρ.J (i.cast o.can.2)) * v i f) ∧
      ∀ δ', (∀ a ∈ 𝔱, o.mat δ' *ᵥ a = a) → Commute δ δ'
def aux_sym_8862 : Prop := AuxNs1431 fun D 𝔱 ρ M T o m => ∃ (K : IntermediateField ℚ ℂ) (d : ℕ) (x : T.X), FiniteDimensional ℚ K ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ m.AuxNs243 K x ∧ aux_sym_3372 fun p V => AuxStruct77 m V p ∧ m.auxDef_5809 V ∧ m.aux_sym_3628 V x ∧ (∀ σ, aux_sym_2733 m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    ((∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1) → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), aux_sym_6687 r →
      (∀ j, AuxNs104 ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, AuxStruct302 p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (aux_sym_5491 m V j) / r (aux_sym_5491 m V l)) = (r (aux_sym_5491 m V j) / r (aux_sym_5491 m V l)) ^ p)
def aux_decl_648 : Prop := auxDef_7853 → aux_sym_2654 → ringHomDef_169 → auxDef_3881 → auxDef_8735 → auxDef_13267 → aux_sym_4453 → auxDef_2600 → auxDef_13972 → auxDef_10400 → aux_sym_8862

end aux_sym_6671.AuxNs64
