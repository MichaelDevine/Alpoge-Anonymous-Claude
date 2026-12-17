import Proofs.MvPolynomial.MvpolyMatrixSubfield6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000
open aux_sym_6570 (aux_sym_8003 aux_sym_10649 auxDef_8454 aux_decl_241 finsetCardDef_5 primeComplexDef_15 auxDef_11807 aux_sym_9228)
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395 aux_sym_79)

def aux_sym_10678 : Prop := auxDef_10322 fun T m V p => ∀ 𝓗 δ s Φ x I τ (Δ : Subgroup T.G), aux_sym_10649 m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → aux_sym_5800 s δ Φ → s • δ • x = x →
  auxDef_1495 m V x I τ → m.AuxNs243 aux_sym_4014 x → aux_sym_10647 m V Δ x → (∀ η ∈ Δ, ∃ η', aux_sym_7328 m V (.zpowers η) ∧ aux_sym_7328 m V (.zpowers η') ∧ η' * δ * η⁻¹ ∈ 𝓗 ∧
    aux_sym_8003 m V p (η • x) (η' • x)) → aux_sym_10325 m V p s δ Φ x I τ ∧ ∀ w, aux_sym_7418 m V τ w → ∃ j, ∃ h ∈ m.A V ⊤, T.aux_sym_235 j h ∧ V.valuation (T.ev x h) = 1 ∧
      ∀ y, V.valuation (T.ev y h) = 1 → aux_sym_7508 m V w (m.Γ ⊓ aux_sym_4629 δ m.Γ) y → m.aux_sym_3628 V (s • δ • y) ∧ aux_sym_7723 m V Φ (m.Γ ⊓ aux_sym_4629 δ m.Γ) y
def aux_sym_9017 : Prop := auxDef_10322 fun T m V p => ∀ 𝓗 δ s Φ x I τ, aux_sym_10649 m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → aux_sym_10325 m V p s δ Φ x I τ →
  ∃ (j : ℕ) (h : m.A V ⊤), T.aux_sym_235 j h.1 ∧ h ∉ m.aux_sym_251 V ⊤ ∧ ∀ y, m.aux_sym_3628 V y → V.valuation (T.ev y h.1) = 1 →
    ∃ γ ∈ m.Γ, aux_sym_8003 m V p y ((δ * γ) • y) ∧ ∀ β ∈ 𝓗, aux_sym_8003 m V p y (β • y) → β * (δ * γ)⁻¹ ∈ m.Γ
section
variable {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (p : ℕ)
def AuxNs1737 (δ : T.G) (x y : T.X) : Prop := ∀ σ Ψ A, aux_sym_3981 V p σ → aux_sym_8053 m σ Ψ A x → AuxNs34 m A → m.aux_sym_9612 V A → ∃ γ ∈ m.Γ ⊓ aux_sym_4629 δ m.Γ, ∀ y',
  T.aux_sym_8306 σ Ψ A (γ • y) y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev (γ • y) f) - T.ev (γ • y) f ^ p) < 1) →
    ∃ t : ℂˣ, m.aux_sym_2711 V A (t • δ • γ • y) y'
end
def complexDef_19 : Prop := auxDef_10322 fun T m V p => ∀ 𝓗 δ s Φ x I τ s' Φ' y I' τ', aux_sym_10649 m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → aux_sym_10325 m V p s δ Φ x I τ →
  aux_sym_5800 s' δ Φ' → auxDef_1495 m V y I' τ' → (∃ u : AuxNs30 T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.aux_sym_3628 V (t • δ • y) ∧
    ∀ i, aux_sym_10453 V (u * τ' (Φ' (m.z i)) - τ' (m.z i) ^ p)) → AuxNs1737 m V p δ x y

def auxDef_6772 : Prop := N.aux_sym_8136 → auxDef_11570 → aux_sym_10087 → primeComplexDef_19 → finsetCardDef_5
def auxDef_14079 : Prop := auxDef_13530 fun D _ M T o m => ∀ c 𝔱, aux_sym_6058 D c 𝔱 → aux_sym_298 fun p v => ∀ δ, aux_sym_6522 v c 𝔱 (o.mat δ) →
  o.mat δ ∈ aux_decl_241 D p M (o.mat δ) ∧ aux_sym_10649 m.Γ (o.mat ⁻¹' aux_decl_241 D p M (o.mat δ)) (2 * p ^ T.n)
def auxDef_2351 : Prop := F.aux_sym_3085 → finsetCardDef_5 → auxDef_14079
def auxDef_13518 : Prop := auxDef_13530 fun D C M _ o m => ∀ c 𝔱, aux_sym_6058 D c 𝔱 → AuxNs3567 C c 𝔱 → aux_sym_298 fun p v => ∀ δ η x (d : ℕ), aux_sym_6522 v c 𝔱 (o.mat δ) →
  o.pr x = c → m.AuxNs243 aux_sym_4014 x → d.Coprime p → aux_sym_10430 D D d (o.mat η) → m.aux_sym_3628 v.V (η • x) → ∃ η', aux_sym_10430 D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ aux_decl_241 D p M (o.mat δ) ∧ aux_sym_8003 m v.V p (η • x) (η' • x)
def auxDef_2633 : Prop := aux_sym_2902.aux_sym_67 → auxDef_5492 → finsetCardDef_5 → primeComplexDef_15 → AuxNs3461 → AuxNs3633 → aux_sym_10087 → auxDef_13518
def auxDef_4493 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) c 𝔱, aux_sym_6058 D c 𝔱 → aux_sym_298 fun _ v => ∀ δ, aux_sym_6522 v c 𝔱 δ →
  AuxNs6498.Stab v C 1 {β | ∃ γ ∈ D.aux_sym_5807 3, ∃ γ' ∈ D.aux_sym_5807 3, β = aux_sym_3395 γ'.1 * (δ * aux_sym_3395 γ.1)}
def auxDef_5297 : Prop := F.aux_sym_3085 → aux_sym_2902.aux_sym_67 → auxDef_5492 → auxDef_10135 → finsetCardDef_5 → AuxNs3461 → AuxNs3633 → aux_sym_10087 → primeComplexDef_19 → auxDef_4493
def primeDef_192 : Prop := auxDef_13530 fun _ C M _ o m => M = 3 → ∀ p (v : aux_sym_360 p) x x', p.Prime → m.aux_sym_3628 v.V x →
  (aux_sym_8003 m v.V p x x' ↔ aux_sym_6570.auxDef_8896 v C (o.pr x) (o.pr x'))
def auxDef_8688 : Prop := auxDef_2564 fun _ C c 𝔱 M T o m => M = 3 → aux_sym_298 fun p v => ∀ δ x y i, aux_sym_6522 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.aux_sym_3628 v.V y → AuxNs1737 m v.V p δ x y → AuxNs6498.aux_sym_2504 v C (o.mat δ) (o.pr y)
def auxDef_3013 : Prop := F.aux_sym_3085 → aux_sym_2902.aux_sym_67 → aux_sym_2902.auxDef_306 → complexDef_243 → AuxNs3461 → AuxNs3633 → aux_sym_10087 → coprimeDef_10 → coprimeDef_20 → auxDef_3463 → auxDef_8135 → auxDef_8688
def auxDef_4523 : Prop := aux_sym_10678 → auxDef_14079 → auxDef_13518 → auxDef_11807 → complexDef_243 → coprimeDef_10 → coprimeDef_26 → primeDef_43
def auxDef_4970 : Prop := aux_sym_7922.auxDef_11956 → auxDef_3965 → aux_sym_9017 → complexDef_19 → auxDef_14079 → auxDef_4493 → primeDef_192 → auxDef_8688 → primeDef_43 → complexDef_243 → AuxNs3461 → aux_sym_10087 → coprimeDef_10 → coprimeDef_26 → auxDef_3463 → auxDef_3736 → auxDef_8135 → aux_sym_9228

end aux_sym_6671.aux_sym_9823
