import Proofs.General.AuxLemmas1668
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly140

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6570
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395 aux_sym_79 AuxStruct76 aux_sym_3254 auxDef_8790)

section
variable {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (q : ℕ)
def aux_sym_122 (β : T.G) (w : ValuationSubring T.Ω) : Prop :=
  m.AuxNs417 V w ∧ ∃ u, ∀ i, w.valuation (u * T.ι (T.ρ β⁻¹ (m.z i)) - T.ι (m.z i) ^ q) < 1
def aux_sym_8003 (y y' : T.X) : Prop := m.aux_sym_3628 V y ∧ ∃ u, ∀ i, V.valuation (u * T.ev y' (m.z i) - T.ev y (m.z i) ^ q) < 1
def aux_sym_4831 (Φ : aux_sym_5908 T) (τ : aux_sym_2678 T) : Prop := ∀ i, aux_sym_4592 V (τ (Φ (m.z i))) ∧ ∀ j, aux_sym_10453 V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def aux_sym_10649 {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (N : ℕ) : Prop := (∀ β ∈ 𝓗, ∀ γ ∈ Γ, γ * β ∈ 𝓗 ∧ β * γ ∈ 𝓗) ∧
  ∃ S : Finset G, S.card < N ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def AuxNs5263 (Y : Set T.X) : Prop := ∀ j, ∀ a : m.A V ⊤, T.aux_sym_235 j a.1 → (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.aux_sym_251 V ⊤
def auxDef_8454 (A : Subgroup T.G) (γ : T.G) (w w' : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.aux_sym_35 A, (T.ι f ∈ w ↔ T.ι (T.ρ γ f) ∈ w') ∧ (w.valuation (T.ι f) < 1 ↔ w'.valuation (T.ι (T.ρ γ f)) < 1)
def auxDef_8270 (p : ℕ) (A : Subgroup T.G) (w : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.aux_sym_35 A, ∀ N : ℕ, ∃ a ∈ aux_sym_10258 T ⊤ (.range m.z), w.valuation (T.ι f - a) ≤ w.valuation p ^ N
end
def finsetDef_85 : Prop := auxDef_10322 fun T m V p => ∀ (E : Finset T.G) Y, AuxNs5263 m V Y → (∀ y ∈ Y, m.aux_sym_3628 V y ∧ ∀ β ∈ E, aux_sym_8003 m V p y (β • y)) →
  ∃ w, m.AuxNs417 V w ∧ (∀ β ∈ E, aux_sym_122 m V p β w) ∧ ∀ f ∈ m.B V ⊥, (∀ y ∈ Y, V.valuation (T.ev y f) = 1) → w.valuation (T.ι f) = 1
def subfieldDef_4 : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) w π N (f : ℕ) (x : Fin f → Ω), AuxNs6552 K L N → AuxNs2621 K w π → AuxNs292 K L w x →
  N < 2 * f → ∀ y ∈ L, (w.valuation y < 1 → w.valuation y ≤ w.valuation π)
def auxDef_10986 : Prop := auxDef_10322 fun T m V p => ∀ w, m.AuxNs417 V w → ∃ (j : ℕ) (x : Fin (p ^ T.n) → m.A V ⊤), (∀ i, T.aux_sym_235 j (x i).1) ∧
  ∀ c : _ → MvPolynomial m.κ (T.aux_sym_2745 V ⊤), ∀ d, (∀ i, (c i).IsHomogeneous d) →
    w.valuation (T.ι (∑ i, MvPolynomial.aeval (fun l => m.z l ^ p) (c i) * (x i).1)) < 1 →
      ∀ i, w.valuation (T.ι (MvPolynomial.aeval (fun l => m.z l ^ p) (c i))) < 1
def auxDef_3874 : Prop := auxDef_10322 fun T m V p => ∀ 𝓗, aux_sym_10649 m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w, aux_sym_122 m V p β w → auxDef_8270 m p (m.Γ ⊓ aux_sym_4629 β m.Γ) w ∧
  ∀ β' ∈ 𝓗, (aux_sym_122 m V p β' w → β' * β⁻¹ ∈ m.Γ) ∧ ∀ w', aux_sym_122 m V p β' w' →
    ∃ γ ∈ m.Γ, β' * γ * β⁻¹ ∈ m.Γ ∧ auxDef_8454 (m.Γ ⊓ aux_sym_4629 β m.Γ) γ w w'
def auxDef_8037 : Prop := auxDef_9884 → aux_sym_2654 → aux_sym_8992 → AuxNs4880 → aux_sym_5238 → subfieldDef_4 → auxDef_10986 → auxDef_3783 → auxDef_8059 → auxDef_3874
def auxDef_8369 : Prop := auxDef_10322 fun T m V p => ∀ β w, aux_sym_122 m V p β w → auxDef_8270 m p (m.Γ ⊓ aux_sym_4629 β m.Γ) w → ∃ s Φ j, ∃ e ∈ m.B V (m.Γ ⊓ aux_sym_4629 β m.Γ),
  s.1 ∈ aux_sym_4014 ∧ aux_sym_5800 s β Φ ∧ T.aux_sym_235 j e ∧ w.valuation (T.ι e) = 1 ∧ (∀ i, e * Φ (m.z i) ∈ m.B V ⊥) ∧
    ∀ y I τ, auxDef_1495 m V y I τ → V.valuation (T.ev y e) = 1 → aux_sym_7508 m V w (m.Γ ⊓ aux_sym_4629 β m.Γ) y ∧ m.aux_sym_3628 V (s • β • y) ∧ aux_sym_4831 m V p Φ τ
def auxDef_7662 : Prop := auxDef_9884 → aux_sym_2654 → aux_sym_672 → auxDef_3965 → auxDef_3783 → finsetSumDef_22 → auxDef_8369
def auxDef_12363 : Prop := auxDef_10322 fun T m V p => ∀ 𝓗, aux_sym_10649 m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w j, ∀ e ∈ m.B V (m.Γ ⊓ aux_sym_4629 β m.Γ), aux_sym_122 m V p β w →
  T.aux_sym_235 j e → w.valuation (T.ι e) = 1 → ∃ j', ∃ h : m.A V ⊤, T.aux_sym_235 j' h.1 ∧ h ∉ m.aux_sym_251 V ⊤ ∧ ∀ y, m.aux_sym_3628 V y →
    V.valuation (T.ev y h.1) = 1 → ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) e) = 1 ∧ aux_sym_8003 m V p y ((β * γ) • y) ∧
      ∀ β' ∈ 𝓗, aux_sym_8003 m V p y (β' • y) → β' * (β * γ)⁻¹ ∈ m.Γ
def auxDef_11947 : Prop := finsetSumDef_22 → auxDef_13882 → finsetDef_85 → auxDef_3874 → auxDef_8369 → auxDef_12363
def auxDef_5992 : Prop := auxDef_10322 fun T m V p => ∀ η η' β δ s Φ s' Φ' x I τ I' τ' σ Ψ A, β * η = η' * δ → aux_sym_7328 m V (.zpowers η) →
  aux_sym_7328 m V (.zpowers η') → aux_sym_5800 s δ Φ → s • δ • x = x → auxDef_1495 m V x I τ → m.AuxNs243 aux_sym_4014 x → aux_sym_3981 V p σ → aux_sym_8053 m σ Ψ A x → A ∈ T.Op →
  A ≤ m.Γ ⊓ aux_sym_4629 η m.Γ → (∀ i, Ψ (T.ρ η⁻¹ (m.z i)) = T.ρ η'⁻¹ (m.z i)) → aux_sym_8003 m V p (η • x) (η' • x) ∧ (aux_sym_5800 s' β Φ' →
    auxDef_1495 m V (η • x) I' τ' → m.aux_sym_3628 V (s' • β • η • x) → aux_sym_4831 m V p Φ' τ' → aux_sym_7723 m V Φ' ⊥ (η • x) → aux_sym_4831 m V p Φ τ ∧ aux_sym_7723 m V Φ ⊥ x)
def auxDef_1526 : Prop := auxDef_9884 → auxDef_6731 → auxDef_3965 → ringHomComplexCoeffDef_4 → finsetSumDef_22 → auxDef_5992
def auxDef_2166 : Prop := auxDef_10322 fun T m V p => ∀ s g Φ x I τ w, aux_sym_5800 s g Φ → auxDef_1495 m V x I τ → m.aux_sym_3628 V (s • g • x) → aux_sym_4831 m V p Φ τ → aux_sym_7418 m V τ w →
  aux_sym_122 m V p g w ∧ (aux_sym_10325 m V p s g Φ x I τ → aux_sym_7723 m V Φ ⊥ x → auxDef_8270 m p (m.Γ ⊓ aux_sym_4629 g m.Γ) w → ∃ j, ∃ h ∈ m.A V ⊤, T.aux_sym_235 j h ∧
    V.valuation (T.ev x h) = 1 ∧ ∀ y, V.valuation (T.ev y h) = 1 → aux_sym_7508 m V w (m.Γ ⊓ aux_sym_4629 g m.Γ) y →
      m.aux_sym_3628 V (s • g • y) ∧ aux_sym_7723 m V Φ (m.Γ ⊓ aux_sym_4629 g m.Γ) y)
def auxDef_9431 : Prop := auxDef_9884 → aux_sym_2654 → auxDef_3965 → auxDef_8059 → ringHomComplexCoeffDef_4 → complexCoeffDef_5 → finsetSumDef_22 → auxDef_2166

def aux_decl_241 (D : AuxStruct54) (p M : ℕ) (δ : aux_sym_5046 D.n ℚ) : Set (aux_sym_5046 D.n ℚ) :=
  {β | aux_sym_10430 D D p β ∧ Eqv p M β 1 ∧ ∃ d η η', d.Coprime p ∧ aux_sym_10430 D D d η ∧ aux_sym_10430 D D d η' ∧ β * η = η' * δ}
def finsetCardDef_5 : Prop := ∀ D c 𝔱 M, aux_sym_6058 D c 𝔱 → 0 < M → 3 ∣ M → aux_sym_298 fun p v => ∀ δ, aux_sym_6522 v c 𝔱 δ → δ ∈ aux_decl_241 D p M δ ∧
  ∃ S : Finset (aux_sym_5046 D.n ℚ), S.card < 2 * p ^ aux_sym_3558 D.L D.y₀ ∧ ∀ β ∈ aux_decl_241 D p M δ, ∃ t ∈ S, t ∈ aux_decl_241 D p M δ ∧ ∃ γ ∈ D.aux_sym_5807 M, β = t * aux_sym_3395 γ.1
def primeComplexDef_15 : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 → ∃ σ, aux_sym_3981 V p σ
def auxDef_11807 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171), aux_sym_1633 fun _ v => ∀ d α y, aux_sym_10430 D D d α → auxDef_8790 v C y → auxDef_8790 v C (aux_sym_79 α y)
variable {p : ℕ} (v : aux_sym_360 p) {D : AuxStruct54} (C : D.AuxNs171) {T : aux_sym_6157} (o : AuxNs895 T D) (m : T.aux_sym_6412)
def auxDef_8896 (y y' : aux_sym_3583 D.n ℝ) : Prop := ∃ i, AuxStruct76 v C i y ∧ AuxStruct76 v C i y' ∧
  ∀ j, v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1
structure aux_sym_4122 (δ : T.G) : Prop where
  one : ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ (∃ y, aux_sym_3254 v C h y) ∧ ∀ y, aux_sym_3254 v C h y → ∃ γ ∈ D.aux_sym_5807 3,
    auxDef_8896 v C y (aux_sym_79 (o.mat δ * aux_sym_3395 γ.1) y) ∧ ∀ β ∈ aux_decl_241 D p 3 (o.mat δ), auxDef_8896 v C y (aux_sym_79 β y) → ∃ γ' ∈ D.aux_sym_5807 3, β = aux_sym_3395 γ'.1 * (o.mat δ * aux_sym_3395 γ.1)
  aux_sym_472 : AuxNs6498.Stab v C 1 {β | ∃ γ ∈ D.aux_sym_5807 3, ∃ γ' ∈ D.aux_sym_5807 3, β = aux_sym_3395 γ'.1 * (o.mat δ * aux_sym_3395 γ.1)}
  aux_sym_10684 : ∀ s Φ y I τ, aux_sym_5800 s δ Φ → auxDef_1495 m v.V y I τ → (∃ u : AuxNs30 T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.aux_sym_3628 v.V (t • δ • y) ∧
    ∀ i, aux_sym_10453 v.V (u * τ (Φ (m.z i)) - τ (m.z i) ^ p)) → AuxNs6498.aux_sym_2504 v C (o.mat δ) (o.pr y)
def aux_sym_9228 : Prop := auxDef_2564 fun _ C c 𝔱 M _ o m => M = 3 → aux_sym_298 fun _ v => ∀ δ, aux_sym_6522 v c 𝔱 (o.mat δ) → aux_sym_4122 v C o m δ
def auxDef_4523 : Prop := aux_sym_2902.aux_sym_67 → auxDef_5492 → auxDef_9884 → auxDef_3965 → auxDef_5237 → finsetSumDef_22 → finsetDef_85 → auxDef_3874 → auxDef_8369 → auxDef_12363 → auxDef_5992 → auxDef_2166 → finsetCardDef_5 → primeComplexDef_15 → auxDef_11807 → auxDef_8215 → complexDef_243 → AuxNs3461 →
  AuxNs3633 → aux_sym_10087 → coprimeDef_10 → coprimeDef_20 → coprimeDef_26 → primeDef_43
def auxDef_4970 : Prop := aux_sym_2902.aux_sym_67 → aux_sym_2902.auxDef_306 → auxDef_5492 → auxDef_10135 → auxDef_9884 → aux_sym_2654 → auxDef_6731 → auxDef_3965 → auxDef_6107 → auxDef_5237 → idealRingHomDef_3 → finsetSumDef_22 → auxDef_3783 → auxDef_8122 → auxDef_3874 → auxDef_12363 → auxDef_2166 → finsetCardDef_5 →
  primeDef_43 → complexDef_243 → AuxNs3461 → AuxNs3633 → aux_sym_10087 → coprimeDef_10 → coprimeDef_20 → auxDef_3463 → auxDef_3736 → auxDef_8135 → aux_sym_9228

end aux_sym_6671.aux_sym_6570
