module
public import Proofs.NumberField.NumberFieldMvpolyMatrix23
public import Proofs.Derivation.DerivationLocalizationRingHom

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Matrix

namespace aux_sym_3661
variable {𝒞 : Cone} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g) {S : Type} [CommRing S]

def aevalSumDef_2 (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop :=
  ∀ a e e', 𝓗.aux_sym_71 x a v e e' = 𝓗.aux_sym_71 x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.aux_sym_71 x a v e e' = x (.inl a) ^ 2 * 𝓗.aux_sym_71 x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.aux_sym_71 x a v e e' = ∑ j, 𝓗.aux_sym_167 x E₀ e j * 𝓗.aux_sym_71 x a v (E₀ j) e'

end aux_sym_3661

namespace AuxNs2289

def derivationComplexDef_8 (g : ℕ) (t : optionDef_95 g) : Derivation ℂ (aux_sym_10545 g) (aux_sym_10545 g) :=
  aux_sym_5167.AuxStruct51.Derivation.auxDef_9798 (aux_sym_5167.AuxStruct51.AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1))

def matrix_det_aux : Prop := auxDef_10646 fun g _ _ T 𝓗 =>
  (∀ E₀ E : Fin g → 𝓗.E, 𝓗.D E₀ ^ g * 𝓗.D E -
      𝓗.D E₀ * (Matrix.of fun i j => 𝓗.D (Function.update E₀ j (E i))).det ∈ T.cone.I) ∧
  (∀ (E₀ : Fin g → 𝓗.E) i j, i ≠ j → 𝓗.D (Function.update E₀ j (E₀ i)) ∈ T.cone.I) ∧
  ∀ a e e', ∑ c, 𝓗.R a e e' c * X (.inl c) ∈ T.cone.I

def auxDef_5614 : Prop := auxDef_10646 fun g _ _ T 𝓗 => ∀ t : optionDef_95 g,
  𝓗.aevalSumDef_2 (fun l => T.ρ (X l)) fun l => derivationComplexDef_8 g t (T.ρ (X l))

def AuxNs5808 : Prop := auxDef_10646 fun g _ _ T 𝓗 =>
  (∀ t : optionDef_95 g, 𝓗.aevalSumDef_2 (fun l => T.ρ (X l)) fun l => derivationComplexDef_8 g t (T.ρ (X l))) →
  ∀ (F : Type) [Field F] [CharZero F] (x : T.cone.θ ⊕ T.cone.η → F), 𝓗.aevalDef x →
    ∀ v, aux_sym_3661.AuxNs410 T.cone x v → 𝓗.aevalSumDef_2 x v

theorem aux_lem_24034 (h₁ : matrix_det_aux) (h₂ : auxDef_5614) (h₃ : AuxNs5808) : AuxNs2289 := by
  intro g M s T R U hM hT hR hU
  obtain ⟨l₁, l₂, l₃⟩ := h₁ g M s T R U hM hT hR hU
  intro F _ _ x hx
  refine ⟨fun E₀ E => ?_, fun E₀ i j hij => ?_, fun a e e' => ?_, fun v aux_sym_6589 => ?_⟩
  · have h := hx.1 _ (l₁ E₀ E)
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, AlgHom.map_det] at h
    exact h
  · exact hx.1 _ (l₂ E₀ i j hij)
  · have h := hx.1 _ (l₃ a e e')
    simpa [aux_sym_3661.aux_sym_71, map_sum] using h
  · exact h₃ g M s T R U hM hT hR hU (h₂ g M s T R U hM hT hR hU) F x hx v aux_sym_6589

end AuxNs2289
end aux_sym_5167.aux_sym_6953.AuxNs6656
