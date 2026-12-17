module
public import Proofs.WittVector.WittNumberFieldPlace2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

def AuxNs6316 : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ), Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ) (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, aux_sym_2211 (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 → AuxNs1135 κ L y

def wittNumberFieldRingHomDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (d p : ℕ) [Fact p.Prime]
  (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (x : 𝓞 F),
  (∀ y, ∏ i, σ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) → ¬ (p : ℤ) ∣ Algebra.norm ℤ x →
    ∀ i, (σ i x).coeff 0 ≠ 0

def mvpolyRingHomDef_7 : Prop :=
  (∀ (α β σ μ R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (q : β ⊕ Bool ⊕ μ × μ),
    map f (mvpolyDef_41 den num e u a E mon q) = mvpolyDef_41 (map f den) (fun l => map f (num l)) e u a E mon q) ∧
  ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (g : MvPolynomial (γ ⊕ α) ℤ),
    specialize (f ∘ c) g = map f (specialize c g)

def numberFieldDef_130 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (D : 𝓞 F) (T : ℝ), D ≠ 0 → aux_sym_2211 D ≤ T → ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ aux_sym_2211 ζ ≤ d * T + C * aux_sym_7133 F ∧
    aux_sym_2211 (ζ * D) ≤ T + C * aux_sym_7133 F ∧ d * T ≤ aux_sym_17 (Algebra.norm ℤ (ζ * D)) + C * aux_sym_7133 F

def auxDef_7505 : Prop := numberFieldPlaceDef_4 → AuxNs770 → numberFieldDef_130

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
