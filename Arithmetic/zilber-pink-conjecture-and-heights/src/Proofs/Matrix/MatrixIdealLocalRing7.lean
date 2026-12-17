import Proofs.MvPolynomial.MvpolyMatrixDet202
import Proofs.IntermediateField.IntermediateFieldDetComplex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix IsLocalRing
open aux_sym_7836 (AuxNs4060 aux_sym_10647 Eqv aux_sym_4062)
open Lie (AuxNs120 aux_sym_1028)
variable {n l : ℕ} (H : AuxNs4060 n l) {R : Type} [CommRing R]
variable (Λ : AuxStruct24 l) (A : Subring R)
def AuxNs3516 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.Y.AuxStruct232) (P : ∀ {n l : ℕ}, AuxNs4060 n l → ℕ → AuxStruct24 l → Prop) : Prop := ∀ n l (H : AuxNs4060 n l), Std H → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 H).aux_decl_400 (Sₜ)))) h_step_10426 aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ ∀ Λ, P H c Λ
theorem AuxNs3516.up {h_step_22843 h_step_10426 h_step_18191 : ℕ} {Sₜ h_step_35028 : aux_sym_4729.Y.AuxStruct232} {P} (h_step_38883 : AuxNs3516 (h_step_10426 := h_step_22843) (Sₜ := h_step_35028) P) [h_step_33965 : aux_sym_4729.Y.aux_sym_5701 Sₜ h_step_35028 h_step_18191]
    [aux_sym_4729.Y.Le (Nat.add h_step_22843 h_step_18191) h_step_10426] : AuxNs3516 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) P := @fun x0 x1 aux_sym_9368 aux_sym_9616 => (@h_step_38883 x0 x1 aux_sym_9368 aux_sym_9616).lift h_step_33965
def subringDef_24 : Prop := AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), AuxNs149 c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, AuxNs120 H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.aux_sym_9569 ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.aux_sym_9569 ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.aux_sym_9569 ν u * x H i (a * u⁻¹.1))
def localRingSubringFinsetDef : Prop := AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c _ => ∃ 𝒟 : Finset (aux_sym_5046 _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], AuxNs149 c (⊤ : Subring R) → ∀ g : aux_sym_5046 _ R,
    AuxNs120 H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def subringDef_17 : Prop := AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), AuxNs149 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ aux_sym_10408 H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def subringDef_12 : Prop := AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, idealDef O ϖ → AuxNs149 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.aux_sym_9569 ν ϖ * k'
def subringDef_16 : Prop := AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), AuxNs149 c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O
def idealDef_77 : Prop := AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  AuxNs149 c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), idealDef_9 I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), idealDef_9 I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : aux_sym_3583 _ O, AuxStruct67 H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), idealDef_9 I k 1 ∧ AuxStruct67 H (k *ᵥ y)
def subringDef_18 : Prop := AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], AuxNs149 c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ aux_sym_10408 H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : aux_sym_3583 _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), AuxStruct67 H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def localRingRingHomSubringDef : Prop := AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : aux_sym_5046 _ O), 2 ≤ q →
  AuxNs149 c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → AuxNs120 H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def localRingRingHomSubringDef_2 : Prop := AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), AuxNs149 c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.aux_sym_9569 ν ζ * k.map τ
end aux_sym_6671.aux_sym_5566
