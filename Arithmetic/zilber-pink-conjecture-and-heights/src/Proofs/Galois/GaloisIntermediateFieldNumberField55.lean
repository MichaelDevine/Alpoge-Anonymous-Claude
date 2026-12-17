import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly155
import Proofs.MvPolynomial.MvpolyMatrixDet202

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2424
open Matrix Complex AuxStruct54 NumberField
open aux_sym_7836 (AuxNs5604 auxDef_2239 aux_sym_3308 AuxNs4060)
open AuxNs2521 (aux_sym_8606 aux_sym_6097 aux_sym_10453 aux_sym_8954)

def aux_sym_7783 {p : ℕ} (v : AuxNs5604 p) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ ≃+* ℂ_[p]), ∀ a, v.ν a = ‖j a‖
def auxDef_6416 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (τ : L →+* ℂ) (σ : L ≃ₐ[K] L) (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime → ¬ (p : ℤ) ∣ discr L → Q.IsMaximal →
  Ideal.absNorm (Q.under (𝓞 K)) = p → IsArithFrobAt (𝓞 K) σ Q → ∃ v : AuxNs5604 p, aux_sym_7783 v ∧ (∀ a, v.σ (τ a) = τ (σ a)) ∧
    (∀ a : 𝓞 L, v.ν (τ a) < 1 ↔ a ∈ Q) ∧ ∀ (a : K) (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (τ (algebraMap K L a) - q) < ε
def auxDef_591 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : AuxNs5604 p) y γ, aux_sym_7783 v → aux_sym_10453 D r₀ y → aux_sym_2711 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → aux_sym_8606 (S.C D) v y →
    (S.C D).AuxNs1714 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_3308 c p ∧ auxDef_2239 p (p ^ c') γ w δ
def auxDef_12506 (S : aux_sym_10109) : Prop := aux_sym_3416 → ∀ D, Top.auxDef_13952 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : aux_sym_3583 D.n ℤ) (B : ℕ), aux_sym_10453 D r₀ y → (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → D.aux_sym_7570 U y → D.AuxNs313 U B →
  (∀ i, |t i| ≤ B) → aux_sym_7755 t ∈ U → (∀ a ∈ U, ad D.L ℚ (aux_sym_7755 t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : AuxNs5604 p) γ, aux_sym_7783 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).AuxNs1714 v.σ y y γ → aux_sym_2711 r₀ (γ r₀) 1 → aux_sym_8954 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_3308 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        aux_sym_7836.Sub p E U t y x γ w 𝔱
theorem aux_lem_5624 {S : aux_sym_10109} (h : AuxNs2521.auxDef_591 S) : auxDef_591 S := fun D s r₀ _ hr =>
  let ⟨c, c', ζ, a, b, f⟩ := h D s r₀ hr
  ⟨c, c', ζ, a, b, fun p v y γ _ => f p v y γ⟩

variable {n l : ℕ} (H : AuxNs4060 n l) (Λ : aux_sym_5566.AuxStruct24 l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def AuxNs6111 (μ : Fin l → ℤ) (b : aux_sym_5046 n R) : Prop := ∃ k ∈ aux_sym_5566.G H Λ A, ∃ k' ∈ aux_sym_5566.G H Λ A, b = k * H.aux_sym_9569 μ ϖ * k'
def auxDef_8242 (ν : Fin l → ℤ) (k : aux_sym_5046 n R) : Prop := k ∈ aux_sym_5566.G H Λ A ∧ H.aux_sym_9569 (-ν) ϖ * k * H.aux_sym_9569 ν ϖ ∈ aux_sym_5566.G H Λ A
def auxDef_3104 : Prop := aux_sym_5566.AuxNs366 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, aux_sym_5566.idealDef O ϖ → aux_sym_5566.AuxNs149 c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → AuxNs6111 H Λ O.toSubring ϖ μ b →
    AuxNs6111 H Λ O.toSubring ϖ μ (H.aux_sym_9569 (-ν) ϖ * b * H.aux_sym_9569 ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ aux_sym_5566.G H Λ O.toSubring, ∀ u, w * H.aux_sym_9569 μ u = H.aux_sym_9569 μ' u * w) ∧ auxDef_8242 H Λ O.toSubring ϖ ν k₀ ∧
      auxDef_8242 H Λ O.toSubring ϖ (ν + μ') k ∧ auxDef_8242 H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.aux_sym_9569 μ' ϖ * k'
def polyRingHomEvalDef_5 : Prop := aux_sym_5566.AuxNs366 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  aux_sym_5566.AuxNs149 c O.toSubring → ∀ ν k, auxDef_8242 H Λ O.toSubring ϖ ν k → ∃ B : aux_sym_5046 _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ aux_sym_5566.T H O.toSubring ∧
    auxDef_8242 H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B

end aux_sym_6671.AuxNs2424
