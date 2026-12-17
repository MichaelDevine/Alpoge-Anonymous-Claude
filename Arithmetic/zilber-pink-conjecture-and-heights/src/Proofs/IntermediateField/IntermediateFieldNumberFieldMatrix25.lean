import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly111

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_4504 NumberField
open aux_sym_6671.aux_sym_7836 (AuxNs5604 aux_sym_10647 aux_sym_3308 aux_sym_3395)
open aux_sym_6671.AuxNs2521 (aux_sym_6097 aux_sym_8606 aux_sym_8954)
def auxDef_4327 {D : AuxStruct54} (p E : ℕ) (δ : aux_sym_5046 D.n ℚ) : Prop :=
  (aux_sym_3416 → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, aux_sym_10647 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ True
def coprimeDef_11 {D : AuxStruct54} (m p E : ℕ) (t : aux_sym_3583 D.n ℤ) (γ : ℕ → aux_sym_5046 D.n ℤ) (w : ℕ → aux_sym_5527 D.n) (𝔱 : aux_sym_5898 D.n) : Prop := 0 < m ∧
  ∀ (N : ℕ) (g : aux_sym_5046 D.n ℚ), aux_sym_7836.AuxNs34 p N → D.Hom D g → g *ᵥ aux_sym_7755 t = aux_sym_7755 t → aux_sym_10647 N g → (∃ A, aux_sym_3395 (γ (N ^ 2)) * g = g * aux_sym_3395 A) →
    Set.encard {Λ : Set (aux_sym_5046 D.n ℚ) | ∃ (s : aux_sym_5046 D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ aux_sym_10647 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s ^ m * aux_sym_3395 (w (N ^ 2))⁻¹.1 * g * aux_sym_3395 A}} ≤ E
def auxDef_8600 {D : AuxStruct54} (m p E : ℕ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (y x : aux_sym_3583 D.n ℝ) (γ : ℕ → aux_sym_5046 D.n ℤ) (w : ℕ → aux_sym_5527 D.n) (𝔱 : aux_sym_5898 D.n) : Prop :=
  coprimeDef_11 m p E t γ w 𝔱 ∧ x ∈ D.aux_sym_179 U y ∧ 𝔱 ≤ U ∧ (∀ M, aux_sym_7836.AuxNs34 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, aux_sym_3395 (w M).1 *ᵥ a ∈ U) ∧ True
def aux_decl_370 (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
variable (S : aux_sym_10109) (D : AuxStruct54) (R : ℕ)
section
variable (r₀ : ℕ) [Fact r₀.Prime]
def auxDef_2196 (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : AuxNs5604 p) y γ, AuxNs2424.aux_sym_7783 v → AuxNs2521.aux_sym_10453 D r₀ y → aux_sym_2711 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → aux_sym_8606 (S.C D) v y →
    (S.C D).AuxNs1714 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_3308 c p ∧ auxDef_4327 p (p ^ c') δ
def primeDef_32 (c c' m : ℕ) : Prop := 0 < c ∧
  ∀ y k η U (t : aux_sym_3583 D.n ℤ) (B : ℕ), AuxNs2521.aux_sym_10453 D r₀ y → (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → AuxStruct27 D U t y → D.AuxNs313 U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : AuxNs5604 p) γ, AuxNs2424.aux_sym_7783 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).AuxNs1714 v.σ y y γ → aux_sym_2711 r₀ (γ r₀) 1 → aux_sym_8954 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_3308 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        auxDef_8600 m p E U t y x γ w 𝔱
def AuxStruct21 : Prop := (∃ c, ∃ c' ≤ R, ∃ ζ, aux_sym_1701 R ζ ∧ auxDef_2196 S D r₀ c c' ζ) ∧
  (Lie.AuxNs46 D.L → ∃ c, ∃ c' ≤ R, primeDef_32 S D r₀ c c' (aux_decl_370 D.n))
end

end aux_sym_4729.AuxNs5718
