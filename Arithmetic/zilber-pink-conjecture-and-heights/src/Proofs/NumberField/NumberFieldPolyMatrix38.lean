import Proofs.Galois.GaloisIntermediateFieldNumberField55
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix25
import Proofs.Matrix.MatrixIdealLocalRing7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2424
open Matrix Complex AuxStruct54 NumberField
open aux_sym_7836 (AuxNs5604 auxDef_2239 aux_sym_3308 AuxNs4060)
open AuxNs2521 (aux_sym_8606 aux_sym_6097 aux_sym_10453 aux_sym_8954)
def primeComplexDef_10 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 r₀))) (aux_sym_4729.Y.aux_sym_326 37) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 r₀))) (aux_sym_4729.Y.aux_sym_326 37) aux_sym_4729.Y.aux_sym_10453 fun (c' : ℕ) => aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 r₀))) (aux_sym_4729.Y.aux_sym_326 37) aux_sym_4729.Y.aux_sym_10453 fun (ζ : ℂ) => 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : AuxNs5604 p) y γ, aux_sym_7783 v → aux_sym_10453 D r₀ y → aux_sym_2711 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → aux_sym_8606 (S.C D) v y →
    (S.C D).AuxNs1714 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_3308 c p ∧ aux_sym_4729.AuxNs5718.auxDef_4327 p (p ^ c') δ
variable {n l : ℕ} (H : AuxNs4060 n l) (Λ : aux_sym_5566.AuxStruct24 l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def auxDef_7137 : Prop := aux_sym_5566.AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, aux_sym_5566.idealDef O ϖ → aux_sym_5566.AuxNs149 c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → AuxNs6111 H Λ O.toSubring ϖ μ b →
    AuxNs6111 H Λ O.toSubring ϖ μ (H.aux_sym_9569 (-ν) ϖ * b * H.aux_sym_9569 ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ aux_sym_5566.G H Λ O.toSubring, ∀ u, w * H.aux_sym_9569 μ u = H.aux_sym_9569 μ' u * w) ∧ auxDef_8242 H Λ O.toSubring ϖ ν k₀ ∧
      auxDef_8242 H Λ O.toSubring ϖ (ν + μ') k ∧ auxDef_8242 H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.aux_sym_9569 μ' ϖ * k'
def polyRingHomEvalDef_6 : Prop := aux_sym_5566.AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  aux_sym_5566.AuxNs149 c O.toSubring → ∀ ν k, auxDef_8242 H Λ O.toSubring ϖ ν k → ∃ B : aux_sym_5046 _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ aux_sym_5566.T H O.toSubring ∧
    auxDef_8242 H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B
end aux_sym_6671.AuxNs2424
