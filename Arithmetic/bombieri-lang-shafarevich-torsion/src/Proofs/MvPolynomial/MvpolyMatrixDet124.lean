import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly6
import Proofs.IntermediateField.IntermediateFieldValuationDerivation18
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6818.aux_sym_6058
open aux_sym_10004 MvPolynomial Module aux_sym_10583
noncomputable section
variable {ν : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

abbrev aux_sym_4958 (ν : ℕ) (L : Type) : Type := MvPowerSeries (Fin ν) L
def aux_sym_5701 (K : ℕ) (p : aux_sym_4958 ν L) (t : O.ValueGroup) : Prop := ∀ α : Fin ν →₀ ℕ, α.degree ≤ K → O.valuation (p.coeff α) ≤ t
def aux_sym_4881 (P : AuxNs223 L ν) (t : O.ValueGroup) : Prop := ∀ α, O.valuation (P.coeff α) ≤ t
def aux_decl_770 (ξ : Fin (ν + 1) → aux_sym_4958 ν L) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L :=
  .of fun a => Fin.cons ((ξ a).coeff 0) fun i => (ξ a).coeff (Finsupp.single i 1)
structure AuxNs444 (Φ : Fin (ν + 1) → AuxNs223 L ν) (K j : ℕ) (e : O.ValueGroup) (ξ : Fin (ν + 1) → aux_sym_4958 ν L) (β : L) : Prop where
  ne : (aux_decl_770 ξ).det ≠ 0
  fld_2811 : β ≠ 0
  int : ∀ a, aux_sym_5701 O K (ξ a) 1
  phi : ∀ a, aux_sym_5701 O K (aeval ξ (Φ a)) (O.valuation β)
  one_le : 1 ≤ e
  aux_sym_7356 : ∀ a, aux_sym_4881 O (C β⁻¹ * Φ a) e
  high : ∀ (P : AuxNs223 L ν) (n : ℕ), aux_sym_4881 O P (e ^ n) → ∀ α : Fin ν →₀ ℕ, n * j < α.degree → α.degree ≤ K →
    O.valuation ((aeval ξ P).coeff α) ≤ 1
  dual : ∀ (a : Fin (ν + 1)) (α : Fin ν →₀ ℕ), j < α.degree → α.degree ≤ K →
    O.valuation (∑ b, (aux_decl_770 ξ)⁻¹ a b * (ξ b).coeff α) ≤ 1
section
open Classical
variable {n b : ℕ} (g : Basis (aux_sym_6957 ν (8 * n + b)) L (homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)))
def AuxNs4597 (a : ℕ) (ξ : Fin (ν + 1) → aux_sym_4958 ν L) (β : L) : L :=
  (Matrix.of fun α γ : aux_sym_6957 ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : AuxNs223 L ν)).coeff γ.1).det
end

end
end AuxNs6818.aux_sym_6058
