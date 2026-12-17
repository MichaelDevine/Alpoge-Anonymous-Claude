module
public import Proofs.Polynomial.PolyLinearMapCoeffNeZero
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero15

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs4625

theorem aux_iff_lem_1628 {M : Type} [AddCommGroup M] (f : Module.End ℤ M) (H : AddSubgroup M)
    (hH : ∀ b, b ∈ H ↔ f b ∈ H) (j : ℕ) (b : M) : b ∈ H ↔ (f ^ j) b ∈ H := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ← hH, ih]

end AuxNs4625

open AuxNs4625 in
theorem aux_lem_11687 : AuxNs4625 := by
  intro h_step_38211 h_step_50854 G G' G'' aux_sym_5952 hJ' hT h_step_52494 h_step_5210 h_step_23698 aux_sym_3059 h_step_8240 S g θ hS Ω _ _ _ _ _ _ P o ξ T Ψ σ Φ x w h_step_10905 hΦ hΦs
    hxw hgen h_step_34320
  have hH : ∀ b, b ∈ Ψ.H ↔ S.aux_sym_47 σ b ∈ Ψ.H := fun b => (Ψ.aux_sym_3575 σ h_step_10905 b).2
  obtain ⟨Φ₁, hn, h0, hs₁, hΦ₁⟩ := aux_lem_15611 (S.aux_sym_47 σ) Ψ.H hH hΦ hΦs
  obtain ⟨q, N, hxq, hN, h_step_3918, hq⟩ := ne_zero_of_poly_alg_hom_lem_4 h_step_38211 h_step_50854 aux_sym_5952 hJ' hT h_step_52494 h_step_5210 h_step_23698 aux_sym_3059 h_step_8240 S g θ hS Ω P
    o ξ T Ψ σ h_step_10905 Φ₁ hn h0 hs₁ x w hxw hgen (hΦ₁ x h_step_34320)
  obtain ⟨c, hc⟩ := h_step_3918
  have h_step_44009 : (S.aux_sym_47 σ ^ (G'' g).factorial) q = q := by
    rw [hc, pow_mul]
    clear hc
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, Module.End.mul_apply, hq, ih]
  have h_step_13865 := (aux_iff_lem_1628 (S.aux_sym_47 σ) Ψ.H hH (G'' g).factorial (x - q)).1 hxq
  have key : (S.aux_sym_47 σ ^ (G'' g).factorial) x - x =
      (S.aux_sym_47 σ ^ (G'' g).factorial) (x - q) - (x - q) := by
    rw [map_sub, h_step_44009]
    abel
  rw [key]
  exact Ψ.H.sub_mem h_step_13865 hxq

end AuxNs3019.AuxNs3294
