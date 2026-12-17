import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero6

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs6354
open MvPolynomial Set
open aux_sym_10583 (aux_sym_407)

theorem aux_sym_211 : AuxNs2186.auxDef_6107 := by
  intro k K _ _ _ _ _ σ _ _ z D aux_sym_4243 ι _ ξ top _ tg O o m
  classical
  obtain ⟨q, hq⟩ := aux_sym_296 o m
  have hI : ∀ F ∈ aux_sym_407 k ξ, aeval ξ F = 0 := fun F h => h
  obtain ⟨J, aux_sym_5952⟩ := tg q fun F h => hq F (by rw [hI F h, map_zero]; exact zero_lt_one)
  choose F hF aux_sym_8653 using aux_decl_343 (aux_sym_407 k ξ) q (range J) fun w h s => aux_sym_5952 w h (_root_.funext fun a => s _ ⟨a, rfl⟩)
  obtain ⟨d, hd⟩ : ∃ d : MvPolynomial ι k, d = (Matrix.of fun i l : {i // i ∉ range J} => pderiv l.1 (F i)).det := ⟨_, rfl⟩
  have d1 : aeval q d = 1 := by
    rw [hd, AlgHom.map_det, ← Matrix.det_one (n := {i // i ∉ range J})]
    refine congrArg Matrix.det (Matrix.ext fun i l => (aux_sym_8653 i l).trans ?_)
    rw [Matrix.one_apply]
  have v1 : O.valuation (aeval ξ d) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (pm o m d))
    (not_lt.1 fun h => one_ne_zero (d1.symm.trans (hq d h)))
  have aux_sym_783 : ∀ i ∉ range J, ∃ G ∈ aux_sym_407 k ξ, aeval ξ (pderiv i G) = aeval ξ d ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l G) = 0 := fun i n => by
    obtain ⟨G, mG, e⟩ := aux_sym_56 (aux_sym_407 k ξ) hI (fun l : {i // i ∉ range J} => l.1) F hF ⟨i, n⟩
    exact ⟨G, mG, (e ⟨i, n⟩).trans ((if_pos rfl).trans (congrArg _ hd.symm)), fun l n' ne =>
      (e ⟨l, n'⟩).trans (if_neg fun r => ne (congrArg Subtype.val r).symm)⟩
  refine ⟨J, aeval ξ d, ⟨?_, aux_sym_783⟩, v1, aux_sym_9017.AuxNs1754.AuxNs4330.of_derivation_lem_255 aux_sym_4243.2 (aux_sym_9316 aux_sym_4243.3 top fun δ h i => ?_)⟩
  · rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨d, rfl⟩
  have hr : ∀ l ∈ range J, δ (ξ l) = 0 := by
    rintro _ ⟨a, rfl⟩
    exact h a
  by_cases r : i ∈ range J
  · exact hr i r
  obtain ⟨G, mG, e, e'⟩ := aux_sym_783 i r
  refine aux_sym_302 δ (hI G mG) i (e.trans_ne fun z => ?_) fun l ne => (em (l ∈ range J)).symm.imp (fun n => e' l n ne) (hr l)
  rw [z, map_zero] at v1
  exact zero_ne_one v1

end AuxNs2186.AuxNs6354
