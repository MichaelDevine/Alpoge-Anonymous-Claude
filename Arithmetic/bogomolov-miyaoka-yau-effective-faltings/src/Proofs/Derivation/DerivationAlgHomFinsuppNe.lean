import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace DerivationAlgHomNs9

variable {k : Type} [Field k] [AuxNs699 k (RatFunc k)]

private theorem alg_hom_ne_lem_6 (hC : algHomDef_173) {P : aux_sym_9762 k (RatFunc k)}
    (hP : P.aux_sym_61 RatFunc.X = -1) (c : k) : (RatFunc.X : RatFunc k) ≠ algebraMap k (RatFunc k) c := by
  intro h
  rw [h] at hP
  by_cases hc : c = 0
  · rw [hc, map_zero, aux_sym_9762.aux_sym_210] at hP
    exact absurd hP (by norm_num)
  · rw [hC k (RatFunc k) P c hc] at hP
    exact absurd hP (by norm_num)

private theorem aux_eq_lem_6017 (hK : auxDef_10702) (hM : auxDef_6758) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : aux_sym_9762 k (RatFunc k)} (hP : P.aux_sym_61 RatFunc.X = -1) :
    Φ.K P = -2 := by
  have h_step_54353 : (RatFunc.X : RatFunc k) ≠ 0 := by
    intro h
    rw [h, aux_sym_9762.aux_sym_210] at hP
    exact absurd hP (by norm_num)
  have hz : P.aux_sym_61 (RatFunc.X : RatFunc k)⁻¹ = 1 := by
    rw [P.aux_eq_lem_15486 hM h_step_54353, hP]; rfl
  rw [hK k (RatFunc k) Φ P _ hz, Derivation.leibniz_inv, ← hx, Φ.hD, smul_eq_mul, mul_one, hx,
    P.aux_sym_285 hM, P.aux_lem_108 hM (inv_ne_zero h_step_54353), hz]
  norm_num

private theorem eq_zero_of_alg_hom_lem_30 (hK : auxDef_10702) (hM : auxDef_6758) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : aux_sym_9762 k (RatFunc k)} {a : k}
    (hP : P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) : Φ.K P = 0 := by
  rw [hK k (RatFunc k) Φ P _ hP, map_sub, Derivation.map_algebraMap, sub_zero, ← hx, Φ.hD,
    P.aux_lem_603 hM]
  rfl

end DerivationAlgHomNs9

theorem aux_lem_14902 : auxDef_2010 := by
  intro h_step_53000 hPl h_step_28045 hK hM _hA hC h_step_21272 h_step_34629 h_step_34781 k _ _ _
  have : AuxNs699 k (RatFunc k) := h_step_53000 k
  refine ⟨this, ?_⟩
  obtain ⟨aux_sym_3246, -, ⟨Pinf, h_step_7312, huniq⟩⟩ := hPl k
  obtain ⟨D, hD⟩ := h_step_34781 k (RatFunc k) RatFunc.X (DerivationAlgHomNs9.alg_hom_ne_lem_6 hC h_step_7312)
  let Φ : Frame k (RatFunc k) := ⟨RatFunc.X, D, hD⟩
  have h_step_26 : Φ.K = Finsupp.single Pinf (-2) := by
    ext P
    by_cases hP : P = Pinf
    · subst hP
      rw [Finsupp.single_eq_same]
      exact DerivationAlgHomNs9.aux_eq_lem_6017 hK hM Φ rfl h_step_7312
    · rw [Finsupp.single_eq_of_ne hP]
      rcases aux_sym_3246 P with ⟨a, ha⟩ | h
      · exact DerivationAlgHomNs9.eq_zero_of_alg_hom_lem_30 hK hM Φ rfl ha
      · exact absurd (huniq P h) hP
  have h := h_step_28045 k (RatFunc k) Φ
  rw [h_step_26, AuxNs84.aux_sym_377, Finsupp.sum_single_index rfl] at h
  omega

end aux_sym_5167.AuxNs6291
