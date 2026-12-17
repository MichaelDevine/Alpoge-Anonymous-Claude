import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module AuxNs253
open scoped Classical NNReal

theorem aux_lem_4422 : auxDef_6800 := by
  intro AuxStruct114 K L Ω F _ _ _ _ _ _ t ht X b S M hP β n q
  have cl := AuxStruct114.aux_sym_5632
  obtain ⟨f2, v1, v2, aux_sym_9003⟩ := K.aux_sym_1281 L Ω F t ht X b S M hP β
  have go := fun h => (K.fld_450 L Ω F t ht X b S M hP β h).2
  generalize M.gen X β = g at *
  have aux_sym_6713 : g ≠ 0 := fun h => by simp [h, AuxStruct121.aux_sym_4658] at v1
  have e : ∀ i, q * g ^ n = q / X.D (M.z i) ^ n * (g / X.D (M.z i) ^ (-1 : ℤ)) ^ n := fun i => by
    have := zpow_ne_zero n (K.vertex L Ω F t ht X b S M hP i).2.2
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have aux_sym_4028 : ∀ i, M.aux_sym_4658 X (-1) i g = 1 → M.v i (q * g ^ n) = M.aux_sym_4658 X n i q := fun i h => by
    rw [e i, map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one, AuxStruct121.aux_sym_4658]
  have s0 := ((K.skel L S).2.2.1 β).1
  have u0 := div_ne_zero (show M.aux_sym_8801 X (-1) g β.1 ≠ 0 from (hP.toAuxStruct159.aux_iff_lem_2068 v1.le).1 v1) s0
  refine ⟨aux_sym_4028 _ v1, aux_sym_4028 _ v2, fun q0 x hx => ?_, _, zpow_ne_zero n u0, ?_, fun h => ?_, fun h => ?_⟩
  · rw [cl.aux_sym_7194 _ _ _ _ _ q0 (zpow_ne_zero _ aux_sym_6713), x.aux_eq_lem_11419 cl.aux_sym_7194 aux_sym_6713, f2 x hx]
  · rw [β.2.aux_eq_lem_11419 cl.aux_sym_7194 u0, aux_sym_9003, mul_zero]
  · rw [β.2.aux_eq_lem_201 cl u0 aux_sym_9003, β.2.aux_lem_611 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 (c := 1) (by simpa using go h),
      one_zpow]
  · rw [e β.1, hP.aux_sym_6601 _ _ _ h (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]), hP.toAuxStruct159.aux_eq_lem_1979 v1,
      mul_assoc, ← mul_zpow, mul_div_cancel₀ _ s0]
    rfl

end aux_sym_5167.AuxNs6291.AuxNs6143
