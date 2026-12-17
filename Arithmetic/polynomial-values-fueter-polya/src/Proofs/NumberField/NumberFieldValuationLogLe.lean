module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank13

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain

private theorem le_of_number_field_lem_33 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y z : F} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : v.valuation F z ≤ v.valuation F y) : min (aux_sym_7900 v x) (aux_sym_7900 v y) ≤ aux_sym_7900 v z := by
  have aux_sym_5417 : (v.valuation F z).log ≤ (v.valuation F y).log :=
    (WithZero.log_le_log ((map_ne_zero _).mpr hz) ((map_ne_zero _).mpr hy)).2 h
  exact (min_le_right _ _).trans (by unfold aux_sym_7900; exact neg_le_neg aux_sym_5417)

theorem aux_lem_10274 : numberFieldDef_18 := by
  intro F _ _ v x y hx hy hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hvx : v.valuation F x ≠ 0 := (map_ne_zero _).mpr hx
  have hvy : v.valuation F y ≠ 0 := (map_ne_zero _).mpr hy
  constructor
  · rcases le_total (v.valuation F x) (v.valuation F y) with h | h
    · exact le_of_number_field_lem_33 v hy hd
        ((Valuation.map_sub _ x y).trans (max_eq_right h).le)
    · rw [min_comm]
      exact le_of_number_field_lem_33 v hx hd
        ((Valuation.map_sub _ x y).trans (max_eq_left h).le)
  · intro aux_sym_8036
    have hne' : v.valuation F x ≠ v.valuation F y := fun h => aux_sym_8036 (by unfold aux_sym_7900; rw [h])
    rcases lt_or_gt_of_ne hne' with h | h
    · have aux_sym_5417 := (WithZero.log_lt_log hvx hvy).2 h
      rw [min_eq_right (by unfold aux_sym_7900; exact (neg_lt_neg aux_sym_5417).le)]
      unfold aux_sym_7900
      rw [Valuation.map_sub_eq_of_lt_right _ h]
    · have aux_sym_5417 := (WithZero.log_lt_log hvy hvx).2 h
      rw [min_eq_left (by unfold aux_sym_7900; exact (neg_lt_neg aux_sym_5417).le)]
      unfold aux_sym_7900
      rw [Valuation.map_sub_eq_of_lt_left _ h]

end aux_sym_5167.AuxNs1866
