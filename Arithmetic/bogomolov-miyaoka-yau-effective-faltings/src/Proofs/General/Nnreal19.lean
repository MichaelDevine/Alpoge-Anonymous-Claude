import Proofs.Submodule.SubmoduleNnrealFinset6

namespace aux_sym_5167.AuxNs6291.Height

open AuxNs253
open scoped Classical NNReal

theorem aux_lem_27374 : auxDef_6912 := by
  intro cl aux_sym_2765 aux_sym_6762 co _ us L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB x
  obtain ⟨y, hy, aux_sym_3129, h_step_55211⟩ := us L S hB (M.sp x)
  obtain ⟨s, hs, h1, rfl⟩ := aux_sym_2765.aux_sym_1139 L Ω F t ht hg X b S M hM hB 3 (by omega) y hy
  obtain ⟨g1, g2, aux_sym_8244⟩ := AuxNs2693.gen cl aux_sym_6762 co ht hg hM x (by omega) hs h1
  obtain ⟨v1, -, aux_sym_9003⟩ := (aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.1 (M.sp x)
  obtain ⟨h2, h3⟩ := hM.value _ _ g1
  have aux_sym_6612 : M.aux_sym_8801 X (-1) (M.gen X (M.sp x)) (M.sp x).1 ≠ 0 := (hM.toAuxStruct159.aux_iff_lem_2068 v1.le).1 v1
  have s0 := ((aux_sym_2765.skel L S).2.2.1 (M.sp x)).1
  have := aux_sym_7087.aux_eq_lem_43 (h3 x (M.aux_sym_9276 x)) ((aux_sym_9762.aux_iff_lem_31 _ cl
    (g2 ▸ mul_ne_zero aux_sym_3129 (zpow_ne_zero _ aux_sym_6612)) h2).2 (by
      rw [aux_sym_9762.aux_eq_lem_10546 _ cl.aux_sym_7194 aux_sym_6612 s0] at aux_sym_9003
      rw [cl.aux_sym_7194 _ _ _ _ _ aux_sym_3129 (pow_ne_zero _ s0), aux_sym_9762.aux_lem_108 _ cl.aux_sym_7194 s0] at h_step_55211
      rw [g2, cl.aux_sym_7194 _ _ _ _ _ aux_sym_3129 (zpow_ne_zero _ aux_sym_6612), aux_sym_9762.aux_eq_lem_11419 _ cl.aux_sym_7194 aux_sym_6612]
      push_cast at h_step_55211
      omega))
  rw [(co Ω F X x _ (x.aux_eq_lem_12895 cl.fld_1474)).2.2.2.2.2.2.1 _ (g1.1 x (M.aux_sym_9276 x)),
    (aux_sym_8244 0 (by simpa using (aux_iff_lem_444 cl).1 hs x)).2, map_mul, map_zpow₀, zpow_ofNat] at this
  exact ⟨s, hs, h1, this⟩

end aux_sym_5167.AuxNs6291.Height
