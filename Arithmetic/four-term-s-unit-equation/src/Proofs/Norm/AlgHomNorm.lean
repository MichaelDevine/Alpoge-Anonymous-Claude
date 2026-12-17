import Proofs.Norm.AlgHomNorm3
import Proofs.Norm.NormEq4

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_lem_31442 : auxDef_5490 := by
  rintro - K F _ _ _ _ _ _ D a la h2 hR ⟨u, c, hu, u0, u1, c1, h_step_50428⟩ ⟨d1, d2⟩
  haveI := hR.aux_sym_8914
  obtain ⟨C, hx, hz, -⟩ := hR.aux_decl_285 h2
  have aux_sym_5889 := C.aux_sym_5889
  have aux_sym_9587 := C.aux_sym_9587
  obtain ⟨m, cm, hm⟩ := (aux_sym_10149.aux_sym_121 2 : aux_sym_10149 (2 : aux_sym_3833 K (a 1))).aux_sym_196 four_pos
  have nm : aux_sym_326 (1 / 4) = aux_sym_6 m := (pow_left_inj₀ (aux_lt_lem_1122 _).le (aux_sym_3290 _) four_ne_zero).1 (by
    rw [aux_eq_lem_16378 _ 4 1 (by norm_num), ← aux_lem_21375, hm, C.aux_sym_6544, pow_one])
  obtain ⟨k, aux_sym_6527, aux_sym_2375⟩ := cm.val
  rw [nm, aux_sym_2375, aux_sym_2891, ← hz] at d1
  rw [nm, aux_sym_2375, auxDef_11174, ← hx] at d2
  replace d1 : aux_sym_6 (C.z - 1) ≤ aux_sym_6 m := d1.aux_sym_344.trans aux_sym_2375.ge
  replace d2 : aux_sym_6 (C.x - aux_decl_268 K (a 1)) ≤ aux_sym_6 m := d2.aux_sym_344.trans aux_sym_2375.ge
  obtain ⟨s, hs, -, aux_sym_7356⟩ := cm.aux_sym_148 d1
  obtain ⟨r, hr, -, aux_sym_8744⟩ := cm.aux_sym_148 d2
  replace aux_sym_7356 := aux_sym_7356 1 (by gg)
  replace aux_sym_8744 := aux_sym_8744 1 (by gg)
  have N : AuxStruct196 C m 1 s (r - s) :=
    ⟨cm, aux_sym_10149.aux_sym_62, aux_sym_7356, by gg, by linear_combination hs, by linear_combination hr, by linear_combination -hm⟩
  have h1 := N.aux_sym_162 aux_sym_8744
  have p0 : 0 < ‖k‖ := (aux_sym_10510 N.aux_sym_3731).trans_eq aux_sym_2375
  have aux_sym_5270 : algebraMap K F k ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
  have aux_sym_10152 : ∀ x : K, u (algebraMap K F x) ≤ 1 := fun x => by simpa using AuxNs1678.c (t := a 1) x u hu
  have e1 : a 0 - a 1 = algebraMap K F k * r := by rw [← hx, ← aux_sym_6527]; exact congrArg Subtype.val hr
  have h3 : u (r - algebraMap K F (-c / k)) < 1 := by
    have := mul_lt_one_of_lt_of_le (u.map_sub_lt u0 u1) (aux_sym_10152 k⁻¹)
    rw [← map_mul] at this
    convert this using 2
    rw [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -e1
  have h4 : u ((r : F) ^ 2 + r * a 1 - algebraMap K F (-c / k * (-c / k + c))) < 1 := by
    have aux_sym_8407 : u (r : F) ≤ 1 := by simpa using u.map_add_le h3.le (aux_sym_10152 (-c / k))
    have aux_sym_6691 := mul_lt_one_of_lt_of_le h3 (u.map_add_le (u.map_add_le aux_sym_8407 (aux_sym_10152 (-c / k))) (aux_sym_10152 c))
    have aux_sym_5404 := mul_lt_one_of_lt_of_le u1 aux_sym_8407
    rw [← map_mul] at aux_sym_6691 aux_sym_5404
    convert u.map_add_lt aux_sym_6691 aux_sym_5404 using 2
    rw [map_mul, map_add]; ring
  have g2 : aux_sym_4202 2 (r ^ 2 + r * aux_decl_268 K (a 1)) := by gg
  have h5 := (C.spec.val 2 _ _ u c _ g2 (aux_sym_3290 _) (aux_lem_12193 le_rfl) hu u1 h_step_50428 h4).trans_lt h1
  have aux_sym_5336 : ‖k‖ < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by rw [← aux_sym_2375, ← aux_lem_21375, hm, C.aux_sym_6544]; norm_num)
  have aux_sym_8407 : 1 ≤ ‖c / k‖ := by rw [norm_div, one_le_div p0, ← aux_sym_2375, ← nm]; exact c1
  have aux_sym_6691 : 1 ≤ ‖1 - k‖ := le_of_not_gt fun b => by
    have := IsUltrametricDist.norm_add_le_max (1 - k) k
    rw [sub_add_cancel, norm_one] at this
    exact this.not_gt (max_lt b aux_sym_5336)
  rw [show -c / k * (-c / k + c) = c / k * (c / k * (1 - k)) by
    have := norm_pos_iff.1 p0
    field_simp; ring, norm_mul, norm_mul] at h5
  exact h5.not_ge (one_le_mul_of_one_le_of_one_le aux_sym_8407 (one_le_mul_of_one_le_of_one_le aux_sym_8407 aux_sym_6691))

end aux_sym_5167.AuxNs1900
