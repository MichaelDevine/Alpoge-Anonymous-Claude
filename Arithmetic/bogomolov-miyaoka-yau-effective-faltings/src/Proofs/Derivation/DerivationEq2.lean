import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5362

open aux_sym_5167.AuxNs6291

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem eq_of_derivation_lem_69 (a : Derivation ℤ F F) (z : F) (m : ℕ) :
    a (z ^ m) * z = (m : F) * z ^ m * a z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination z * ih

theorem of_derivation_lem_201 (hL : AuxNs2638) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : AuxNs1031 d a) (Q : aux_sym_9762 k F) (hQ : Q.aux_decl_218 0 (a Q.aux_sym_350)) {f : F} (hf : Q.aux_decl_218 0 f) :
    Q.aux_decl_218 0 (a f) := by
  have hz := Q.aux_eq_lem_12895 hL.fld_1474
  have h1 := (hL.fld_264 k F Q Q.aux_sym_350 a d hz hl).1
  have hmem : a Q.aux_sym_350 ∈ Q.R := (hL.aux_sym_1768 k F Q _).mpr hQ
  exact (hL.aux_sym_1768 k F Q _).mp (h1.mpr hmem f ((hL.aux_sym_1768 k F Q f).mpr hf))

theorem eq_of_derivation_lem_39 (hL : AuxNs2638) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : AuxNs1031 d a) (P : aux_sym_9762 k F) (hP : P.aux_decl_218 0 (a P.aux_sym_350)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.aux_sym_61 f = -m) :
    ∃ r : F, P.aux_decl_218 0 r ∧ a f = f * (r - (m : F) * (a P.aux_sym_350 / P.aux_sym_350)) := by
  have aux_sym_10234 := P.aux_eq_lem_12895 hL.fld_1474
  have h_step_18726 : P.aux_sym_350 ≠ 0 := P.aux_ne_zero_lem_266 hL.fld_1474
  have h_step_9658 : P.aux_sym_350 ^ m ≠ 0 := pow_ne_zero m h_step_18726
  have hu0 : f * P.aux_sym_350 ^ m ≠ 0 := mul_ne_zero hf h_step_9658
  have h_step_26621 : P.aux_sym_61 (f * P.aux_sym_350 ^ m) = 0 := by
    rw [hL.aux_sym_7194 k F P _ _ hf h_step_9658, P.aux_lem_108 hL.aux_sym_7194 h_step_18726, aux_sym_10234, hm]
    ring
  have aux_sym_1561 : P.aux_decl_218 0 (f * P.aux_sym_350 ^ m) := Or.inr h_step_26621.ge
  have hgi : P.aux_decl_218 0 (f * P.aux_sym_350 ^ m)⁻¹ := by
    refine Or.inr ?_
    rw [P.aux_eq_lem_15486 hL.aux_sym_7194 hu0, h_step_26621, neg_zero]
  refine ⟨a (f * P.aux_sym_350 ^ m) / (f * P.aux_sym_350 ^ m), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    have := P.aux_sym_1014 hL.aux_sym_7194 (of_derivation_lem_201 hL hl P hP aux_sym_1561) hgi
    simpa using this
  · have hu : a (f * P.aux_sym_350 ^ m) = f * a (P.aux_sym_350 ^ m) + P.aux_sym_350 ^ m * a f := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have aux_sym_5406 := eq_of_derivation_lem_69 a P.aux_sym_350 m
    have h_step_2030 : a (f * P.aux_sym_350 ^ m) / (f * P.aux_sym_350 ^ m) =
        (a f * P.aux_sym_350 + f * ((m : F) * a P.aux_sym_350)) / (f * P.aux_sym_350) := by
      rw [div_eq_div_iff hu0 (mul_ne_zero hf h_step_18726)]
      linear_combination (f * P.aux_sym_350) * hu + f ^ 2 * aux_sym_5406
    rw [h_step_2030]
    field_simp
    ring

theorem aux_lem_13935 (hL : AuxNs2638) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : AuxNs1031 d a) (P : aux_sym_9762 k F) (hP : P.aux_decl_218 0 (a P.aux_sym_350)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.aux_sym_61 f = -m) : P.aux_decl_218 (-m - 1) (a f) := by
  obtain ⟨r, hr, he⟩ := eq_of_derivation_lem_39 hL hl P hP hf hm
  have h_step_18726 : P.aux_sym_350 ≠ 0 := P.aux_ne_zero_lem_266 hL.fld_1474
  have hf' : P.aux_decl_218 (-m) f := Or.inr hm.ge
  have hzi : P.aux_decl_218 (-1) P.aux_sym_350⁻¹ := by
    refine Or.inr ?_
    rw [P.aux_eq_lem_15486 hL.aux_sym_7194 h_step_18726, P.aux_eq_lem_12895 hL.fld_1474]
  have hm' : P.aux_decl_218 0 (m : F) := by
    have := P.aux_sym_1816 hL.fld_124 (m : k)
    simpa using this
  have hl' : P.aux_decl_218 (-1) ((m : F) * (a P.aux_sym_350 / P.aux_sym_350)) := by
    rw [div_eq_mul_inv]
    have := P.aux_sym_1014 hL.aux_sym_7194 hm' (P.aux_sym_1014 hL.aux_sym_7194 hP hzi)
    simpa using this
  have hb : P.aux_decl_218 (-1) (r - (m : F) * (a P.aux_sym_350 / P.aux_sym_350)) :=
    P.aux_sym_3675 hL.aux_sym_7194 hL.aux_sym_3120 (P.aux_lem_27824 (by norm_num) hr) hl'
  rw [he]
  have := P.aux_sym_1014 hL.aux_sym_7194 hf' hb
  simpa [sub_eq_add_neg] using this

theorem of_derivation_lem_10 (hL : AuxNs2638) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : AuxNs1031 d a) (P : aux_sym_9762 k F) (hP : P.aux_decl_218 0 (a P.aux_sym_350)) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) {m n : ℕ} (hxm : P.aux_sym_61 x = -m) (h_step_16070 : P.aux_sym_61 y = -n) :
    P.aux_decl_218 (-(m + n : ℤ)) ((n : F) * y * a x - (m : F) * x * a y) := by
  obtain ⟨r1, hr1, he1⟩ := eq_of_derivation_lem_39 hL hl P hP hx hxm
  obtain ⟨r2, aux_sym_4352, aux_sym_5187⟩ := eq_of_derivation_lem_39 hL hl P hP hy h_step_16070
  have aux_sym_8526 : (n : F) * y * a x - (m : F) * x * a y = x * y * ((n : F) * r1 - (m : F) * r2) := by
    rw [he1, aux_sym_5187]
    ring
  have hxy : P.aux_decl_218 (-(m + n : ℤ)) (x * y) := by
    refine Or.inr ?_
    rw [hL.aux_sym_7194 k F P _ _ hx hy, hxm, h_step_16070]
    omega
  have hn' : P.aux_decl_218 0 (n : F) := by simpa using P.aux_sym_1816 hL.fld_124 (n : k)
  have hm' : P.aux_decl_218 0 (m : F) := by simpa using P.aux_sym_1816 hL.fld_124 (m : k)
  have hs : P.aux_decl_218 0 ((n : F) * r1 - (m : F) * r2) :=
    P.aux_sym_3675 hL.aux_sym_7194 hL.aux_sym_3120 (by simpa using P.aux_sym_1014 hL.aux_sym_7194 hn' hr1)
      (by simpa using P.aux_sym_1014 hL.aux_sym_7194 hm' aux_sym_4352)
  rw [aux_sym_8526]
  simpa using P.aux_sym_1014 hL.aux_sym_7194 hxy hs

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5362
