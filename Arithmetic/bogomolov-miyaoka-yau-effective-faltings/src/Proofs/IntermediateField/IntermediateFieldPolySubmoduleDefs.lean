module
public import Proofs.IntermediateField.IntermediateFieldPolyNeZero

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
variable (R) in
structure aux_sym_7087 (t : L) (P : aux_sym_360 k L) (Q : aux_sym_360 aux_sym_1352 aux_sym_1288) : Prop where
  le_one : P.1 t ≤ 1
  aux_sym_911 : P.ev t ∈ R.algHomComapDef_15
  fld_1151 : Q.1 (R.aux_sym_269 t) ≤ 1
  fld_1178 : ∀ f ∈ valuationSubalgebraDef k t, f ∈ R.W → Q.ev (R.aux_sym_269 f) = R.auxDef_8635 (P.ev f)

variable {t : L}

theorem AuxNs4300.aux_lem_14106 (ht : R.AuxNs4300 t) (hg : aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288) {P : aux_sym_360 k L}
    (hP : P.1 t ≤ 1) (aux_sym_6589 : P.ev t ∈ R.algHomComapDef_15) : ∃ Q, R.aux_sym_7087 t P Q := by
  have htA : R.aux_sym_269 t ∈ valuationSubalgebraDef aux_sym_1352 (R.aux_sym_269 t) := aux_iff_lem_1147.2 fun _ h => h
  have aux_sym_398 : ∀ f ∈ valuationSubalgebraDef k t, f ∈ R.W → f - algebraMap k L (P.ev f) ∈ valuationSubalgebraDef k t ∧
      f - algebraMap k L (P.ev f) ∈ R.W ∧
      R.aux_sym_269 (f - algebraMap k L (P.ev f)) = R.aux_sym_269 f - algebraMap aux_sym_1352 aux_sym_1288 (R.auxDef_8635 (P.ev f)) ∧
      R.valuationDef (algebraMap k L (P.ev (f - algebraMap k L (P.ev f)))) < 1 := by
    intro f hf h_step_44254
    have he := ht.aux_sym_911 hf h_step_44254 hP aux_sym_6589
    refine ⟨sub_mem hf (Subalgebra.algebraMap_mem _ _), sub_mem h_step_44254 he, by
      rw [aux_eq_lem_7224 h_step_44254 he, alg_hom_eq_lem_411], ?_⟩
    rw [P.aux_sym_4299 (a := 0) (by simpa using P.aux_lem_12156 (hf P hP))]
    simp
  let I : Ideal (valuationSubalgebraDef aux_sym_1352 (R.aux_sym_269 t)) :=
    { carrier := {b | ∃ f ∈ valuationSubalgebraDef k t, f ∈ R.W ∧ R.aux_sym_269 f = b ∧
        R.valuationDef (algebraMap k L (P.ev f)) < 1}
      add_mem' := by
        rintro a b ⟨f, hf, h_step_44254, aux_sym_8343, hfv⟩ ⟨g, hg', h_step_11129, hgb, h_step_13826⟩
        refine ⟨f + g, add_mem hf hg', add_mem h_step_44254 h_step_11129, by
          rw [aux_eq_lem_8275 h_step_44254 h_step_11129, aux_sym_8343, hgb, Subalgebra.coe_add], ?_⟩
        rw [P.aux_sym_3258 (hf P hP) (hg' P hP), map_add]
        exact R.valuationDef.map_add_lt hfv h_step_13826
      zero_mem' := ⟨0, zero_mem _, zero_mem _, by simp, by
        rw [P.aux_sym_4299 (a := 0) (by simp)]
        simp⟩
      smul_mem' := by
        rintro c b ⟨f, hf, h_step_44254, hfb, hfv⟩
        obtain ⟨g, hg', h_step_11129, aux_sym_8786⟩ := ht.aux_eq_lem_4499 hg c.2
        have aux_sym_1561 := ht.aux_sym_911 hg' h_step_11129 hP aux_sym_6589
        refine ⟨g * f, mul_mem hg' hf, mul_mem h_step_11129 h_step_44254, by
          rw [aux_eq_lem_5377 h_step_11129 h_step_44254, aux_sym_8786, hfb, smul_eq_mul, Subalgebra.coe_mul], ?_⟩
        rw [P.aux_sym_3137 (hg' P hP) (hf P hP), map_mul, map_mul]
        exact (mul_le_of_le_one_left' (aux_iff_lem_1694.1 aux_sym_1561)).trans_lt hfv }
  have h0 : I ≠ ⊥ := by
    refine (Submodule.ne_bot_iff I).2 ⟨⟨R.aux_sym_269 t - algebraMap aux_sym_1352 aux_sym_1288 (R.auxDef_8635 (P.ev t)),
      sub_mem htA (Subalgebra.algebraMap_mem _ _)⟩, ?_, fun e => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := aux_sym_398 t (aux_iff_lem_1147.2 fun _ h => h) ht.mem
      exact ⟨_, h1, h2, h3, h4⟩
    · have e' : R.aux_sym_269 t = algebraMap aux_sym_1352 aux_sym_1288 (R.auxDef_8635 (P.ev t)) :=
        sub_eq_zero.1 (congrArg Subtype.val e)
      exact ht.transcendental (e' ▸ isAlgebraic_algebraMap _)
  have h1 : I ≠ ⊤ := by
    refine (Ideal.ne_top_iff_one I).2 fun ⟨f, hf, h_step_44254, hf1, hfv⟩ => ?_
    have h_step_11129 : f - 1 ∈ R.W := sub_mem h_step_44254 (one_mem _)
    have h_step_13826 : R.valuationDef (f - 1) < 1 := by
      rw [← aux_iff_lem_54 h_step_11129, aux_eq_lem_7224 h_step_44254 (one_mem _), hf1]
      simp
    rcases eq_or_ne (f - 1) 0 with h | h
    · rw [sub_eq_zero.1 h, P.aux_sym_4299 (a := 1) (by simp), map_one, map_one] at hfv
      exact lt_irrefl _ hfv
    obtain ⟨c, hc⟩ := ht.aux_eq_lem_3014 h
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have h_step_37944 : c • (f - 1) ∈ R.W := aux_iff_lem_1694.2 hc.le
    have h_step_54585 : c • (f - 1) ∈ valuationSubalgebraDef k t := Subalgebra.smul_mem _ (sub_mem hf (one_mem _)) c
    have hce := ht.aux_sym_911 h_step_54585 h_step_37944 hP aux_sym_6589
    have h_step_53807 : R.valuationDef (algebraMap k L c⁻¹) = R.valuationDef (f - 1) := by
      rw [Algebra.smul_def, map_mul] at hc
      rw [map_inv₀, map_inv₀, eq_inv_of_mul_eq_one_right hc]
    have hf' : f = 1 + algebraMap k L c⁻¹ * (c • (f - 1)) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      ring
    have hPc : P.1 (algebraMap k L c⁻¹) ≤ 1 := (P.2.2 _ (inv_ne_zero hc0)).le
    rw [hf', P.aux_sym_3258 (by simp) ((map_mul _ _ _).trans_le (mul_le_one' hPc (h_step_54585 P hP))),
      P.aux_sym_3137 hPc (h_step_54585 P hP), P.aux_sym_4299 (f := (1 : L)) (a := 1) (by simp),
      P.aux_sym_4299 (f := algebraMap k L c⁻¹) (a := c⁻¹) (by simp), map_add, map_one,
      R.valuationDef.map_one_add_of_lt] at hfv
    · exact lt_irrefl _ hfv
    rw [map_mul, map_mul, h_step_53807]
    exact (mul_le_of_le_one_right' (aux_iff_lem_1694.1 hce)).trans_lt h_step_13826
  obtain ⟨Q, h_step_31429, h_step_38780⟩ := le_of_ideal_subalgebra_lem (valuationSubalgebraDef aux_sym_1352 (R.aux_sym_269 t)) I h0 h1
  refine ⟨Q, hP, aux_sym_6589, h_step_31429 _ htA, fun f hf h_step_44254 => Q.aux_sym_4299 ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := aux_sym_398 f hf h_step_44254
  exact h_step_38780 ⟨_, sub_mem (ht.aux_mem_lem_2701 hf) (Subalgebra.algebraMap_mem _ _)⟩
    ⟨_, h1, h2, h3, h4⟩

theorem AuxNs4300.aux_eq_lem_10420 (ht : R.AuxNs4300 t) (hg : aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288) {P : aux_sym_360 k L}
    {Q Q' : aux_sym_360 aux_sym_1352 aux_sym_1288} (h : R.aux_sym_7087 t P Q) (h' : R.aux_sym_7087 t P Q') : Q = Q' := by
  by_contra aux_sym_8036
  obtain ⟨m₀, hm⟩ := finset_ne_zero_lem_5 ht.transcendental h.fld_1151
  obtain ⟨b, hb, aux_sym_3389, h_step_53993, h_step_9004⟩ := hm m₀ le_rfl {Q'}
  have h_step_26598 : Q'.aux_sym_61 b = 0 := by
    rw [h_step_9004 Q' (Finset.mem_singleton_self _) (Ne.symm aux_sym_8036), Finsupp.smul_apply,
      aux_iff_lem_815.2 h'.fld_1151, smul_zero, neg_zero]
  have h_step_11398 : b ∈ valuationSubalgebraDef aux_sym_1352 (R.aux_sym_269 t) := fun Q'' h_step_16455 => (hb Q'').trans (by
    rw [Finsupp.smul_apply, aux_iff_lem_815.2 h_step_16455, smul_zero, WithZero.exp_zero])
  obtain ⟨f, hf, h_step_44254, rfl⟩ := ht.aux_eq_lem_4499 hg h_step_11398
  have h_step_17208 : Q.ev (R.aux_sym_269 f) = 0 :=
    (Q.aux_iff_lem_914 ((Q.aux_lem_29087 _).1 (by omega))).2 ((Q.aux_lem_281 aux_sym_3389).1 (by omega))
  have h_step_54612 : Q'.ev (R.aux_sym_269 f) ≠ 0 := fun e =>
    absurd ((Q'.aux_lem_281 aux_sym_3389).2 ((Q'.aux_iff_lem_914 ((Q'.aux_lem_29087 _).1 h_step_26598.ge)).1 e)) (by omega)
  exact h_step_54612 ((h'.fld_1178 f hf h_step_44254).trans ((h.fld_1178 f hf h_step_44254).symm.trans h_step_17208))

end AuxNs353

end aux_sym_5167.aux_sym_3096
