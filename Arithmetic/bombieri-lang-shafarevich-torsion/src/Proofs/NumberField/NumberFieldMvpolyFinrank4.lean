import Proofs.Galois.GaloisIntermediateFieldNumberField18
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.B aux_sym_7646.C aux_sym_7646.K.AuxStruct27

namespace aux_sym_7646.L

theorem aux_lem_1059 : AuxStruct259 → finrankIdealDef → finsetDef_24 → F.AuxNs5742 → G.auxDef_9492 → G.auxDef_12549 → G.auxDef_4669 → G.AuxNs1492 →
    GeneralCaseInternal.AuxNs1889 := by
  rintro o ⟨f, hf, sz⟩ ⟨g, hg, aux_sym_1771⟩ aux_sym_2268 am aux_sym_6786 ge aux_sym_8905
  refine ⟨fun σ => f σ + g σ, ((o.fld_1204 _ _).2 hf hg).1, ?_⟩
  rintro N n d K _ _ S _ rfl
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have c0 : 0 ≤ aux_sym_4033.AuxNs954.aux_decl_449 S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ =>
    Real.log_natCast_nonneg _)) ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have up : ∀ c ≤ f (N + d) + g (N + d), (2 * finrank ℚ K : ℝ) ^ c * aux_sym_4033.AuxNs954.aux_decl_449 S ≤
      ((2 * finrank ℚ K) ^ (f (N + d) + g (N + d)) : ℕ) * aux_sym_4033.AuxNs954.aux_decl_449 S := fun c l =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right r1 l) c0
  have aux_sym_1573 : ∀ I : Ideal (aux_sym_123 N K), FieldCaseInternal.IsGeneralInternal n d I → FieldCaseInternal.GoodOutsideInternal n S I → BirationalCaseInternal.AuxNs168 n d S I :=
    fun I i h => ⟨i.1, i.2.1, i.2.2, aux_sym_2268 N n d K S I i.1 i.2.1 h⟩
  obtain ⟨T, c, h⟩ := aux_sym_1771 _ N n d K S le_rfl
  have c' := c.trans (Real.exp_le_exp.2 (up _ (Nat.le_add_left _ _)))
  obtain ⟨gen, iso⟩ := G.aux_lem_12688 am aux_sym_6786 ge (N := N) (n := n) (d := d) (K := K)
  obtain ⟨T', l, h'⟩ := aux_sym_8905 N K {I | GeneralTypeCaseInternal.auxDef_12003 n d I ∧ FieldCaseInternal.GoodOutsideInternal n S I} T fun I k => h I (aux_sym_1573 I (gen I k.1) k.2)
  refine ⟨fun I i k => AuxNs138.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (up _ (Nat.le_add_right _ _))
    (sz _ N n d K S le_rfl I (aux_sym_1573 I i k)), ⟨T, c', fun I i k => h I (aux_sym_1573 I i k)⟩, T', (Nat.cast_le.2 l).trans c', fun I a b => ?_⟩
  obtain ⟨J, m, k, R, _, _, x, x', e, e'⟩ := h' I ⟨a, b⟩
  exact ⟨J, m, R, _, _, x, x', e, e', iso I J R x x' a k.1 e e'⟩

end aux_sym_7646.L
