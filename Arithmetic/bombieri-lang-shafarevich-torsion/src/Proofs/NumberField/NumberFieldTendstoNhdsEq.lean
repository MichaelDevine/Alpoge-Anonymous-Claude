import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs8
import Proofs.NumberField.NumberFieldMvpolyMatrixLe16
set_option autoImplicit false

namespace AuxNs5267.S
open Filter
variable {K : Type} [Field K] [NumberField K] {N e : ℕ} (f : AuxNs6818.AuxNs1847 K N e)

theorem conv (e2 : 2 ≤ e) (x : Fin (N + 1) → K) : Tendsto (fun n => Height.logHeight (f.aux_sym_47^[n] x) / (e : ℝ) ^ n) atTop (nhds (f.aux_decl_273 x)) := by
  obtain ⟨C, h⟩ := AuxNs.eval_le_of_mvpoly_aeval_lem f.F e f.hom f.aux_sym_5360
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  refine (cauchySeq_of_le_geometric_two (C := 2 * C) fun n => ?_).tendsto_limUnder
  rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', ← mul_div_mul_left (Height.logHeight (f.aux_sym_47^[n] x)) _ (by linarith : (e : ℝ) ≠ 0),
    ← pow_succ', ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < e ^ (n + 1)), mul_div_cancel_left₀ _ two_ne_zero]
  exact div_le_div₀ ((abs_nonneg _).trans (h 0)) (h _) (by positivity) ((pow_le_pow_left₀ zero_le_two e1 n).trans
    (pow_le_pow_right₀ (by linarith) n.le_succ))
theorem aux_eq_lem_2147 (e2 : 2 ≤ e) (x : Fin (N + 1) → K) (m : ℕ) : f.aux_decl_273 (f.aux_sym_47^[m] x) = e ^ m * f.aux_decl_273 x := by
  refine tendsto_nhds_unique (conv f e2 _) ((((tendsto_add_atTop_iff_nat m).2 (conv f e2 x)).const_mul _).congr fun n => ?_)
  have : (e : ℝ) ≠ 0 := by positivity
  rw [Function.iterate_add_apply, pow_add]
  field_simp
theorem aux_eq_lem_1517 (x : Fin (N + 1) → K) {c : K} (h : c ≠ 0) : f.aux_decl_273 (c • x) = f.aux_decl_273 x := by
  have : ∀ n, f.aux_sym_47^[n] (c • x) = c ^ e ^ n • f.aux_sym_47^[n] x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', pow_succ, pow_mul]; exact f.aux_decl_92.aux_eq_lem_12521 _ _
  simp only [AuxNs6818.AuxNs1847.aux_decl_273, this, Height.logHeight_smul_eq_logHeight _ (pow_ne_zero _ h)]
omit [NumberField K] in
theorem aux_ne_zero_lem_910 {x : Fin (N + 1) → K} (h : x ≠ 0) (n : ℕ) : f.aux_sym_47^[n] x ≠ 0 :=
  n.rec h fun n a => Function.iterate_succ_apply' f.aux_sym_47 n x ▸ f.aux_decl_92.aux_ne_zero_lem_1096 a

theorem aux_lem_17576 : auxDef_2876 := fun h N δ d d2 => (h N δ d d2).elim fun B h =>
  ⟨((B + 1) * δ ^ B)⁻¹, by positivity, fun K _ _ f k x x0 aux_sym_10535 => not_lt.1 fun l => by
    have d1 : (1 : ℝ) ≤ δ := Nat.one_le_cast.2 (by omega)
    have i : Function.Injective fun j : Fin (B + 1) => Projectivization.mk K _ (aux_ne_zero_lem_910 f x0 j) :=
      Function.Injective.of_lt_imp_ne fun a b r e => ((Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e.symm).elim fun c e => aux_sym_10535 ⟨a, b, c, r, e.symm⟩
    have := (i.encard_range.ge.trans (Set.encard_le_encard (Set.range_subset_iff.2 fun j => ?_))).trans (h K f k)
    · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
      omega
    obtain ⟨c, e⟩ := Projectivization.exists_smul_eq_mk_rep K _ (aux_ne_zero_lem_910 f x0 j)
    rw [Set.mem_setOf_eq, ← e, Units.smul_def, aux_eq_lem_1517 f _ c.ne_zero, aux_eq_lem_2147 f d2, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left l.le (by positivity)).trans (mul_inv_le_one_of_le₀ ?_ (by positivity))
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ d1 j.is_le) (by positivity) (by positivity)⟩

end AuxNs5267.S
