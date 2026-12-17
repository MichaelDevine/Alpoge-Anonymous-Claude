import Proofs.Matrix.MatrixTraceSubmodule19
import Proofs.MvPolynomial.MvpolyPolyMatrix214
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs2770
open Matrix Filter Topology aux_sym_6671.L NormedSpace
theorem aux_lem_20918 (e : nhdsNormExpDef) : matrixNhdsIUnionDef := aux_decl_65 fun D y m =>
  closure_mono (Set.image_mono fun _ m => (Exists.choose_spec m).2.1) (((e D).1 y m).2.2 _)
theorem aux_sym_10587 {n : ℕ} {Q T : aux_sym_5046 n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) (v : aux_sym_3583 n ℝ) :
    (T *ᵥ v) ⬝ᵥ Q *ᵥ T *ᵥ v ≤ (T * T).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨P, P', d, e, rfl, rfl⟩ := aux_lem_15494 h s
  have e' := mul_eq_one_comm.1 e
  have k : ∀ w, w ⬝ᵥ (P'ᵀ * P') *ᵥ w = (P' *ᵥ w) ⬝ᵥ P' *ᵥ w := fun w => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [k, k, mulVec_mulVec, ← mul_assoc, ← mul_assoc, e', one_mul, ← mulVec_mulVec, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, e', one_mul, mul_assoc _ P', e', mul_one, diagonal_mul_diagonal, trace_diagonal,
    dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => d i * d i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)) (mul_self_nonneg _)
theorem aux_lem_21429 (cn : aux_sym_10665.auxDef_10560) : matrixCompactNormDef := fun D c h ρ => by
  have h0 := aux_sym_10142 h
  refine ⟨fun x m => ⟨m.1, mem_of_superset (inter_mem_nhdsWithin _ (((continuous_lem_73 c).tendsto x).eventually_lt_const
    ((aux_lem_2143 h).1 m).2)) fun _ i => (aux_lem_2143 h).2 i⟩, fun l => ⟨(aux_lem_2143 h).2 ⟨h, (aux_eq_lem_15267 h0).trans_lt l⟩, aux_lem_8929 h l⟩,
    fun g r => ?_,
    fun ρ' l => ⟨_, compact_le_lem_5 h ρ, fun _ m => ⟨m.1, ((aux_lem_2143 h).1 m).2.le⟩, fun _ m => (aux_lem_2143 h).2 ⟨m.1, m.2.trans_lt l⟩⟩,
    fun y hy => by rw [aux_lem_2143 h, aux_lem_2143 hy, aux_eq_lem_1033, and_iff_right h, and_iff_right hy], ?_⟩
  · have u := mul_nonsing_inv _ r.1.1
    have k : ∀ w, aux_sym_7581 D.L (g *ᵥ c) (g *ᵥ w) = aux_sym_7581 D.L c w := fun w => by
      rw [aux_sym_7581, aux_sym_10576.aux_sym_2332 r.1.2 u, aux_sym_10576.aux_sym_2332 r.1.2 u, mul_assoc, ← mul_assoc g⁻¹, ← mul_assoc g⁻¹, mul_eq_one_comm.1 u,
        one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, aux_sym_7581]
    refine Set.ext fun y => ⟨?_, fun m => ?_⟩
    · rintro ⟨w, m, rfl⟩
      exact (aux_lem_2143 (r.2 c h)).2 ⟨r.2 w m.1, k w ▸ ((aux_lem_2143 h).1 m).2⟩
    · have e : g *ᵥ g⁻¹ *ᵥ y = y := by rw [mulVec_mulVec, u, one_mulVec]
      exact ⟨_, (aux_lem_2143 h).2 ⟨((cn D).2.1 g r).1.2 y m.1, by rw [← k, e]; exact ((aux_lem_2143 (r.2 c h)).1 m).2⟩, e⟩
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : aux_sym_3583 D.n ℝ) 1).image
    (continuous_const.mul ((N.MatrixComplexNs6.aux_decl_296 D).pow 2)).matrix_trace (f := fun y => (aux_sym_2332 D.L c * ad D.L ℝ y ^ 2).trace)).bddAbove
  obtain ⟨a, a0, ha⟩ := N.MatrixComplexNs6.aux_sym_6532 D {c} (Set.singleton_subset_iff.2 h) isCompact_singleton
  obtain ⟨C, c1, c2, aux_sym_10146⟩ : ∃ C, |(aux_sym_2332 D.L c).trace| + 2 * B < C ∧ c ⬝ᵥ aux_sym_9137 D.L c *ᵥ c / a ≤ C ∧ 1 ≤ C :=
    ((eventually_gt_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  refine ⟨C, fun y hy => ⟨(aux_lem_2143 h).2 ⟨hy, ?_⟩, fun t m => ?_⟩⟩
  · have s1 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have s0 := zero_lt_one.trans_le s1
    have := hB ⟨(1 + ‖y‖)⁻¹ • y, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_le_iff₀ s0]
      linarith), rfl⟩
    beta_reduce at this
    rw [aux_sym_8511, smul_pow, mul_smul_comm, trace_smul, smul_eq_mul, inv_pow, inv_mul_le_iff₀ (pow_pos s0 2)] at this
    rw [aux_sym_7581, show aux_sym_2332 D.L y = 1 + (2 : ℝ) • ad D.L ℝ y ^ 2 from rfl, mul_add, mul_one, mul_smul_comm, trace_add, trace_smul,
      smul_eq_mul]
    linarith [mul_lt_mul_of_pos_right c1 (pow_pos s0 2), le_abs_self (aux_sym_2332 D.L c).trace,
      le_mul_of_one_le_right (abs_nonneg (aux_sym_2332 D.L c).trace) (one_le_pow₀ (n := 2) s1)]
  obtain ⟨Y, p, rfl⟩ := aux_sym_5331 h hy
  have l1 := ((aux_lem_2143 h).1 m).2
  have aux_sym_1247 := ((le_add_of_nonneg_right ((aux_lem_13689 h0).posSemidef.dotProduct_mulVec_nonneg Y)).trans (low h0 p)).trans l1.le
  have aux_sym_2187 : a * ‖aux_decl_218 D.L c Y‖ ^ 2 ≤ aux_sym_7581 D.L c (aux_decl_218 D.L c Y) * c ⬝ᵥ aux_sym_9137 D.L c *ᵥ c := by
    obtain ⟨d⟩ := aux_nonempty_lem_25 (aux_lem_13689 h0) (p.sym h0)
    refine (ha c rfl _).trans ((aux_sym_10587 (aux_lem_13689 h0) (by rw [(aux_eq_lem_10596 d).1, d.sym]) c).trans_eq (congrArg (· * _) ?_))
    rw [aux_eq_lem_1033, aux_sym_7581, aux_decl_218, (p.ex h0).1.aux_sym_2332 (aux_eq_lem_7269 _), mul_assoc (exp _), ← (p.ex h0).2.1, ← mul_assoc, mul_assoc,
      aux_eq_lem_5418 h0.1, mul_one]
  have t0 := (Nat.cast_nonneg _).trans aux_sym_1247
  have C0 := zero_le_one.trans aux_sym_10146
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg C0 t0)).2 fun i => (norm_le_pi_norm _ i).trans
    (abs_le_of_sq_le_sq' (le_trans (le_of_mul_le_mul_left (aux_sym_2187.trans ?_) a0) (le_self_pow₀
      (one_le_mul_of_one_le_of_one_le aux_sym_10146 ((Nat.one_le_cast.2 i.pos).trans aux_sym_1247)) two_ne_zero)) (mul_nonneg C0 t0)).2
  exact (mul_le_mul l1.le ((div_le_iff₀' a0).1 c2) ((aux_lem_13689 h0).posSemidef.dotProduct_mulVec_nonneg c) t0).trans_eq (by ring)
end aux_sym_6671.aux_sym_2962.AuxNs2770
