import Proofs.Polynomial.PolyMatrixDetEq66

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix Metric Polynomial aux_sym_6671.L
open aux_sym_6671.aux_sym_7836 (aux_sym_3395 aux_sym_10647)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701)
variable {D : AuxStruct54} {V : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ}

def aux_sym_3836 {n : ℕ} (G : aux_sym_5046 n ℤ[X]) (q : ℤ[X]) (s : ℂ) : aux_sym_5046 n ℂ := (aeval s q)⁻¹ • G.map (aeval s)
variable (V y) in
def aux_sym_4644 (N : ℝ) (M : aux_sym_5046 D.n ℂ) : Prop := ∃ (α : aux_sym_5046 D.n ℚ) (N' : ℕ), (N' : ℝ) ≤ N ∧ aux_sym_9324 D N' α ∧ aux_sym_9701 α = M ∧ ∀ x, x - y ∈ aux_sym_4713 V → aux_sym_4062 α *ᵥ x - y ∈ aux_sym_4713 V
section
variable {a : aux_sym_3583 D.n ℤ} {Y μ : ℕ} {G : aux_sym_5046 D.n ℤ[X]} {q : ℤ[X]} {T : ℝ} (h : AuxNs4721 D a Y G q μ) (hT : ((Y : ℝ) + 1) ^ 2 ≤ T)
include h hT
theorem complex_lem_81 {m : ℕ} (l : Fin m) : AuxStruct302 (4 * T)⁻¹ (2 * T) (fun z : Fin m → ℂ => aux_sym_3836 G q (z l)) 1
    fun w => (w l * μ) • ad D.L ℂ fun i => (a i : ℂ) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  have hG := fun i j => h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have lo := fun (z : Fin m → ℂ) (hz : z ∈ ball (0 : Fin m → ℂ) (4 * T)⁻¹) =>
    norm_aeval_le_of_complex_lem hq hT h.sz.2.1 ((norm_le_pi_norm z l).trans_lt (mem_ball_zero_iff.1 hz))
  have e : ∀ s i j, aux_sym_3836 G q s i j = (aeval s q)⁻¹ * aeval s (G i j) := fun _ _ _ => rfl
  have q0 : (q.coeff 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 ((coeff_zero_eq_eval_zero q).trans_ne h.sz.2.1)
  have o : ∀ i j, (((1 : aux_sym_5046 D.n ℤ) i j : ℤ) : ℂ) = (1 : aux_sym_5046 D.n ℂ) i j := fun i j => by simp [one_apply]
  have aux_sym_3336 : ∀ i j, ((G i j).coeff 0 : ℂ) = q.coeff 0 * (1 : aux_sym_5046 D.n ℂ) i j := fun i j => by
    rw [← o, ← Int.cast_mul]; exact congrArg _ (congrFun₂ h.aux_sym_3864.1 i j)
  have aux_sym_7167 : ∀ i j, ((G i j).coeff 1 : ℂ) = q.coeff 1 * (1 : aux_sym_5046 D.n ℂ) i j + μ * q.coeff 0 * (ad D.L ℤ a i j : ℂ) := fun i j => by
    rw [← o]; exact_mod_cast (congrFun₂ h.aux_sym_3864.2 i j : (G i j).coeff 1 = q.coeff 1 * (1 : aux_sym_5046 D.n ℤ) i j + μ * q.coeff 0 * ad D.L ℤ a i j)
  have aux_sym_8380 : 0 ≤ T := (sq_nonneg _).trans hT
  refine ⟨fun i j z hz => ?_, ⟨by positivity, fun z hz i j => ?_⟩, Matrix.ext fun i j => ?_, fun w i j => ?_⟩
  · have d : DifferentiableAt ℂ (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (z l) :=
      (((q.hasDerivAt_aeval (z l)).fun_inv (norm_pos_iff.1 (one_half_pos.trans_le (lo z hz).2))).fun_mul
        ((G i j).hasDerivAt_aeval (z l))).differentiableAt
    exact (DifferentiableAt.comp (f := fun z : Fin m → ℂ => z l) z d (differentiableAt_pi.1 differentiableAt_id l)).differentiableWithinAt
  · rw [e, norm_mul, norm_inv]
    exact mul_le_mul ((inv_anti₀ one_half_pos (lo z hz).2).trans_eq (by norm_num)) (aux_le_lem_2187 (hG i j) hT (lo z hz).1) (norm_nonneg _) zero_le_two
  · rw [e, Pi.zero_apply, aux_decl_275, aux_decl_275, aux_sym_3336, inv_mul_cancel_left₀ q0]
  have d : HasDerivAt (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (μ * (ad D.L ℤ a i j : ℂ)) 0 :=
    (((aux_decl_362 q).fun_inv ((aux_decl_275 q).trans_ne q0)).fun_mul (aux_decl_362 (G i j))).congr_deriv (by
      simp only [aux_decl_275, aux_sym_3336, aux_sym_7167]
      field_simp
      ring)
  refine (d.comp_of_eq 0 (hasDerivAt_mul_const (w l)) (zero_mul _).symm).congr_deriv ?_
  rw [aux_sym_10665.Y.aux_eq_lem_15097]
  show _ = w l * μ * (ad D.L ℤ a i j : ℂ)
  ring
theorem of_complex_norm_lem_36 (o : D.aux_sym_5787 V y) (ha : aux_sym_7755 a ∈ V) (ν : ℕ) {Q : ℕ} (aux_sym_9284 : 0 < Q) (hz : ‖(ν : ℂ) / Q‖ < (4 * T)⁻¹) :
    aux_sym_4644 V y ((Q ^ Y * T) ^ 2) (aux_sym_3836 G q (ν / Q)) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  obtain ⟨aux_sym_7014, lo⟩ := norm_aeval_le_of_complex_lem hq hT h.sz.2.1 hz
  have up := aux_le_lem_2187 hq hT aux_sym_7014
  have c : (ν : ℂ) / Q = (((ν : ℚ) / Q : ℚ) : ℂ) := by simp
  rw [c, ← aeval_eq_lem_110] at lo up
  have n0 : aeval ((ν : ℚ) / Q) q ≠ 0 := fun z => by rw [z, Rat.cast_zero, norm_zero] at lo; exact lo.not_gt one_half_pos
  obtain ⟨iso, ad, fx⟩ := h.aut _ n0
  obtain ⟨k, hk⟩ := aeval_of_poly_lem_17 hq.1 ν aux_sym_9284
  choose A hA using fun i j => aeval_of_poly_lem_17 (h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)).1 ν aux_sym_9284
  have aux_sym_5270 : k ≠ 0 := Int.cast_ne_zero.1 (hk.trans_ne (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 aux_sym_9284.ne')) n0))
  refine ⟨_, k.natAbs ^ 2, ?_, ⟨iso.2.2, ?_, pow_pos (Int.natAbs_pos.2 aux_sym_5270) 2, of fun i j => k * A i j, Matrix.ext fun i j => ?_⟩,
    Matrix.ext fun i j => ?_, fun x hx => aux_decl_445 o ha ad fx hx⟩
  · rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← Rat.cast_intCast, hk, Rat.cast_mul, norm_mul, Rat.cast_pow, norm_pow,
      Rat.cast_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left up (by positivity)
  · refine ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2 ?_))).ne_zero
    exact (Fintype.card_fin _).trans (iso.1.symm.trans (rank_eq_finrank_span_cols _))
  · show ((k * A i j : ℤ) : ℚ) = ((k.natAbs ^ 2 : ℕ) : ℚ) * ((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j))
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_mul, hA, hk]
    field_simp
  · show (((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j) : ℚ) : ℂ) = _
    rw [Rat.cast_mul, Rat.cast_inv, aeval_eq_lem_110, aeval_eq_lem_110, ← c]
    rfl
end
theorem aux_decl_611 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {δ K : ℝ} {F A : ι → E → aux_sym_5046 D.n ℂ} (h : ∀ l, AuxStruct302 δ K (F l) 1 (A l))
    (s : Finset ι) : ∃ H, AuxStruct302 δ ((D.n * K) ^ s.card) H 1 (fun w => ∑ l ∈ s, A l w) ∧
      ∀ z N, (∀ l, aux_sym_4644 V y N (F l z)) → aux_sym_4644 V y (N ^ s.card) (H z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, .const (by simp) fun i j => by rw [one_apply]; split_ifs <;> simp, fun _ _ _ => ⟨1, 1, by simp,
      ⟨⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y hy => ?_⟩, det_one.trans_ne one_ne_zero, one_pos, 1, ?_⟩,
        Matrix.map_one _ Rat.cast_zero Rat.cast_one, fun x hx => by rwa [aux_eq_lem_4667, one_mulVec]⟩⟩
    · show aux_sym_4062 1 *ᵥ y ∈ D.X
      rwa [aux_eq_lem_4667, one_mulVec]
    · rw [Nat.cast_one, one_smul]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  | insert l s n ih =>
    obtain ⟨H, a, b⟩ := ih
    refine ⟨fun z => F l z * H z, ?_, fun z N r => ?_⟩
    · simpa only [mul_one, one_mul, Finset.sum_insert n, Finset.card_insert_of_notMem n, pow_succ'] using (h l).mul a
    obtain ⟨α, N₁, a1, a2, a3, aux_sym_6438⟩ := r l
    obtain ⟨β, N₂, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := b z N r
    refine ⟨α * β, N₁ * N₂, ?_, a2.mul aux_sym_6691, by rw [aux_eq_lem_11993, a3, aux_sym_5404], fun x hx => by rw [aux_eq_lem_15563, ← mulVec_mulVec]; exact aux_sym_6438 _ (aux_sym_9087 x hx)⟩
    rw [Finset.card_insert_of_notMem n, pow_succ', Nat.cast_mul]
    exact mul_le_mul a1 aux_sym_8407 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans a1)

end aux_sym_6671.aux_sym_2639.aux_sym_4937
