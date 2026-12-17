import Proofs.Matrix.MatrixRingHomComplexDefs3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9159
open Matrix Complex Finset aux_sym_6671.L
open aux_sym_10278 (aux_sym_8639 aux_decl_452 aux_sym_7793 aux_sym_8323 AuxNs1720 AuxNs3008)
open aux_sym_10665 (aux_sym_6806)
open NormedSpace (exp)
section
variable {n : ℕ} {L : MatrixSumStruct n} {y b : aux_sym_3583 n ℝ} {N : Seminorm ℝ (aux_sym_3583 n ℝ)}
end
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ}
theorem aux_lem_19121 (aux_sym_3546 : aux_sym_8323) : AuxNs3008 := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := aux_sym_10951 hx hy (c := 8 * n + 4) (by omega)
  have h := aux_sym_10142 hy
  obtain ⟨N, m⟩ := aux_exists_lem_70 h
  obtain ⟨N', m'⟩ := aux_exists_lem_70 (aux_sym_10142 hx)
  have e : ∀ v, aux_sym_8639 D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, aux_sym_8639 D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.aux_sym_158 x v).trans ?_, fun T p aux_sym_8380 => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [aux_decl_452, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((aux_sym_3546 D y hy).2.2.1 x hx).2.2.1, aux_decl_452, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t aux_sym_8380, mul_nonneg n0 aux_sym_8380]
  · obtain ⟨b, k, rfl⟩ := aux_sym_2719 hx hy
    obtain ⟨A, B⟩ := m.aux_sym_2926 h k
    rw [aux_eq_lem_4620 h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), aux_decl_452, e]
    refine (m.aux_sym_6817 h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.aux_sym_1028 v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩
theorem aux_lem_16424 : aux_sym_10278.AuxNs505 := fun _ => ⟨400, by norm_num, fun D _ x hx v aux_sym_6589 => by
  have h := aux_sym_10142 hx
  obtain ⟨N, m⟩ := aux_exists_lem_70 h
  have e : ∀ v, aux_decl_452 D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have aux_sym_5940 := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := aux_le_lem_7644 (by rw [e] at aux_sym_6589; push_cast at aux_sym_6589; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := aux_sym_10951 hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ aux_sym_9137 D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [aux_sym_1750, aux_eq_lem_13542, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, aux_sym_2778⟩, aux_sym_6281⟩ := (aux_sym_1588 (aux_lem_13689 h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v)})
    ((aux_lem_2630 D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := aux_sym_10142 hy
  have y2 := H y hy aux_sym_2778
  have h_step_28263 : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) = 0 := AuxNs406.aux_sym_1002 (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← aux_sym_8511]
      refine (congrArg (fun z => -(z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => aux_sym_6281 ⟨exp_mem_lem_9 _ hy, o⟩) aux_sym_2778.trans
    rwa [mul_one, mul_zero, add_zero, aux_eq_lem_10312, neg_dotProduct, neg_neg, aux_eq_lem_8861, neg_eq_zero, dotProduct_comm] at this)
  have aux_sym_9215 : ad D.L ℝ v *ᵥ y = 0 := by rw [aux_eq_lem_10312, h_step_28263, neg_zero]
  obtain ⟨N', m'⟩ := aux_exists_lem_70 h'
  have h_step_20990 : N' (y - v) ≤ 1 / 2 := aux_le_lem_7644 (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.aux_sym_158 y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have h_step_31393 : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.aux_sym_1028 (y - v) (ad D.L ℝ y *ᵥ w)
    rw [aux_sym_6328, sub_mulVec, aux_sym_211 v, aux_sym_9215, z, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero, sub_zero, aux_eq_lem_10312, map_neg_eq_map,
      (m'.pp _ (aux_lem_13238 h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ aux_sym_9215⟩, h_step_31393⟩
  obtain ⟨b, k, rfl⟩ := aux_sym_2719 hz hy
  have t : aux_sym_2332 D.L y *ᵥ (aux_sym_4184 D.L y b - y) = aux_sym_4184 D.L y b - y := by
    rw [mulVec_sub, aux_eq_lem_13542, aux_sym_2332, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h_step_31393 _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (aux_sym_2332 D.L y *ᵥ ·) (aux_eq_lem_13299 k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (aux_lem_19859 h'.1).aux_sym_1028, t, show aux_sym_2332 D.L y *ᵥ b = -b from k.1, aux_eq_lem_13542, aux_eq_lem_14178,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • aux_eq_lem_13299 k⟩
end aux_sym_6671.aux_sym_9159
