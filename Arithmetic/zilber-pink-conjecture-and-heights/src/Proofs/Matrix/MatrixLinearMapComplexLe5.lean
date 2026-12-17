import Proofs.Matrix.MatrixComplexFilter16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_4567
open Matrix Complex Filter Topology Metric aux_sym_6671.L
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156)
open aux_sym_6671.H
variable {D : AuxStruct54}

theorem aux_sym_719 {c : D.AuxNs3719} (h : AuxNs427 c) {ε : ℝ} (ε0 : 0 < ε) : ∃ (α : aux_sym_5046 D.n ℚ) (B : ℝ), D.AuxNs199 D α ∧
    ∀ y ∈ c.set, ‖aux_sym_192 D α y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨π, p1, -, aux_sym_838, aux_sym_2364⟩ := h
  obtain ⟨B, hB⟩ := c.aux_sym_2926
  obtain ⟨s, s0, s1⟩ := exists_rat_btwn (lt_min ε0 one_pos)
  have s2 : 0 < s := by exact_mod_cast s0
  have iso := aux_sym_2364 s⁻¹ (inv_pos.2 s2)
  have k : (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) * π 4 = (s * s) • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, aux_sym_838, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, aux_sym_838, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.inv_zpow', neg_neg, _root_.zpow_two]
  generalize (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) = α at iso k
  have aux_sym_5336 : ∀ j, aux_sym_4062 α *ᵥ (fun i => (c.N j i : ℝ)) = (s * s : ℝ) • fun i => (c.N j i : ℝ) := fun j => by
    have e : (fun i => (c.N j i : ℝ)) = aux_sym_8218 (aux_sym_7755 (c.N j)) := funext fun i => (Rat.cast_intCast _).symm
    have e2 : α *ᵥ aux_sym_7755 (c.N j) = (s * s) • aux_sym_7755 (c.N j) := by
      rw [← p1 j, mulVec_mulVec, k, smul_mulVec]
    rw [e, eq_of_matrix_lem_481, e2]
    exact funext fun i => by simp [aux_sym_8218]
  obtain ⟨T, hT⟩ : ∃ T : aux_sym_3583 D.n ℝ →L[ℝ] aux_sym_3583 D.n ℝ, ∀ v, T v = aux_sym_4062 α *ᵥ v := ⟨LinearMap.toContinuousLinearMap (aux_sym_4062 α).mulVecLin, fun _ => rfl⟩
  refine ⟨α, ‖T‖ * B + ε * B, iso, fun y ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have b := hB t t0 x hx y ht
  have aux_sym_5555 : T (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = (s * s : ℝ) • ∑ j, (t j / 2) • fun i => (c.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hT, aux_sym_5336, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = S at b aux_sym_5555
  have e1 : aux_sym_192 D α y = T (y + S) - (s * s : ℝ) • S := by rw [map_add, aux_sym_5555, add_sub_cancel_right, hT]; rfl
  have e2 : ‖S‖ ≤ B + ‖y‖ := by
    have := norm_sub_le (y + S) y
    rw [add_sub_cancel_left] at this
    linarith
  have aux_sym_7858 : (s * s : ℝ) ≤ ε := (mul_le_of_le_one_left s0.le (lt_min_iff.1 s1).2.le).trans (lt_min_iff.1 s1).1.le
  have aux_sym_755 := mul_le_mul aux_sym_7858 e2 (norm_nonneg _) ε0.le
  have aux_sym_6595 := norm_sub_le (T (y + S)) ((s * s : ℝ) • S)
  rw [norm_smul, Real.norm_of_nonneg (mul_self_nonneg _)] at aux_sym_6595
  rw [e1]
  linarith [T.le_opNorm_of_le b]
theorem aux_eq_lem_9447 (γ : aux_sym_5527 D.n) : aux_sym_4062 (aux_sym_5088 γ) = aux_sym_7426 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_7574 (α : aux_sym_5046 D.n ℚ) (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_192 D (α * aux_sym_5088 γ) y = aux_sym_192 D α (aux_sym_47 γ y) := by
  show aux_sym_4062 (α * aux_sym_5088 γ) *ᵥ y = aux_sym_4062 α *ᵥ aux_sym_7426 ℝ γ *ᵥ y
  rw [aux_eq_lem_15563, aux_eq_lem_9447, mulVec_mulVec]
theorem aux_lem_28067 {q : ℕ} {α : aux_sym_5046 D.n ℚ} (h : aux_sym_8996 D q α) {γ : aux_sym_5527 D.n} (g : auxDef_4889 D.L D.y₀ γ) : aux_sym_8996 D q (α * aux_sym_5088 γ) := by
  refine ⟨⟨(rank_mul_eq_left_of_isUnit_det _ α (isUnit_det_of_right_inverse (aux_eq_lem_10532 (R := ℚ) γ).1)).trans h.1.1, rfl,
    aux_sym_10576.mul h.1.2.2.1 (aux_eq_lem_13218 g), fun y hy => ?_⟩, fun i j => ?_⟩
  · show aux_sym_192 D (α * aux_sym_5088 γ) y ∈ D.X
    rw [aux_eq_lem_7574]
    exact h.1.2.2.2 _ (aux_sym_298.aux_sym_9507.aux_sym_9938 g hy)
  rw [mul_apply]
  refine Finset.sum_induction _ (fun x : ℚ => x.den ∣ q) (fun a b ha hb => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb))
    (one_dvd q) fun k _ => (Rat.mul_den_dvd _ _).trans ?_
  rw [show (aux_sym_5088 γ k j).den = 1 from Rat.den_intCast _, mul_one]
  exact h.2 i k

end aux_sym_6671.Z.aux_sym_4567
