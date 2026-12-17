import Proofs.Padic.PadicMatrixDetEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.aux_sym_2902
variable {n m : ℕ} {L : MatrixSumStruct n}

section
variable {K : Type} [Field K] {T : Finset ℤ} {P : ℤ → aux_sym_5046 n K} (h : AuxNs3239 L T P)
include h
theorem AuxNs3239.aux_decl_110 (k : ℤ) : P k * P k = P k := by
  by_cases u : k ∈ T
  · conv_rhs => rw [← mul_one (P k), ← h.sum, Finset.mul_sum, Finset.sum_eq_single_of_mem k u fun l _ o => h.aux_sym_4253 k l o.symm]
  · rw [h.off k u, mul_zero]
theorem AuxNs3239.left (c : ℤ → K) (k : ℤ) : P k * ∑ l ∈ T, c l • P l = c k • P k ∧ (∑ l ∈ T, c l • P l) * P k = c k • P k := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single k (fun l _ o => by rw [mul_smul_comm, h.aux_sym_4253 k l o.symm, smul_zero])
    fun u => by rw [h.off k u, zero_mul], Finset.sum_eq_single k (fun l _ o => by rw [smul_mul_assoc, h.aux_sym_4253 l k o, smul_zero])
    fun u => by rw [h.off k u, mul_zero], mul_smul_comm, smul_mul_assoc, h.aux_decl_110]
  exact ⟨rfl, rfl⟩
theorem AuxNs3239.ext {A B : aux_sym_5046 n K} (e : ∀ k l, P k * A * P l = P k * B * P l) : A = B := by
  rw [← mul_one A, ← one_mul A, ← mul_one B, ← one_mul B, ← h.sum]
  simp only [Finset.mul_sum, Finset.sum_mul, e]
theorem AuxNs3239.aux_sym_1524 {t : K} (t0 : t ≠ 0) : (∑ l ∈ T, t ^ l • P l) * ∑ l ∈ T, t ^ (-l) • P l = 1 ∧ aux_sym_10576 L (∑ l ∈ T, t ^ l • P l) := by
  refine ⟨?_, fun x => h.ext fun k l => ?_⟩
  · rw [Finset.sum_mul, ← h.sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_mul_assoc, (h.left _ k).1, smul_smul, ← zpow_add₀ t0, add_neg_cancel, zpow_zero, one_smul]
  · rw [← mul_assoc, (h.left _ k).1, mul_assoc (P k), mul_assoc (ad L K _), (h.left _ l).2]
    conv_lhs => rw [← one_mulVec x, ← h.sum]
    simp only [sum_mulVec, smul_mulVec, aux_eq_lem_15803, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul, ← mul_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases o : k = j + l
    · rw [o, zpow_add₀ t0, mul_comm (t ^ j)]
    · rw [← aux_eq_lem_15803, h.aux_sym_1028 j l k x o, smul_zero, smul_zero]
theorem AuxNs3239.aux_sym_4638 {H : Set (aux_sym_5046 n K)} : (∀ g ∈ H, aux_sym_6440 P g) ↔ ∀ k, AuxNs99 H (⨅ l < k, LinearMap.ker (P l).mulVecLin) := by
  simp only [AuxNs99, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun f k g u w a l b => ?_, fun f g u k l b => ext_iff_mulVec.2 fun x => ?_⟩
  · rw [← one_mulVec w, ← h.sum, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_eq_zero fun j _ => (lt_or_ge j k).elim (fun o => by rw [a j o, mulVec_zero, mulVec_zero]) fun o => ?_
    rw [mulVec_mulVec, mulVec_mulVec, f g u j l (b.trans_le o), zero_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact f k g u _ (fun j o => by rw [mulVec_mulVec, h.aux_sym_4253 j k o.ne, zero_mulVec]) l b
end

theorem aux_sym_9246 : auxDef_8478 := fun S aux_sym_2926 D ℓ p y m s T P h f x w k aux_sym_5270 => by
  obtain ⟨c, hc⟩ := ((eventually_all_finset (insert k T)).2 fun l _ => aux_lem_21506 (P l)).exists
  obtain ⟨B, b⟩ := aux_sym_2926 D ℓ y m s (c + c)
  obtain ⟨r, A, -, aux_sym_6612, j, -⟩ := aux_lt_lem_566 x x
  have aux_sym_7933 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 p.out.ne_zero
  have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
    simpa [aux_sym_7755] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
  refine (smul_eq_zero.1 ((mulVec_smul _ _ _).symm.trans ?_)).resolve_left (Nat.cast_ne_zero.2 aux_sym_6612.ne' : (r : ℚ_[ℓ]) ≠ 0)
  rw [z]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (by simpa using (aux_sym_3431 (ℓ := ℓ)).mul_const ((ℓ : ℝ) ^ (c : ℤ) * B)) fun t : ℕ => ?_)
  obtain ⟨a1, a2⟩ := h.aux_sym_1524 (zpow_ne_zero (t : ℤ) aux_sym_7933)
  have := ((hc k (Finset.mem_insert_self _ _)).aux_sym_317 _).trans (mul_le_mul_of_nonneg_left (b _ ⟨IsUnit.of_mul_eq_one _ a1, a2⟩ (fun g u d => by
    rw [inv_eq_right_inv a1, ← add_sub_cancel 1 g, mul_add, add_mul, mul_one, a1, Finset.mul_sum, Finset.sum_mul]
    refine aux_sym_4569.add (aux_eq_lem_7853 (ℓ := ℓ) ▸ aux_lem_28093 1) (aux_sym_4569.aux_sym_39 fun i aux_sym_7635 => ?_)
    rw [Finset.sum_mul]
    refine aux_sym_4569.aux_sym_39 fun l l1 => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ aux_sym_7933]
    rcases lt_or_ge l i with o | o
    · rw [mul_sub, sub_mul, f g u i l o, mul_one, h.aux_sym_4253 l i o.ne, sub_zero, smul_zero]
      exact fun _ _ => norm_zero.trans_le (by positivity)
    · refine ((((hc l (Finset.mem_insert_of_mem l1)).mul d).mul (hc i (Finset.mem_insert_of_mem aux_sym_7635))).smul _).mono ?_
      have := mul_nonneg (Int.natCast_nonneg t) (sub_nonneg.2 o)
      push_cast
      linarith) A (j ▸ Submodule.smul_mem _ _ w)) (by positivity))
  rw [mulVec_mulVec, (h.left _ k).1, smul_mulVec, norm_smul, ← _root_.zpow_mul, Padic.norm_p_zpow, neg_neg] at this
  rw [le_inv_mul_iff₀ (pow_pos (one_pos.trans aux_decl_269) t), ← zpow_natCast, ← zpow_natCast]
  exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ aux_decl_269.le (by nlinarith [Int.natCast_nonneg t])) (norm_nonneg _)).trans this
theorem aux_decl_77 : auxDef_5666 := fun aux_sym_638 aux_sym_10597 aux_sym_4713 aux_sym_2756 S aux_sym_8744 p0 D ℓ _ y m j e s T P h f => by
  classical
  obtain ⟨F, θ, f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩ := aux_sym_638 ℓ j e (insert 0 ((T ×ˢ Finset.univ).image fun q : _ × _ × _ => P q.1 q.2.1 q.2.2))
  obtain ⟨D₁, ι, Ω, b⟩ := aux_sym_10597 D F f1 (aux_sym_9157.natDegree_pos.trans_le Polynomial.natDegree_map_le) f2
  obtain ⟨P₁, h1, h2, h3⟩ := aux_sym_4713 ℓ j D D₁ F ι Ω θ T P b aux_sym_2616 aux_sym_9157 h fun k x z => aux_sym_3991 _ (by
    by_cases u : k ∈ T
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mk_mem_product u (Finset.mem_univ (x, z))))
    · rw [h.off k u]; exact Finset.mem_insert_self _ _)
  obtain ⟨g1, g2, -⟩ := aux_sym_8744 D ℓ y m
  obtain ⟨s', d⟩ := g2 _ (aux_sym_17 (ℓ := ℓ) 2)
  have m' := aux_lem_32166 (b.hom.2 y m)
  have k : D.aux_decl_364 y ≤ (D₁.aux_decl_364 (aux_sym_4062 (aux_sym_3395 ι) *ᵥ y)).comap (aux_sym_3395 ι).mulVecLin := AuxNs165.aux_le_lem_7911 ⟨m, fun x u z w => Submodule.mem_comap.2
    ((congrArg (· ∈ D₁.aux_decl_364 _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (b.hom.1 x)).trans (mulVec_mulVec _ _ _).symm))).mpr
      (m'.2.1 _ u _ w)), aux_lem_33201.2 fun φ => Submodule.mem_comap.2 ((congrArg (· ∈ D₁.aux_decl_364 _) (eq_of_matrix_linear_map_lem_13 φ _ y)).mp (aux_lem_33201.1 m'.2.2 φ))⟩
  refine h2 _ fun x w => p0 D₁ ℓ _ m'.1 (s ∪ s') T P₁ h1 (fun g₁ ⟨σ, v, a, v1, v2⟩ => ?_) x (Submodule.map_le_iff_le_comap.2 k w)
  · obtain ⟨u, u1, aux_sym_8753⟩ := d σ fun z w => a z (Finset.mem_union_right _ w)
    obtain ⟨g, l, -⟩ := (g1 σ u u1).1
    have c := aux_sym_2756 D D₁ _ _ F ι Ω σ y u v b u1 v1
    exact h3 g g₁ (aux_eq_lem_283 l v2 fun N q => (c N q).1) (aux_eq_lem_283 v2 v2 fun N q => (c N q).2)
      (f g ⟨σ, u, fun z w => a z (Finset.mem_union_left _ w), u1, l⟩ (aux_lem_26607 l aux_sym_8753))

end aux_sym_6671.aux_sym_4230
