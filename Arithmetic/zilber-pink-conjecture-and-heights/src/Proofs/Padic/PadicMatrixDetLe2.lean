import Proofs.Polynomial.PolyMatrixSubmoduleEq16

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_3631
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Finset IsUltrametricDist
open IsNilpotent (exp)
open aux_sym_2639 (aux_sym_8252 aux_sym_6650 aux_sym_9307 aux_sym_5717)
open A (aux_sym_8874 norm_le_lem_195 norm_le_lem_24 aux_lem_11114 aux_sym_3742 aux_sym_6326 aux_iff_lem_794 aux_eq_zero_lem_1844 aux_eq_lem_4312 aux_sym_2526 aux_eq_lem_6726 aux_decl_65)
variable {n l : ℕ} [Fact l.Prime] {L : MatrixSumStruct n} {a x : aux_sym_3583 n ℚ_[l]} {g N N' : aux_sym_5046 n ℚ_[l]} {t : ℚ_[l]}

theorem aux_sym_9981 (a : ‖N‖ ≤ 1) (b : ‖N'‖ ≤ 1) (j : ℕ) : ‖N ^ j - N' ^ j‖ ≤ ‖N - N'‖ := by
  induction j with
  | zero => simp
  | succ j i =>
    rw [show N ^ (j + 1) - N' ^ (j + 1) = N * (N ^ j - N' ^ j) + (N - N') * N' ^ j by rw [pow_succ', pow_succ']; noncomm_ring]
    exact aux_sym_6326 ((aux_sym_1545 a _).trans i) (aux_sym_10648 (pow_mem (S := aux_decl_65 n l) b j) _)
theorem aux_lem_21138 (h : IsNilpotent N) : N ^ (n + 1) = 0 := by
  have := aeval_self_charpoly N
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] at this
  exact pow_eq_zero_of_le n.le_succ (by simpa using this)
theorem aux_eq_lem_10596 (h : IsNilpotent N) (t : ℚ_[l]) : exp (t • N) = ∑ k ∈ range (n + 1), (t ^ k / k.factorial) • N ^ k := by
  rw [IsNilpotent.exp_eq_sum (aux_lem_21138 (h.smul t))]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_pow, ← Rat.cast_smul_eq_qsmul ℚ_[l], smul_smul, div_eq_inv_mul]
  simp
theorem aux_lem_14433 (ln : n < l) (h : ‖t‖ ≤ l) {M : ℕ → aux_sym_5046 n ℚ_[l]} {r : ℝ} (b : ∀ k, ‖M k‖ ≤ r) :
    ‖∑ k ∈ range (n + 1), (t ^ k / k.factorial) • M k‖ ≤ l ^ n * r := by
  have aux_sym_6612 := (norm_nonneg _).trans (b 0)
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k m => ?_
  rw [mem_range_succ_iff] at m
  rw [norm_smul, norm_div, aux_sym_9727 fun d => ((Fact.out : l.Prime).dvd_factorial.1 d).not_gt (m.trans_lt ln), div_one, norm_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) h k).trans (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) m)) (b k)
    (norm_nonneg _) (by positivity)
theorem aux_sym_3546 (d : ‖(aux_sym_9261 L ℚ_[l]).det‖ = 1) (h : ∀ y, ‖y‖ ≤ 1 → ‖(ad L ℚ_[l] y * ad L ℚ_[l] x).trace‖ < 1) : ‖x‖ < 1 := by
  have a : ‖(aux_sym_9261 L ℚ_[l]).adjugate‖ ≤ 1 := by
    rw [← aux_eq_lem_6327 (Int.castRingHom ℚ_[l]), ← RingHom.map_adjugate]
    exact (aux_sym_10707 zero_le_one).2 fun i j => Padic.norm_int_le_one _
  have := norm_le_lem_24 a (aux_sym_9261 L ℚ_[l] *ᵥ x)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, norm_smul, d, one_mul] at this
  refine this.trans_lt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), trace_eq_lem_82]
  exact h _ (by rw [Pi.norm_single, norm_one])
theorem trace_norm_lt_lem (h : ‖N‖ ≤ 1) {k : ℕ} (h' : ‖N ^ k‖ < 1) : ‖N.trace‖ < 1 := aux_sym_10015 ((aux_sym_10707 zero_le_one).1 h) ((aux_sym_580 one_pos).1 h')

theorem aux_lem_23723 (aux_sym_3843 : aux_sym_6929.auxDef_3310) (is : detNormDef_5) : detNormExpDef := by
  rintro n L l _ ⟨J, aux_sym_5952⟩ ln d a π V g s t pj aux_sym_2268 aux_sym_9338 aux_sym_1211 fx aux_sym_4713 aux_sym_5923
  have l1 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  have h_step_55699 : n < l := by omega
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279, aux_sym_9678⟩ := proj aux_sym_3843 aux_sym_5952 t aux_sym_9338 (fun x m => (fx x m).1) (r := ((l : ℝ) ^ (2 * n))⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)))
  have aux_sym_5270 : ∀ x : aux_sym_3583 n ℚ_[l], (∀ y, y ⬝ᵥ aux_sym_9261 L ℚ_[l] *ᵥ x = 0) → x = 0 := fun x e =>
    eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 aux_sym_5952) (funext fun i => (single_one_dotProduct i _).symm.trans (e _))
  have c := aux_sym_7726 π (ext_of_mulVec_single fun i => sub_eq_zero.1 (aux_sym_5270 _ fun y => by
    have e := fun x => aux_eq_lem_4312 pj (aux_iff_lem_794.1 aux_sym_2268 _ (aux_sym_2526 pj x))
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_sub, dotProduct_sub, ← aux_eq_lem_6726 pj, ← aux_eq_lem_6726 pj, sub_eq_zero, ← neg_inj, ← aux_eq_lem_8861, ← aux_eq_lem_8861,
      ← aux_eq_lem_6726 pj, e]))
  have q : aux_sym_1158 L (P * π) (V ⊓ LinearMap.eqLocus P.mulVecLin .id) := ⟨(aux_sym_8874 zero_le_one).2 ((aux_sym_1545 p1 _).trans ((aux_sym_8874 zero_le_one).1 pj.1)),
    by rw [c.symm.mul_mul_mul_comm, p2, pj.2.1], by rw [transpose_mul, mul_assoc, aux_sym_838, ← mul_assoc, pj.2.2.1, mul_assoc, c.eq],
    le_antisymm (by
      rintro _ ⟨x, rfl⟩
      exact ⟨by rw [c.eq, mulVecLin_apply, ← mulVec_mulVec]; exact aux_sym_2526 pj _, (mulVec_mulVec x P (P * π)).trans (by rw [← mul_assoc, p2]; rfl)⟩)
      fun x m => ⟨x, (mulVec_mulVec x P π).symm.trans (by rw [aux_eq_lem_4312 pj m.1]; exact m.2)⟩,
    fun x u y w => ⟨pj.2.2.2.2 x u.1 y w.1, aux_sym_2364 x y u.2 w.2⟩⟩
  obtain ⟨x, u, z, w, aux_sym_3129, aux_sym_2778⟩ := is n L l ⟨J, aux_sym_5952⟩ h_step_55699 d _ _ q (by_contra fun e => aux_sym_5923 fun x m => by
    have m' := aux_sym_2526 q x
    rw [← mulVec_mulVec, aux_eq_lem_4312 pj m] at m'
    refine ⟨_, ⟨m'.1, aux_sym_5270 (ad L ℚ_[l] a *ᵥ P *ᵥ x) fun y => ?_⟩, inv_inv ((l : ℝ) ^ (2 * n)) ▸ aux_sym_9678 x⟩
    have f : P *ᵥ ad L ℚ_[l] a *ᵥ P *ᵥ x = ad L ℚ_[l] a *ᵥ P *ᵥ x := by
      rw [mulVec_mulVec, (aux_sym_7726 _ (.refl _)).eq, ← mulVec_mulVec, show P *ᵥ P *ᵥ x = P *ᵥ x from m'.2]
    rw [← aux_eq_lem_4312 q (x := ad L ℚ_[l] a *ᵥ P *ᵥ x) ⟨aux_iff_lem_794.1 aux_sym_2268 _ m'.1, f⟩, ← aux_eq_lem_6726 q, aux_eq_lem_10312, mulVec_neg, dotProduct_neg, ← aux_eq_lem_8861,
      A.aux_iff_lem_1028.1 (not_not.1 (fun k => e ⟨_, m', k⟩) (aux_sym_2526 q y)), zero_dotProduct])
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ : ∃ Z ∈ V ⊓ LinearMap.eqLocus P.mulVecLin .id, IsNilpotent (ad L ℚ_[l] Z) ∧ ‖Z‖ = 1 := by
    obtain ⟨j, -⟩ := Function.ne_iff.1 aux_sym_3129
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖(ad L ℚ_[l] x *ᵥ z) i‖) ⟨j, mem_univ j⟩
    refine ⟨_, Submodule.smul_mem _ ((ad L ℚ_[l] x *ᵥ z) i)⁻¹ (q.2.2.2.2 x u z w), by rw [aux_sym_8511]; exact aux_sym_2778.smul _, ?_⟩
    rw [norm_smul, norm_inv, (norm_le_pi_norm _ i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (mem_univ j))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 aux_sym_3129)
  have n1 := (aux_lem_11114 (L := L) Z).trans aux_sym_2634.le
  have aux_sym_1850 : ∀ t : ℚ_[l], exp (-t • ad L ℚ_[l] Z) * exp (t • ad L ℚ_[l] Z) = 1 := fun t => by
    rw [neg_smul]; exact (aux_sym_619.smul t).exp_neg_mul_exp_self
  have aux_sym_2926 : ∀ t : ℚ_[l], ‖t‖ ≤ l → ‖exp (t • ad L ℚ_[l] Z)‖ ≤ l ^ n := fun t e => by
    rw [aux_eq_lem_10596 aux_sym_619]; exact (aux_lem_14433 h_step_55699 e fun k => pow_mem (S := aux_decl_65 n l) n1 k).trans_eq (mul_one _)
  have aux_sym_4070 : ∀ c : ℕ, ‖(c : ℚ_[l]) / l‖ ≤ l := fun c => by
    rw [norm_div, Padic.norm_p, div_inv_eq_mul]; exact mul_le_of_le_one_left l1.le (norm_natCast_le_one _ c)
  by_contra e
  replace e : ∀ c : ℕ, ‖exp (-((c : ℚ_[l]) / l) • ad L ℚ_[l] Z) * s * exp (((c : ℚ_[l]) / l) • ad L ℚ_[l] Z)‖ ≤ 1 := fun c => by_contra fun k =>
    e ⟨_, V.smul_mem ((c : ℚ_[l]) / l) aux_sym_7014.1, by
      have b := aux_sym_2926 _ ((norm_neg _).trans_le (aux_sym_4070 c))
      rw [aux_sym_8511]
      refine ⟨aux_sym_619.smul _, ?_⟩
      intro u
      rw [inv_eq_left_inv (aux_sym_1850 _)]
      refine ⟨(aux_sym_8874 (by positivity)).2 (aux_sym_2926 _ (aux_sym_4070 c)), (aux_sym_8874 (by positivity)).2 b, (aux_sym_8874 zero_le_one).2 ?_, fun k' => k ((aux_sym_8874 zero_le_one).1 k')⟩
      have : g * u = (u + ∑ k ∈ range (n + 1), (((c : ℚ_[l]) / l) ^ k / k.factorial) • (ad L ℚ_[l] (g *ᵥ Z) ^ k - ad L ℚ_[l] Z ^ k)) * g := by
        simp only [u, aux_eq_lem_10596 aux_sym_619, smul_sub, sum_sub_distrib, add_sub_cancel, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
        exact sum_congr rfl fun k _ => congrArg _ (SemiconjBy.pow_right (aux_sym_9338.1.2 Z) k)
      rw [mul_assoc, this, ← mul_assoc, mul_add, aux_sym_1850]
      refine (aux_sym_10648 ((aux_sym_8874 zero_le_one).1 aux_sym_9338.2.1) _).trans (aux_sym_6326 (aux_decl_65 n l).one_mem ((norm_mul_le_of_le b (aux_lem_14433 h_step_55699 (aux_sym_4070 c) fun k =>
        (aux_sym_9981 ((aux_lem_11114 _).trans ((norm_le_lem_24 ((aux_sym_8874 zero_le_one).1 aux_sym_9338.2.1) _).trans aux_sym_2634.le)) n1 k).trans (le_trans ?_ aux_sym_8279))).trans_eq ?_))
      · have := norm_le_lem_195 ((g - 1) * P) Z
        rw [aux_sym_2634, mul_one, ← mulVec_mulVec, show P *ᵥ Z = Z from aux_sym_7014.2, sub_mulVec, one_mulVec] at this
        rw [← aux_sym_6328]
        exact (aux_lem_11114 _).trans this
      · rw [← mul_assoc, ← pow_add, ← two_mul, mul_inv_cancel₀ (by positivity)]⟩
  obtain _ | n := n
  · exact aux_sym_3129 (Subsingleton.elim _ _)
  have e1 : ‖ad L ℚ_[l] (s *ᵥ Z - Z)‖ < 1 := by
    rw [← mul_one (ad _ _ _), ← mul_nonsing_inv s ((isUnit_iff_isUnit_det s).1 aux_sym_1211.1.1), ← mul_assoc, aux_sym_6328, sub_mul, ← aux_sym_1211.1.2]
    refine (aux_sym_10648 ((aux_sym_8874 zero_le_one).1 aux_sym_1211.2.2) _).trans_lt ((aux_sym_580 one_pos).2 fun i j => ?_)
    have := norm_le_of_sum_lem_2 (fun k m => (-(l : ℚ_[l])⁻¹) ^ k / (k.factorial : ℚ_[l]) * ((l : ℚ_[l])⁻¹ ^ m / (m.factorial : ℚ_[l]) *
      (ad L ℚ_[l] Z ^ k * s * ad L ℚ_[l] Z ^ m) i j)) ln fun c => by
        convert (aux_sym_10707 zero_le_one).1 (e c) i j using 2
        simp only [aux_eq_lem_10596 aux_sym_619, sum_mul]
        simp only [mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
        rw [neg_pow, neg_pow (_ / _)]
        ring
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one, neg_mul, neg_add_eq_sub,
      ← mul_sub, norm_mul, norm_inv] at this
    exact ((inv_mul_le_one₀ aux_sym_6612).1 this).trans_lt aux_decl_167
  obtain ⟨x₀, ⟨-, x1⟩, aux_sym_9368⟩ := aux_sym_4713 Z trivial
  rw [pow_zero, one_mul] at aux_sym_9368
  replace aux_sym_9368 := aux_sym_9368.trans_lt (aux_sym_3546 d fun y e => trace_norm_lt_lem ((aux_sym_1545 ((aux_lem_11114 y).trans e) _).trans e1.le) (k := 1) (by
    rw [pow_one]; exact (aux_sym_1545 ((aux_lem_11114 y).trans e) _).trans_lt e1))
  have aux_sym_9616 : ‖ad L ℚ_[l] x₀‖ ≤ 1 := (aux_lem_11114 _).trans (sub_sub_cancel Z x₀ ▸ aux_sym_3742 aux_sym_2634.le aux_sym_9368.le)
  have aux_sym_647 := aux_sym_9981 n1 aux_sym_9616 (n + 1 + 1)
  rw [aux_lem_21138 aux_sym_619, zero_sub, norm_neg, ← aux_sym_6328] at aux_sym_647
  obtain ⟨E, Q, aux_sym_1323, aux_sym_1492, -, aux_sym_4257, -⟩ := norm_eq_zero_lem_4 t
  have aux_sym_3929 := aux_sym_3546 (x := x₀) d fun y e => by
    have aux_sym_2778 := (aux_lem_11114 (L := L) _).trans ((norm_le_lem_24 aux_sym_1323 y).trans e)
    have c : Commute (ad L ℚ_[l] x₀) (ad L ℚ_[l] (E *ᵥ y)) := sub_eq_zero.1 (by
      rw [← aux_eq_lem_5927, aux_eq_zero_lem_1844 (t.2.1 _ x1) x1 (by rw [mulVec_mulVec, aux_sym_1492, zero_mulVec]), aux_eq_zero_lem_1359])
    rw [← trace_eq_lem_82, ← one_mulVec y, ← aux_sym_4257, add_mulVec, add_dotProduct, ← mulVec_mulVec, aux_eq_lem_8861, A.aux_iff_lem_1028.1 x1, mulVec_zero, dotProduct_zero,
      neg_zero, add_zero, trace_eq_lem_82]
    refine trace_norm_lt_lem ((aux_sym_1545 aux_sym_2778 _).trans aux_sym_9616) (k := n + 1 + 1) ?_
    rw [c.symm.mul_pow]
    exact (aux_sym_1545 (pow_mem (S := aux_decl_65 _ l) aux_sym_2778 _) _).trans_lt ((aux_sym_647.trans (aux_lem_11114 _)).trans_lt aux_sym_9368)
  exact ((norm_add_le_max (Z - x₀) x₀).trans_lt (max_lt aux_sym_9368 aux_sym_3929)).ne (by rw [sub_add_cancel, aux_sym_2634])
end aux_sym_6671.aux_sym_3065.aux_sym_3631
