import Proofs.MatrixLinear.CoreArithmeticNs1426MatrixLinearEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.CoreArithmeticNs1426
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Finset IsUltrametricDist
open IsNilpotent (exp)
open PolynomialRingsNs606 (ArtinGaloisNs2372 CoreArithmeticNs2466 matrix_linear_prop_lem_2132 matrixDef_514)
open A (norm_iff_lem_82 norm_sum_le_lem_100 norm_le_lem_68 polynomial_rings_eq_lem_2428 matrix_le_lem_102 norm_le_lem_690 submodule_iff_lem_76 witt_subspace_eq_zero_lem_230 witt_subspace_eq_lem_922 matrix_linear_mem_of_separable_lem witt_subspace_mem_lem_256 core_arithmetic_mem_lem_4)
variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {a x : IsPolynomialRingsEqPred490 n ℚ_[l]} {g N N' : CoreArithmeticNs1920 n ℚ_[l]} {t : ℚ_[l]}

theorem norm_abs_le_lem_152 (a : ‖N‖ ≤ 1) (b : ‖N'‖ ≤ 1) (j : ℕ) : ‖N ^ j - N' ^ j‖ ≤ ‖N - N'‖ := by
  induction j with
  | zero => simp
  | succ j i =>
    rw [show N ^ (j + 1) - N' ^ (j + 1) = N * (N ^ j - N' ^ j) + (N - N') * N' ^ j by rw [pow_succ', pow_succ']; noncomm_ring]
    exact norm_le_lem_690 ((matrixLinearDef_216 a _).trans i) (norm_sum_eq_lem_28 (pow_mem (S := core_arithmetic_mem_lem_4 n l) b j) _)
theorem polynomial_rings_eq_lem_4660 (h : IsNilpotent N) : N ^ (n + 1) = 0 := by
  have := aeval_self_charpoly N
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] at this
  exact pow_eq_zero_of_le n.le_succ (by simpa using this)
theorem complex_analytic_eq_lem_660 (h : IsNilpotent N) (t : ℚ_[l]) : exp (t • N) = ∑ k ∈ range (n + 1), (t ^ k / k.factorial) • N ^ k := by
  rw [IsNilpotent.exp_eq_sum (polynomial_rings_eq_lem_4660 (h.smul t))]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_pow, ← Rat.cast_smul_eq_qsmul ℚ_[l], smul_smul, div_eq_inv_mul]
  simp
theorem sum_exists_lem_152 (ln : n < l) (h : ‖t‖ ≤ l) {M : ℕ → CoreArithmeticNs1920 n ℚ_[l]} {r : ℝ} (b : ∀ k, ‖M k‖ ≤ r) :
    ‖∑ k ∈ range (n + 1), (t ^ k / k.factorial) • M k‖ ≤ l ^ n * r := by
  have abelianHeightsDef_526 := (norm_nonneg _).trans (b 0)
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k m => ?_
  rw [mem_range_succ_iff] at m
  rw [norm_smul, norm_div, fin_place_ideal_val_le_lem_4 fun d => ((Fact.out : l.Prime).dvd_factorial.1 d).not_gt (m.trans_lt ln), div_one, norm_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) h k).trans (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) m)) (b k)
    (norm_nonneg _) (by positivity)
theorem combinatoricsGraphDef_234 (d : ‖(matrix_linear_mem_lem_2370 L ℚ_[l]).det‖ = 1) (h : ∀ y, ‖y‖ ≤ 1 → ‖(ad L ℚ_[l] y * ad L ℚ_[l] x).trace‖ < 1) : ‖x‖ < 1 := by
  have a : ‖(matrix_linear_mem_lem_2370 L ℚ_[l]).adjugate‖ ≤ 1 := by
    rw [← ideal_matrix_prime_exists_lem (Int.castRingHom ℚ_[l]), ← RingHom.map_adjugate]
    exact (norm_le_lem_1184 zero_le_one).2 fun i j => Padic.norm_int_le_one _
  have := norm_le_lem_68 a (matrix_linear_mem_lem_2370 L ℚ_[l] *ᵥ x)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, norm_smul, d, one_mul] at this
  refine this.trans_lt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), matrix_linear_eq_lem_12614]
  exact h _ (by rw [Pi.norm_single, norm_one])
theorem norm_lt_lem_32 (h : ‖N‖ ≤ 1) {k : ℕ} (h' : ‖N ^ k‖ < 1) : ‖N.trace‖ < 1 := matrix_linear_exists_lem_1406 ((norm_le_lem_1184 zero_le_one).1 h) ((matrix_norm_iff_lem one_pos).1 h')

theorem linear_recurrence_lt_lem_22 (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) (is : IsDetNormExistsPred4) : IsDetNormExistsPred := by
  rintro n L l _ ⟨J, matrix_eq_zero_lem_168⟩ ln d a π V g s t pj sum_le_lem_288 convex_measure_eq_lem_6468 sumDef_80 fx matrixLinearDef_666 polynomial_rings_eq_lem_3886
  have l1 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  have h_step_hyp_62916 : n < l := by omega
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522, val_fld_5902⟩ := proj polynomialRingsDef_452 matrix_eq_zero_lem_168 t convex_measure_eq_lem_6468 (fun x m => (fx x m).1) (r := ((l : ℝ) ^ (2 * n))⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)))
  have linear_recurrence_eq_lem_476 : ∀ x : IsPolynomialRingsEqPred490 n ℚ_[l], (∀ y, y ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ_[l] *ᵥ x = 0) → x = 0 := fun x e =>
    eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 matrix_eq_zero_lem_168) (funext fun i => (single_one_dotProduct i _).symm.trans (e _))
  have c := core_arithmetic_iff_lem_736 π (ext_of_mulVec_single fun i => sub_eq_zero.1 (linear_recurrence_eq_lem_476 _ fun y => by
    have e := fun x => witt_subspace_eq_lem_922 pj (submodule_iff_lem_76.1 sum_le_lem_288 _ (matrix_linear_mem_of_separable_lem pj x))
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_sub, dotProduct_sub, ← witt_subspace_mem_lem_256 pj, ← witt_subspace_mem_lem_256 pj, sub_eq_zero, ← neg_inj, ← matrix_eq_lem_1636, ← matrix_eq_lem_1636,
      ← witt_subspace_mem_lem_256 pj, e]))
  have q : MatrixLinearNs342 L (P * π) (V ⊓ LinearMap.eqLocus P.mulVecLin .id) := ⟨(norm_iff_lem_82 zero_le_one).2 ((matrixLinearDef_216 p1 _).trans ((norm_iff_lem_82 zero_le_one).1 pj.1)),
    by rw [c.symm.mul_mul_mul_comm, p2, pj.2.1], by rw [transpose_mul, mul_assoc, core_arithmetic_ne_zero_lem_70, ← mul_assoc, pj.2.2.1, mul_assoc, c.eq],
    le_antisymm (by
      rintro _ ⟨x, rfl⟩
      exact ⟨by rw [c.eq, mulVecLin_apply, ← mulVec_mulVec]; exact matrix_linear_mem_of_separable_lem pj _, (mulVec_mulVec x P (P * π)).trans (by rw [← mul_assoc, p2]; rfl)⟩)
      fun x m => ⟨x, (mulVec_mulVec x P π).symm.trans (by rw [witt_subspace_eq_lem_922 pj m.1]; exact m.2)⟩,
    fun x u y w => ⟨pj.2.2.2.2 x u.1 y w.1, matrix_linear_le_lem_512 x y u.2 w.2⟩⟩
  obtain ⟨x, u, z, w, sumDef_200, core_arithmetic_le_lem_1694⟩ := is n L l ⟨J, matrix_eq_zero_lem_168⟩ h_step_hyp_62916 d _ _ q (by_contra fun e => polynomial_rings_eq_lem_3886 fun x m => by
    have m' := matrix_linear_mem_of_separable_lem q x
    rw [← mulVec_mulVec, witt_subspace_eq_lem_922 pj m] at m'
    refine ⟨_, ⟨m'.1, linear_recurrence_eq_lem_476 (ad L ℚ_[l] a *ᵥ P *ᵥ x) fun y => ?_⟩, inv_inv ((l : ℝ) ^ (2 * n)) ▸ val_fld_5902 x⟩
    have f : P *ᵥ ad L ℚ_[l] a *ᵥ P *ᵥ x = ad L ℚ_[l] a *ᵥ P *ᵥ x := by
      rw [mulVec_mulVec, (core_arithmetic_iff_lem_736 _ (.refl _)).eq, ← mulVec_mulVec, show P *ᵥ P *ᵥ x = P *ᵥ x from m'.2]
    rw [← witt_subspace_eq_lem_922 q (x := ad L ℚ_[l] a *ᵥ P *ᵥ x) ⟨submodule_iff_lem_76.1 sum_le_lem_288 _ m'.1, f⟩, ← witt_subspace_mem_lem_256 q, matrix_eq_lem_1910, mulVec_neg, dotProduct_neg, ← matrix_eq_lem_1636,
      A.abs_sum_iff_lem_2.1 (not_not.1 (fun k => e ⟨_, m', k⟩) (matrix_linear_mem_of_separable_lem q y)), zero_dotProduct])
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ : ∃ Z ∈ V ⊓ LinearMap.eqLocus P.mulVecLin .id, IsNilpotent (ad L ℚ_[l] Z) ∧ ‖Z‖ = 1 := by
    obtain ⟨j, -⟩ := Function.ne_iff.1 sumDef_200
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖(ad L ℚ_[l] x *ᵥ z) i‖) ⟨j, mem_univ j⟩
    refine ⟨_, Submodule.smul_mem _ ((ad L ℚ_[l] x *ᵥ z) i)⁻¹ (q.2.2.2.2 x u z w), by rw [matrix_linear_eq_zero_lem_1314]; exact core_arithmetic_le_lem_1694.smul _, ?_⟩
    rw [norm_smul, norm_inv, (norm_le_pi_norm _ i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (mem_univ j))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 sumDef_200)
  have n1 := (polynomial_rings_eq_lem_2428 (L := L) Z).trans matrix_linear_mem_lem_616.le
  have core_arithmetic_iff_lem_206 : ∀ t : ℚ_[l], exp (-t • ad L ℚ_[l] Z) * exp (t • ad L ℚ_[l] Z) = 1 := fun t => by
    rw [neg_smul]; exact (matrix_linear_ne_zero_lem_38.smul t).exp_neg_mul_exp_self
  have IsMvpolyPolyCardExistsPred10 : ∀ t : ℚ_[l], ‖t‖ ≤ l → ‖exp (t • ad L ℚ_[l] Z)‖ ≤ l ^ n := fun t e => by
    rw [complex_analytic_eq_lem_660 matrix_linear_ne_zero_lem_38]; exact (sum_exists_lem_152 h_step_hyp_62916 e fun k => pow_mem (S := core_arithmetic_mem_lem_4 n l) n1 k).trans_eq (mul_one _)
  have IsMatrixLinearExistsPred212 : ∀ c : ℕ, ‖(c : ℚ_[l]) / l‖ ≤ l := fun c => by
    rw [norm_div, Padic.norm_p, div_inv_eq_mul]; exact mul_le_of_le_one_left l1.le (norm_natCast_le_one _ c)
  by_contra e
  replace e : ∀ c : ℕ, ‖exp (-((c : ℚ_[l]) / l) • ad L ℚ_[l] Z) * s * exp (((c : ℚ_[l]) / l) • ad L ℚ_[l] Z)‖ ≤ 1 := fun c => by_contra fun k =>
    e ⟨_, V.smul_mem ((c : ℚ_[l]) / l) matrix_linear_mem_lem_1776.1, by
      have b := IsMvpolyPolyCardExistsPred10 _ ((norm_neg _).trans_le (IsMatrixLinearExistsPred212 c))
      rw [matrix_linear_eq_zero_lem_1314]
      refine ⟨matrix_linear_ne_zero_lem_38.smul _, ?_⟩
      intro u
      rw [inv_eq_left_inv (core_arithmetic_iff_lem_206 _)]
      refine ⟨(norm_iff_lem_82 (by positivity)).2 (IsMvpolyPolyCardExistsPred10 _ (IsMatrixLinearExistsPred212 c)), (norm_iff_lem_82 (by positivity)).2 b, (norm_iff_lem_82 zero_le_one).2 ?_, fun k' => k ((norm_iff_lem_82 zero_le_one).1 k')⟩
      have : g * u = (u + ∑ k ∈ range (n + 1), (((c : ℚ_[l]) / l) ^ k / k.factorial) • (ad L ℚ_[l] (g *ᵥ Z) ^ k - ad L ℚ_[l] Z ^ k)) * g := by
        simp only [u, complex_analytic_eq_lem_660 matrix_linear_ne_zero_lem_38, smul_sub, sum_sub_distrib, add_sub_cancel, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
        exact sum_congr rfl fun k _ => congrArg _ (SemiconjBy.pow_right (convex_measure_eq_lem_6468.1.2 Z) k)
      rw [mul_assoc, this, ← mul_assoc, mul_add, core_arithmetic_iff_lem_206]
      refine (norm_sum_eq_lem_28 ((norm_iff_lem_82 zero_le_one).1 convex_measure_eq_lem_6468.2.1) _).trans (norm_le_lem_690 (core_arithmetic_mem_lem_4 n l).one_mem ((norm_mul_le_of_le b (sum_exists_lem_152 h_step_hyp_62916 (IsMatrixLinearExistsPred212 c) fun k =>
        (norm_abs_le_lem_152 ((polynomial_rings_eq_lem_2428 _).trans ((norm_le_lem_68 ((norm_iff_lem_82 zero_le_one).1 convex_measure_eq_lem_6468.2.1) _).trans matrix_linear_mem_lem_616.le)) n1 k).trans (le_trans ?_ matrix_linear_eq_lem_10522))).trans_eq ?_))
      · have := norm_sum_le_lem_100 ((g - 1) * P) Z
        rw [matrix_linear_mem_lem_616, mul_one, ← mulVec_mulVec, show P *ᵥ Z = Z from matrix_linear_mem_lem_1776.2, sub_mulVec, one_mulVec] at this
        rw [← matrix_linear_eq_lem_7996]
        exact (polynomial_rings_eq_lem_2428 _).trans this
      · rw [← mul_assoc, ← pow_add, ← two_mul, mul_inv_cancel₀ (by positivity)]⟩
  obtain _ | n := n
  · exact sumDef_200 (Subsingleton.elim _ _)
  have e1 : ‖ad L ℚ_[l] (s *ᵥ Z - Z)‖ < 1 := by
    rw [← mul_one (ad _ _ _), ← mul_nonsing_inv s ((isUnit_iff_isUnit_det s).1 sumDef_80.1.1), ← mul_assoc, matrix_linear_eq_lem_7996, sub_mul, ← sumDef_80.1.2]
    refine (norm_sum_eq_lem_28 ((norm_iff_lem_82 zero_le_one).1 sumDef_80.2.2) _).trans_lt ((matrix_norm_iff_lem one_pos).2 fun i j => ?_)
    have := norm_le_of_sum_lem_14 (fun k m => (-(l : ℚ_[l])⁻¹) ^ k / (k.factorial : ℚ_[l]) * ((l : ℚ_[l])⁻¹ ^ m / (m.factorial : ℚ_[l]) *
      (ad L ℚ_[l] Z ^ k * s * ad L ℚ_[l] Z ^ m) i j)) ln fun c => by
        convert (norm_le_lem_1184 zero_le_one).1 (e c) i j using 2
        simp only [complex_analytic_eq_lem_660 matrix_linear_ne_zero_lem_38, sum_mul]
        simp only [mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
        rw [neg_pow, neg_pow (_ / _)]
        ring
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one, neg_mul, neg_add_eq_sub,
      ← mul_sub, norm_mul, norm_inv] at this
    exact ((inv_mul_le_one₀ abelianHeightsDef_526).1 this).trans_lt matrixDef_4
  obtain ⟨x₀, ⟨-, x1⟩, core_arithmetic_le_lem_5742⟩ := matrixLinearDef_666 Z trivial
  rw [pow_zero, one_mul] at core_arithmetic_le_lem_5742
  replace core_arithmetic_le_lem_5742 := core_arithmetic_le_lem_5742.trans_lt (combinatoricsGraphDef_234 d fun y e => norm_lt_lem_32 ((matrixLinearDef_216 ((polynomial_rings_eq_lem_2428 y).trans e) _).trans e1.le) (k := 1) (by
    rw [pow_one]; exact (matrixLinearDef_216 ((polynomial_rings_eq_lem_2428 y).trans e) _).trans_lt e1))
  have core_arithmetic_le_lem_5916 : ‖ad L ℚ_[l] x₀‖ ≤ 1 := (polynomial_rings_eq_lem_2428 _).trans (sub_sub_cancel Z x₀ ▸ matrix_le_lem_102 matrix_linear_mem_lem_616.le core_arithmetic_le_lem_5742.le)
  have core_arithmetic_le_lem_306 := norm_abs_le_lem_152 n1 core_arithmetic_le_lem_5916 (n + 1 + 1)
  rw [polynomial_rings_eq_lem_4660 matrix_linear_ne_zero_lem_38, zero_sub, norm_neg, ← matrix_linear_eq_lem_7996] at core_arithmetic_le_lem_306
  obtain ⟨E, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -, matrix_linear_ne_zero_lem_334, -⟩ := norm_eq_zero_lem_38 t
  have core_arithmetic_le_lem_2382 := combinatoricsGraphDef_234 (x := x₀) d fun y e => by
    have core_arithmetic_le_lem_1694 := (polynomial_rings_eq_lem_2428 (L := L) _).trans ((norm_le_lem_68 witt_subspace_eq_lem_336 y).trans e)
    have c : Commute (ad L ℚ_[l] x₀) (ad L ℚ_[l] (E *ᵥ y)) := sub_eq_zero.1 (by
      rw [← matrix_linear_eq_lem_4996, witt_subspace_eq_zero_lem_230 (t.2.1 _ x1) x1 (by rw [mulVec_mulVec, core_arithmetic_exists_lem_182, zero_mulVec]), sum_eq_zero_lem_176])
    rw [← matrix_linear_eq_lem_12614, ← one_mulVec y, ← matrix_linear_ne_zero_lem_334, add_mulVec, add_dotProduct, ← mulVec_mulVec, matrix_eq_lem_1636, A.abs_sum_iff_lem_2.1 x1, mulVec_zero, dotProduct_zero,
      neg_zero, add_zero, matrix_linear_eq_lem_12614]
    refine norm_lt_lem_32 ((matrixLinearDef_216 core_arithmetic_le_lem_1694 _).trans core_arithmetic_le_lem_5916) (k := n + 1 + 1) ?_
    rw [c.symm.mul_pow]
    exact (matrixLinearDef_216 (pow_mem (S := core_arithmetic_mem_lem_4 _ l) core_arithmetic_le_lem_1694 _) _).trans_lt ((core_arithmetic_le_lem_306.trans (polynomial_rings_eq_lem_2428 _)).trans_lt core_arithmetic_le_lem_5742)
  exact ((norm_add_le_max (Z - x₀) x₀).trans_lt (max_lt core_arithmetic_le_lem_5742 core_arithmetic_le_lem_2382)).ne (by rw [sub_add_cancel, matrix_linear_mem_lem_616])
end PureShimura.ArtinGaloisNs896.CoreArithmeticNs1426
