import Proofs.WittSubspace.IArtinGaloisLe

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748.I
open Matrix Complex OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs790 (artinGaloisDef_26 artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 IsSumMatrixExistsPred det_eq_lem_278)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} {g r : ℕ}

theorem combinatorics_graph_eq_lem_4836 (a1 : MatrixLinearNs790.CombinatoricsGraphNs6) (polynomial_rings_exists_lem_148 : MatrixLinearNs790.ArtinGaloisNs1548) : MatrixStruct54 := fun ι _ _ E J θ g T ⟨s, _, q⟩ P => by
  by_contra! h
  obtain ⟨b, hb⟩ := Function.ne_iff.1 T.ne
  have k : ∀ y, SchemesCurvesNs116 E y θ ≠ 0 := fun y e => hb (by simpa [SchemesCurvesNs116, tensor_liouville_ne_zero_lem_10] using congrFun e (b - y))
  refine (polynomial_rings_exists_lem_148 ι E J _ _ ((a1 ι E J).2.1 P θ T.artin_galois_prop_lem_1672) ((a1 ι E J).2.1 (-P) θ T.artin_galois_prop_lem_1672) fun x => ?_).elim (k _) (k _)
  have := q (x + P) (-(x + -P)) b (-b)
  rw [show (1 / 2 : ℝ) • (x + P + -(x + -P) + b + -b) = P by module, T.even, T.even] at this
  simp only [SchemesCurvesNs116, h, mul_zero, zero_mul, Finset.sum_const_zero] at this
  rw [SchemesCurvesNs116, SchemesCurvesNs116, mul_mul_mul_comm, (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (pow_ne_zero _ two_ne_zero))).resolve_right hb)).resolve_right hb, mul_zero]

theorem matrix_linear_lt_lem_240 (T : CoreArithmeticNs1748 E J θ) (y p : ι → ℝ) : SchemesCurvesNs116 E (-y) θ (-p) = SchemesCurvesNs116 E y θ p := by
  rw [SchemesCurvesNs116, SchemesCurvesNs116, ← neg_add, T.even, artinGaloisDef_26, mulVec_neg, neg_dotProduct_neg, artinGaloisDef_26]

def sumDef_606 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (x : (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ)) : ℂ := SchemesCurvesNs116 E x.1 θ x.2.1 * exp (x.2.2 ⬝ᵥ S *ᵥ x.2.2)

theorem core_arithmetic_prop_of_sum_lem_62 (T : CoreArithmeticNs1748 E J θ) (Q : IsSumMatrixExistsPred g E θ) (S : Matrix (Fin r) (Fin r) ℂ) : ∃ s : (ι → Fin 2) → ℂ,
    (∀ h, s h ^ 4 = 1) ∧ ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
      2 ^ g * (sumDef_606 E θ S a * sumDef_606 E θ S b * sumDef_606 E θ S c * sumDef_606 E θ S d) = ∑ h, s h * MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (det_eq_lem_278 h) y.1) *
        (sumDef_606 E θ S (a + y + (det_eq_lem_278 h, 0)) * sumDef_606 E θ S (b + y + (det_eq_lem_278 h, 0)) * sumDef_606 E θ S (c + y + (det_eq_lem_278 h, 0)) *
          sumDef_606 E θ S (d + y + (det_eq_lem_278 h, 0))) := by
  obtain ⟨s, s1, q⟩ := Q
  have : ∀ h, ∃ z : ℂ, z ^ 4 = 1 ∧ ∀ p, SchemesCurvesNs116 E (det_eq_lem_278 h) θ (-p) = z * SchemesCurvesNs116 E (det_eq_lem_278 h) θ p := fun h => by
    obtain ⟨z, matrix_linear_mem_lem_1776, e⟩ := matrix_linear_eq_lem_3218 T two_pos (fun i => -((h i : ℕ) : ℤ)) fun i => ((h i : ℕ) : ℤ)
    rw [show matrix_linear_exists_lem 2 (fun i => -((h i : ℕ) : ℤ)) = -det_eq_lem_278 h from funext fun i => by simp [matrix_linear_exists_lem, det_eq_lem_278, neg_div],
      show matrix_linear_exists_lem 2 _ = det_eq_lem_278 h from funext fun i => by simp [matrix_linear_exists_lem, det_eq_lem_278]; ring] at e
    exact ⟨z, matrix_linear_mem_lem_1776, fun p => by rw [← matrix_linear_lt_lem_240 T, neg_neg, e]; rfl⟩
  choose z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using this
  refine ⟨fun h => s h * z h ^ 3, fun h => by
    rw [mul_pow, pow_right_comm, matrix_linear_mem_lem_1776]; obtain e | e := s1 h <;> norm_num [e], ?_⟩
  rintro ⟨fa, pa, matrix_eq_lem_2602⟩ ⟨fb, pb, coreArithmeticDef_2492⟩ ⟨linear_recurrence_eq_zero_of_submodule_matrix_lem_4, pc, polynomial_rings_eq_of_matrix_lem_166⟩ d ⟨polynomial_rings_eq_lem_7266, polynomial_rings_eq_of_mvpoly_poly_lem_1356, my⟩ e
  obtain rfl : d = (-(fa + fb + linear_recurrence_eq_zero_of_submodule_matrix_lem_4 + polynomial_rings_eq_lem_7266 + polynomial_rings_eq_lem_7266), -(pa + pb + pc + polynomial_rings_eq_of_mvpoly_poly_lem_1356 + polynomial_rings_eq_of_mvpoly_poly_lem_1356), -(matrix_eq_lem_2602 + coreArithmeticDef_2492 + polynomial_rings_eq_of_matrix_lem_166 + my + my)) := by
    rw [two_zsmul, add_right_comm, ← add_assoc] at e
    exact eq_neg_of_add_eq_zero_right e
  clear e
  obtain ⟨fd, h1⟩ : ∃ x, x = -(fa + fb + linear_recurrence_eq_zero_of_submodule_matrix_lem_4 + polynomial_rings_eq_lem_7266 + polynomial_rings_eq_lem_7266) := ⟨_, rfl⟩
  obtain ⟨pd, h2⟩ : ∃ x, x = -(pa + pb + pc + polynomial_rings_eq_of_mvpoly_poly_lem_1356 + polynomial_rings_eq_of_mvpoly_poly_lem_1356) := ⟨_, rfl⟩
  have := q (pa + fa) (-(pb + fb)) (-(pc + linear_recurrence_eq_zero_of_submodule_matrix_lem_4)) (-(pd + fd))
  rw [T.even, T.even, T.even,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) + -(pc + linear_recurrence_eq_zero_of_submodule_matrix_lem_4) + -(pd + fd)) = pa + polynomial_rings_eq_of_mvpoly_poly_lem_1356 + (fa + polynomial_rings_eq_lem_7266) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) - -(pc + linear_recurrence_eq_zero_of_submodule_matrix_lem_4) - -(pd + fd)) = -(pb + polynomial_rings_eq_of_mvpoly_poly_lem_1356 + (fb + polynomial_rings_eq_lem_7266)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) + -(pc + linear_recurrence_eq_zero_of_submodule_matrix_lem_4) - -(pd + fd)) = -(pc + polynomial_rings_eq_of_mvpoly_poly_lem_1356 + (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 + polynomial_rings_eq_lem_7266)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) - -(pc + linear_recurrence_eq_zero_of_submodule_matrix_lem_4) + -(pd + fd)) = -(pd + polynomial_rings_eq_of_mvpoly_poly_lem_1356 + (fd + polynomial_rings_eq_lem_7266)) by
      rw [h1, h2]; module] at this
  simp only [matrix_linear_ne_zero_lem_38] at this
  simp only [sumDef_606, Prod.mk_add_mk, add_zero, ← h1, ← h2, SchemesCurvesNs116, MatrixLinearNs790.complexAnalyticDef_42, add_assoc (_ + polynomial_rings_eq_of_mvpoly_poly_lem_1356),
    show ∀ a b x : ℂ, exp a * x * exp b = exp (a + b) * x from fun a b x => by rw [exp_add]; ring] at this ⊢
  rw [show ∀ x a b c d a' b' c' d' : ℂ, x * (a * a' * (b * b') * (c * c') * (d * d')) =
    a * b * c * d * (x * (a' * b' * c' * d')) by intros; ring, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show ∀ x s z a b c d a' b' c' d' : ℂ, x * (s * (a * a' * (z * (b * b')) * (z * (c * c')) * (z * (d * d')))) =
    x * a * b * c * d * (s * z ^ 3 * (a' * b' * c' * d')) by intros; ring,
    show ∀ x s a b c d a' b' c' d' : ℂ, s * x * (a * a' * (b * b') * (c * c') * (d * d')) =
    x * a * b * c * d * (s * (a' * b' * c' * d')) by intros; ring]
  simp only [← exp_add, h1, h2, artinGaloisDef_26, mulVec_add, mulVec_neg, dotProduct_add, add_dotProduct, dotProduct_neg,
    neg_dotProduct]
  congr 2
  push_cast
  ring

theorem log_card_sum_le_lem_2 {Γ α : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t b} (p : ArtinGaloisNs2550 ν t) {f : α → ℂ}
    (h : ∀ i, ν (f i) ≤ b) (s : Finset α) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ', mul_assoc]
    exact (p.2 _ _).trans (mul_le_mul' le_rfl (max_le ((h i).trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' p.1 _))) ih))

theorem IsMatrixSumEqPred2 : IsAbsExistsPred162 := fun ι _ _ E J θ g H n r v S c₀ T Q nz H0 n0 h0 Γ _ ν t p => by
  intro ψ
  obtain ⟨s, s1, q⟩ := core_arithmetic_prop_of_sum_lem_62 T Q S
  have MatrixLinearNs996 : 0 < 4 * H * n := by positivity
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  let em : (ι → ℤ) × (Fin r → ℤ) →+ (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ) := AddMonoidHom.mk'
    (fun a => (matrix_linear_exists_lem (4 * H * n) a.1, v *ᵥ artinGaloisDef_98 a.2, fun j => (a.2 j : ℂ))) fun a b => Prod.ext (artin_galois_lt_lem_932 _ _ _) (Prod.ext
      ((congrArg (v *ᵥ ·) (funext fun j => Int.cast_add _ _)).trans (mulVec_add v (artinGaloisDef_98 a.2) (artinGaloisDef_98 b.2))) (funext fun j => Int.cast_add _ _))
  have mvpolyPolyDef_950 : ∀ m, em ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) = (matrix_linear_exists_lem (4 * H) m, 0) := fun m =>
    Prod.ext ((congrArg (matrix_linear_exists_lem · (n • m)) (mul_comm _ n)).trans (matrix_linear_ne_lem_118 n0 _ m)) (Prod.ext ((congrArg (v *ᵥ ·) (funext fun j => by simp [artinGaloisDef_98])).trans
      (mulVec_zero _)) (funext fun j => by simp [em]))
  have core_arithmetic_eq_lem_9840 : ∀ h : ι → Fin 2, matrix_linear_exists_lem (4 * H) ((2 * H : ℤ) • fun i => ((h i : ℕ) : ℤ)) = det_eq_lem_278 h := fun h => funext fun i => by
    have : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 H0.ne'
    simp only [matrix_linear_exists_lem, det_eq_lem_278, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have prop_fld_68 : ∀ c : ι → Fin (4 * H), ((fun i => ((n * c i : ℕ) : ℤ), 0) : (ι → ℤ) × (Fin r → ℤ)) =
      (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) fun i => ((c i : ℕ) : ℤ) := fun c =>
    Prod.ext (funext fun i => by simp) (by simp)
  have u1 : ∀ a, core_arithmetic_le_lem_22 E θ (4 * H * n) v S a = sumDef_606 E θ S (em a) := fun _ => rfl
  have core_arithmetic_eq_lem_20322 : ∀ a m, ∃ c, ν (core_arithmetic_le_lem_22 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)) =
      ν (core_arithmetic_le_lem_22 E θ (4 * H * n) v S (a + (fun i => ((n * (c : ι → Fin (4 * H)) i : ℕ) : ℤ), 0))) := fun a m => by
    have MatrixLinearNs328 : (0 : ℤ) < (4 * H : ℕ) := by positivity
    obtain ⟨z, matrix_linear_mem_lem_1776, e⟩ := matrix_linear_eq_lem_3218 T MatrixLinearNs996 (a.1 + n • m) fun i => -(m i / (4 * H : ℕ))
    refine ⟨fun i => ⟨(m i % (4 * H : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ MatrixLinearNs328.ne')).2
      (Int.emod_lt_of_pos _ MatrixLinearNs328)⟩, ?_⟩
    simp only [core_arithmetic_le_lem_22, AddMonoidHom.smul_apply, AddMonoidHom.inl_apply, Prod.smul_mk, smul_zero, Prod.fst_add,
      Prod.snd_add, e, Pi.smul_apply, smul_eq_mul, map_mul, artin_galois_eq_lem_6886 ν (by positivity) matrix_linear_mem_lem_1776, one_mul]
    congr 4
    ext i
    change a.1 i + n * m i + (4 * H * n : ℕ) * -(m i / (4 * H : ℕ)) = a.1 i + (n * (m i % (4 * H : ℕ)).toNat : ℕ)
    rw [Nat.cast_mul n, Int.toNat_of_nonneg (Int.emod_nonneg _ MatrixLinearNs328.ne'), Nat.cast_mul _ n, Int.emod_def]
    ring
  have wittMvpolyPolyDef_84 : ∀ c : ι → Fin (4 * H), core_arithmetic_le_lem_22 E θ (4 * H * n) v S (0 + (fun i => ((n * c i : ℕ) : ℤ), 0)) =
      core_arithmetic_eq_lem_154 E θ (4 * H) 0 c := fun c => by rw [zero_add, u1, prop_fld_68, mvpolyPolyDef_950]; simp [sumDef_606, core_arithmetic_eq_lem_154]
  have u4 : ∀ a, ∃ m, core_arithmetic_le_lem_22 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) ((2 * H : ℤ) • m)) ≠ 0 :=
    fun a => (nz ((em a).2.1 + (em a).1)).elim fun h hh => ⟨_, by
      rw [u1, map_add, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840]
      simpa [sumDef_606, SchemesCurvesNs116, tensor_liouville_ne_zero_lem_10, add_assoc] using hh⟩
  have le : ∀ a m, ν (core_arithmetic_le_lem_22 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) /
      core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀) ≤ ψ a := fun a m => by
    obtain ⟨c, e⟩ := core_arithmetic_eq_lem_20322 a m
    rw [map_div₀, e, ← map_div₀]
    exact artin_galois_le_lem_1446 ν (fun c : ι → Fin (4 * H) => core_arithmetic_le_lem_22 E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) /
      core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀) c
  refine ⟨⟨⟨one_le_mul_of_one_le_of_one_le (one_le_pow_of_one_le' p.1 _) (one_le_pow_of_one_le'
    ((map_one ν).ge.trans (artin_galois_le_lem_1446 ν ![1, 1 / 2] 0)) _), le_trans (by simp [IsMvpolyPolyCoeffNeZeroPred, h0]) (artin_galois_le_lem_1446 ν _ (c₀, c₀))⟩,
    fun a => by simp only [u1, map_neg, sumDef_606, Prod.fst_neg, Prod.snd_neg, matrix_linear_lt_lem_240 T, mulVec_neg, neg_dotProduct_neg],
    fun a b c d y e => ?_, le, fun a => (matrix_linear_exists_lem_718 ν _ : ∃ c : ι → Fin (4 * H), ψ a = _).elim fun c e => ⟨_, by rw [← prop_fld_68 c]; exact e.symm⟩,
    witt_subspace_le_of_fin_place_lem_78 fun c => wittMvpolyPolyDef_84 c ▸ artin_galois_le_lem_1446 ν (IsMvpolyPolyCoeffNeZeroPred _) (c, c₀), fun m => ?_⟩, fun a => (u4 a).elim fun m h =>
      ((zero_lt_iff.2 ((map_ne_zero ν).2 (div_ne_zero h h0))).trans_le (le a _)).ne'⟩
  · have := q (em a) (em b) (em c) (em d) (em y) (by simpa only [map_add, map_zsmul, map_zero] using congrArg em e)
    obtain ⟨h, -, hm⟩ := Finset.exists_max_image Finset.univ (fun h => ν (sumDef_606 E θ S (em a + em y + (det_eq_lem_278 h, 0)) *
      sumDef_606 E θ S (em b + em y + (det_eq_lem_278 h, 0)) * sumDef_606 E θ S (em c + em y + (det_eq_lem_278 h, 0)) *
        sumDef_606 E θ S (em d + em y + (det_eq_lem_278 h, 0)))) Finset.univ_nonempty
    refine ⟨fun i => ((h i : ℕ) : ℤ), ?_⟩
    simp only [← map_zsmul, u1, map_add, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, map_div₀, div_mul_div_comm, ← map_mul]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rw [(eq_inv_mul_iff_mul_eq₀ (pow_ne_zero g two_ne_zero)).2 this, map_mul, mul_right_comm, mul_comm, ← inv_pow,
      map_pow, ← one_div]
    refine mul_le_mul' ((log_card_sum_le_lem_2 p (fun h => ?_) _).trans_eq (congrArg (t ^ · * _) (by simp)))
      (pow_le_pow_left' (artin_galois_le_lem_1446 ν ![1, 1 / 2] 1) g)
    have r1 := MatrixLinearNs790.D.combinatorics_graph_eq_of_matrix_lem_136 E one_pos MatrixLinearNs996 (fun i => ((h i : ℕ) : ℤ)) y.1
    rw [show artinGaloisDef_26 E (matrix_linear_exists_lem 1 _) _ / 2 = artinGaloisDef_26 E (det_eq_lem_278 h) (em y).1 by
      simp [artinGaloisDef_26, matrix_linear_exists_lem, det_eq_lem_278, dotProduct, Finset.sum_div, em, div_mul_eq_mul_div]] at r1
    rw [map_mul, map_mul, artin_galois_eq_lem_6886 ν four_ne_zero (s1 h), artin_galois_eq_lem_6886 ν (by positivity) r1, one_mul, one_mul]
    exact hm h (Finset.mem_univ _)
  · obtain ⟨m', h⟩ := u4 ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)
    obtain ⟨c, e⟩ := core_arithmetic_eq_lem_20322 0 (m + (2 : ℤ) • (H : ℤ) • m')
    rw [← map_add, mul_smul, ← map_ne_zero ν] at h
    rw [zero_add, wittMvpolyPolyDef_84] at e
    refine ⟨(H : ℤ) • m', le_trans ?_ (mul_le_mul' (artin_galois_le_lem_1446 ν _ (c₀, c)) le_rfl)⟩
    rw [IsMvpolyPolyCoeffNeZeroPred, map_div₀, map_div₀, ← e, div_mul_div_cancel₀ h, div_self ((map_ne_zero ν).2 h0)]

end OptimalSubvarieties.MatrixLinearNs748.I
