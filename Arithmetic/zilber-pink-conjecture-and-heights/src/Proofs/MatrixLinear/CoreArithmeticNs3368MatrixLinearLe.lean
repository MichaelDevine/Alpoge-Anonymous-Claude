import Proofs.CoreArithmetic.CoreArithmeticNs3368MatrixLinearNs1586
import Proofs.MatrixLinear.LMatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3368
open Matrix Complex PureShimura.L
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 derivDef_10 ArtinGaloisStruct496 IsPolynomialRingsNeZeroPred40)

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y b b' : IsPolynomialRingsEqPred490 n ℝ} {N : Seminorm ℝ (IsPolynomialRingsEqPred490 n ℝ)} {t : CoreArithmeticNs1920 n ℝ}
theorem MatrixLinearNs1586.matrix_linear_le_lem_2338 (m : MatrixLinearNs1586 L y N) (h : y ∈ matrix_linear_nonempty_lem_12 L) (p : MatrixLinearNs2128 L y b) (l : N b ≤ 1 / 4) : b ∈ matrixLinearDef_486 L y ∧ N (absDef_232 L y b - y) ≤ 2 / 3 := by
  have q : (matrixMatrixDef_250 L y)ᵀ = matrixMatrixDef_250 L y := (matrix_linear_eq_lem_5762 h).1
  have k : b ∈ matrixLinearDef_486 L y := ⟨p, PosDef.of_dotProduct_mulVec_pos (show (matrixMatrixDef_250 L y * (1 - ad L ℝ b))ᵀ = _ by
    rw [mul_sub, mul_one, transpose_sub, transpose_mul, q, p.sym h]) fun v z => by
      have a := lt_of_not_ge fun o => z (m.z v o)
      have c := mul_le_mul_of_nonneg_left ((m.matrix_linear_le_of_matrix_lem_2 b v).trans (mul_le_mul_of_nonneg_right l a.le)) a.le
      rw [star_trivial, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, dotProduct_sub, ← m.sq]
      nlinarith [(abs_le.1 (m.cs v (ad L ℝ b *ᵥ v))).2]⟩
  have a := map_add_le_add N ((2 : ℝ) • ad L ℝ b *ᵥ y) (ad L ℝ b *ᵥ (absDef_232 L y b - y))
  rw [← eq_add_of_sub_eq (core_arithmetic_eq_lem_20642 k), map_smul_eq_mul, Real.norm_two, (m.pp b p).1] at a
  exact ⟨k, by linarith [(m.matrix_linear_le_of_matrix_lem_2 b (absDef_232 L y b - y)).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))]⟩
theorem MatrixLinearNs1586.IsSumZmodLePred8 (m : MatrixLinearNs1586 L y N) (h : y ∈ matrix_linear_nonempty_lem_12 L) (p : MatrixLinearNs2128 L y b) (l : N b ≤ 1 / 4) (p' : MatrixLinearNs2128 L y b') (l' : N b' ≤ 1 / 4) :
    N (b - b') ≤ N (absDef_232 L y b - absDef_232 L y b') ∧ N (absDef_232 L y b - absDef_232 L y b') ≤ 4 * N (b - b') := by
  obtain ⟨k', d'⟩ := m.matrix_linear_le_lem_2338 h p' l'
  have e : absDef_232 L y b - absDef_232 L y b' - ad L ℝ b *ᵥ (absDef_232 L y b - absDef_232 L y b') =
      (2 : ℝ) • ad L ℝ (b - b') *ᵥ y + ad L ℝ (b - b') *ᵥ (absDef_232 L y b' - y) := by
    have a := core_arithmetic_eq_lem_20642 (m.matrix_linear_le_lem_2338 h p l).1
    have a' := core_arithmetic_eq_lem_20642 k'
    simp only [matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub] at a a' ⊢
    linear_combination (norm := module) a - a'
  have a0 : N ((2 : ℝ) • ad L ℝ (b - b') *ᵥ y) = 2 * N (b - b') := by
    rw [map_smul_eq_mul, Real.norm_two, (m.pp _ (by rw [MatrixLinearNs2128, mulVec_sub, p, p', neg_sub_neg, neg_sub])).1]
  have a1 := (m.matrix_linear_le_of_matrix_lem_2 (b - b') _).trans (mul_le_mul_of_nonneg_left d' (apply_nonneg _ _))
  have a2 := (m.matrix_linear_le_of_matrix_lem_2 b (absDef_232 L y b - absDef_232 L y b')).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))
  generalize absDef_232 L y b - absDef_232 L y b' = u, (2 : ℝ) • ad L ℝ (b - b') *ᵥ y = v, ad L ℝ (b - b') *ᵥ (absDef_232 L y b' - y) = w at *
  have a3 := map_add_le_add N (v + w) (ad L ℝ b *ᵥ u)
  have polynomial_rings_le_lem_1128 := map_sub_le_add N (u - ad L ℝ b *ᵥ u) w
  rw [← eq_add_of_sub_eq e] at a3
  rw [sub_eq_of_eq_add e] at polynomial_rings_le_lem_1128
  constructor <;> linarith [map_add_le_add N v w, map_sub_le_add N u (ad L ℝ b *ᵥ u), apply_nonneg N (b - b')]
theorem matrix_linear_mem_lem_976 (a : MatrixLinearNs2814 L t) (e : t *ᵥ y = y) : t.map ofReal *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 L y b = Lie.IsMvpolyPolyMvpolyLePred2 L y (t *ᵥ b) := by
  rw [Lie.IsMvpolyPolyMvpolyLePred2, Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, Lie.matrix_linear_le_of_matrix_lem_2, mulVec_add, mulVec_smul, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, a.matrix_linear_le_of_matrix_lem_2, e]
theorem matrix_linear_eq_lem_11836 (a : MatrixLinearNs2814 L t) (e : t *ᵥ y = y) (k : b ∈ matrixLinearDef_486 L y) :
    (1 - ad L ℝ (t *ᵥ b)) *ᵥ t *ᵥ absDef_232 L y b = (1 + ad L ℝ (t *ᵥ b)) *ᵥ y := by
  have := congrArg (t *ᵥ ·) ((cont_iff_lem (z := y) k).1 rfl)
  simpa only [sub_mulVec, add_mulVec, one_mulVec, mulVec_sub, mulVec_add, a.matrix_linear_le_of_matrix_lem_2, e] using this
end

theorem dim {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : Module.finrank ℂ (LinearMap.eqLocus (D.pm y).mulVecLin .id) = W.deriv_eq_zero_lem D := by
  have h := matrix_linear_mem_lem_2604 hy
  let E : LinearMap.eqLocus (D.pm y).mulVecLin .id ≃ₗ[ℝ] D.pp y := {
    toFun := fun w => ⟨fun i => (w.1 i).re, (matrix_linear_iff_lem_1196 h).2 (core_arithmetic_exists_lem_258 (core_arithmetic_eq_lem_13404 h w.2)).1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun r w => Subtype.ext (funext fun i => smul_re r (w.1 i))
    invFun := fun b => ⟨Lie.IsMvpolyPolyMvpolyLePred2 D.L y b, matrix_linear_eq_lem_5052 (matrix_linear_eq_lem_12942 ((matrix_linear_iff_lem_1196 h).1 b.2))⟩
    left_inv := fun w => Subtype.ext (core_arithmetic_exists_lem_258 (core_arithmetic_eq_lem_13404 h w.2)).2
    right_inv := fun b => Subtype.ext (matrix_linear_mem_lem_1394 y b) }
  have a : _ = (ad D.L ℝ y).rank := (Module.finrank_mul_finrank ℝ ℂ _).trans E.finrank_eq
  obtain ⟨Y, -, -, e⟩ := (matrix_linear_eq_lem_10916 _ D.L _ D.mem).2.2.2.2.2.1 y hy
  have i := core_arithmetic_eq_lem_19690 (ad D.L ℝ Y)
  have r := congrArg (fun z => (ad D.L ℝ z).rank) e
  simp only [(core_arithmetic_mem_lem_320 Y).matrix_linear_eq_lem_11628 i, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse i),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)] at r
  rw [finrank_real_complex, r] at a
  rw [W.deriv_eq_zero_lem, matrixLinearDef_510, ← a, Nat.mul_div_cancel_left _ two_pos]

theorem artin_galois_eq_lem_5994 (combinatoricsGraphDef_234 : ArtinGaloisStruct496) : IsPolynomialRingsNeZeroPred40 := fun n => ⟨32 * (16 * (n + 1)) ^ 2, by positivity, fun D hn t y ⟨r, _, ty, hy⟩ => by
  have h := matrix_linear_mem_lem_2604 hy
  obtain ⟨N, m⟩ := core_arithmetic_exists_lem_162 h
  obtain ⟨β₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := IsNormAbsLtPred (matrix_linear_eq_lem_5762 h) (LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id)
  refine ⟨_, (Submodule.finrank_mono (inf_le_left (b := LinearMap.eqLocus (t.map ofReal).mulVecLin .id))).trans (dim hy).le,
    fun o => Eq.trans (by rw [inf_eq_left.2 fun v _ => by simp [o]]) (dim hy), ?_⟩
  replace mvpoly_poly_eq_lem_1986 : ∀ ξ, ξ ∈ Set.range β₀ ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := mvpoly_poly_eq_lem_1986
  generalize Module.finrank ℂ ↥(LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id) = d
    at β₀ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * (n + 1) := ⟨_, rfl⟩
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have K0 : 16 ≤ K := by linarith
  have K1 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have c0 : ((32 * (16 * (n + 1)) ^ 2 : ℕ) : ℝ) = 32 * K ^ 2 := by rw [hK]; push_cast; rfl
  obtain ⟨β, hβ⟩ : ∃ β : (Fin d → ℂ) →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ a, β ((K : ℂ) • a) = β₀ a := ⟨(K : ℂ)⁻¹ • β₀, fun a => by
    rw [ContinuousLinearMap.smul_apply, map_smul, inv_smul_smul₀ K1]⟩
  have polynomial_rings_eq_lem_3886 : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := fun ξ => Iff.trans
    ⟨fun ⟨a, e⟩ => ⟨(K : ℂ)⁻¹ • a, by rw [← hβ, smul_inv_smul₀ K1, e]⟩, fun ⟨a, e⟩ => ⟨_, (hβ a).trans e⟩⟩ (mvpoly_poly_eq_lem_1986 ξ)
  obtain ⟨R, MatrixLinearNs1918, ArtinGaloisNs1956⟩ : ∃ R : (Fin d → ℂ) →+ IsPolynomialRingsEqPred490 D.n ℝ, (∀ a, MatrixLinearNs2128 D.L y (R a)) ∧ ∀ a, Lie.IsMvpolyPolyMvpolyLePred2 D.L y (R a) = β a :=
    ⟨AddMonoidHom.mk' (fun a i => (β a i).re) fun a b => by rw [map_add]; rfl,
      forall_and.1 fun a => core_arithmetic_exists_lem_258 (core_arithmetic_eq_lem_13404 h ((polynomial_rings_eq_lem_3886 _).1 ⟨a, rfl⟩).1)⟩
  have xj : ∀ {a b}, Lie.IsMvpolyPolyMvpolyLePred2 D.L y a = Lie.IsMvpolyPolyMvpolyLePred2 D.L y b → a = b := fun {a b} e => by rw [← matrix_linear_mem_lem_1394 y a, e, matrix_linear_mem_lem_1394]
  have ArtinGaloisNs2232 : ∀ a, ‖a‖ ^ 2 ≤ 2 * K ^ 2 * N (R a) ^ 2 ∧ 16 * N (R a) ≤ ‖a‖ := fun a => by
    obtain ⟨a, rfl⟩ : ∃ a', a = (K : ℂ) • a' := ⟨_, (smul_inv_smul₀ K1 a).symm⟩
    obtain ⟨p, q⟩ := polynomial_rings_eq_lem_4406 a
    rw [← hβ, ← ArtinGaloisNs1956, m.IsMvpolyPolyMvpolyLePred2 h (MatrixLinearNs1918 _)] at p q
    rw [norm_smul, Complex.norm_of_nonneg (by linarith)]
    have l : 128 * (D.n : ℝ) ≤ K ^ 2 := by nlinarith [(Nat.cast_le (α := ℝ)).2 hn]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg K)],
      core_arithmetic_le_lem_4928 (by nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg ‖a‖)])⟩
  have ArtinGaloisNs1226 : ∀ a ∈ Metric.ball 0 1, N (R a) ≤ 1 / 4 := fun a ha => by linarith [(ArtinGaloisNs2232 a).2, mem_ball_zero_iff.1 ha]
  refine ⟨β, fun a => absDef_232 D.L y (R a), polynomial_rings_eq_lem_3886, fun a ha => ?_, ⟨by rw [map_zero]; exact (matrix_linear_mem_lem_954 h).2.symm, fun x hx l => ?_⟩,
    fun a ha => ?_⟩
  · obtain ⟨k, d1⟩ := m.matrix_linear_le_lem_2338 h (MatrixLinearNs1918 a) (ArtinGaloisNs1226 a ha)
    have hx := (matrix_linear_eq_lem_9360 hy k).1
    have e := matrix_linear_eq_lem_11836 r.1.2 ty k
    rw [xj ((matrix_linear_mem_lem_976 r.1.2 ty).symm.trans ((ArtinGaloisNs1956 a).symm ▸ ((polynomial_rings_eq_lem_3886 _).1 ⟨a, rfl⟩).2))] at e
    refine ⟨⟨hx, (cont_iff_lem k).2 e⟩, (matrix_linear_eq_lem_3852 h k).trans (ArtinGaloisNs1956 a), fun b hb => ?_⟩
    obtain ⟨l1, sqrtNormIntegralDef⟩ := m.IsSumZmodLePred8 h (MatrixLinearNs1918 b) (ArtinGaloisNs1226 b hb) (MatrixLinearNs1918 a) (ArtinGaloisNs1226 a ha)
    obtain ⟨core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := ArtinGaloisNs2232 (b - a)
    obtain ⟨N', m'⟩ := core_arithmetic_exists_lem_162 (matrix_linear_mem_lem_2604 hx)
    have s : N' (y - absDef_232 D.L y (R a)) ≤ 1 := (core_arithmetic_le_lem_4928 ((m'.sq _).trans (((combinatoricsGraphDef_234 D y hy).2.2.1 _ hx).2.2.1.symm.trans
      (m.sq _).symm)).le).trans (by linarith)
    have u := (m.val_mem_lem (absDef_232 D.L y (R a)) (absDef_232 D.L y (R b) - absDef_232 D.L y (R a))).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show _ ≤ (2 : ℝ) by linarith) 4) (pow_le_pow_left₀ (apply_nonneg _ _) sqrtNormIntegralDef 2) (sq_nonneg _) (by positivity))
    have v := (pow_le_pow_left₀ (apply_nonneg _ _) l1 2).trans ((m.sq _).trans_le ((m'.val_mem_lem y _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) by linarith) 4) (sq_nonneg _))))
    rw [← map_sub] at u v
    rw [← m'.sq] at u
    rw [c0, norm_sub_rev, show derivDef_10 D _ _ = _ from (m'.sq _).symm]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg K)],
      by nlinarith [pow_le_pow_left₀ (by positivity) core_arithmetic_le_lem_2090 2]⟩
  · obtain ⟨b, k, rfl⟩ := core_arithmetic_exists_lem_338 hx.1 hy
    rw [c0, show derivDef_10 D _ _ = _ from (m.sq _).symm] at l
    have d0 := apply_nonneg N (absDef_232 D.L y b - y)
    have d1 : N (absDef_232 D.L y b - y) ≤ 1 := core_arithmetic_le_lem_4928 (by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ K ^ 2 by nlinarith) (sq_nonneg
                             (N (absDef_232 D.L y b - y)))])
    have tb : t *ᵥ b = b := sub_eq_zero.1 (m.z _ (by
      have e := matrix_linear_eq_lem_11836 r.1.2 ty k
      have e' := (cont_iff_lem (z := y) k).1 rfl
      have p : MatrixLinearNs2128 D.L y (t *ᵥ b) := by
        have := congrArg (t *ᵥ ·) (matrix_linear_iff_lem_1210.1 k.1)
        simp only [MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 r.1.2, ty, mulVec_neg] at this
        exact matrix_linear_iff_lem_1210.2 this
      have a := m.matrix_linear_le_of_matrix_lem_2 (t *ᵥ b - b) (absDef_232 D.L y b - y)
      rw [show ad D.L ℝ (t *ᵥ b - b) *ᵥ (absDef_232 D.L y b - y) = (-2 : ℝ) • ad D.L ℝ (t *ᵥ b - b) *ᵥ y by
        simp only [hx.2, matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub, add_mulVec, one_mulVec] at e e' ⊢
        linear_combination (norm := module) e' - e, map_smul_eq_mul, norm_neg, Real.norm_two,
        (m.pp _ (by rw [MatrixLinearNs2128, mulVec_sub, p, k.1, neg_sub_neg, neg_sub])).1] at a
      nlinarith [apply_nonneg N (t *ᵥ b - b)]))
    obtain ⟨a, e⟩ := (polynomial_rings_eq_lem_3886 _).2 ⟨matrix_linear_eq_lem_5052 (matrix_linear_eq_lem_12942 k.1), by rw [matrix_linear_mem_lem_976 r.1.2 ty, tb]⟩
    obtain rfl := xj ((ArtinGaloisNs1956 a).trans e)
    refine ⟨a, mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one ((ArtinGaloisNs2232 a).1.trans_lt ?_)), rfl⟩
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) (m.IsMvpolyPolyCardExistsPred10 h k).2 2) (sq_nonneg K),
      mul_nonneg (sq_nonneg K) (sq_nonneg (N (absDef_232 D.L y (R a) - y)))]
  · have e := matrix_linear_eq_lem_11836 (matrix_linear_eq_lem_8440 h.1) matrix_eq_lem_2460 (m.matrix_linear_le_lem_2338 h (MatrixLinearNs1918 a) (ArtinGaloisNs1226 a ha)).1
    rw [MatrixLinearNs1918 a, ← map_neg] at e
    exact ((cont_iff_lem (m.matrix_linear_le_lem_2338 h (MatrixLinearNs1918 _) (ArtinGaloisNs1226 _ (by simpa using ha))).1).2 e).symm⟩
end PureShimura.CoreArithmeticNs3368
