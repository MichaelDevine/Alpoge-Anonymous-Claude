import Proofs.MatrixLinear.PolynomialRingsNs1828MatrixLinearLt
import Proofs.MatrixLinear.MatrixLinearNs744MatrixLinearEventually
import Proofs.ComplexAnalytic.QMatrixEq2484

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
open Matrix Complex Filter Topology Metric PureShimura.E.MatrixLinearNs1720 PureShimura.Z.ConvexMeasureSitesNs PureShimura.MatrixLinearNs826.K
open PureShimura.L (artinGaloisDef_1108 matrix_eq_lem_940 matrix_linear_eq_lem_8980 matrix_eq_lem_1670 matrix_linear_eq_lem_10916 submodule_eq_lem_448 card_abs_eq_lem_4 matrix_linear_eq_lem_10740)
open PureShimura.E (CoreArithmeticNs1252 ArtinGaloisNs2082 core_arithmetic_eq_lem_218)
open PureShimura.PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
open PureShimura.H (matrix_linear_eq_lem_120)
open PureShimura.MatrixLinearNs806 (matrix_linear_eq_lem_4446 ConvexMeasureGenNs)
open PureShimura.CombinatoricsGraphNs1064 (IsDiffAbsExistsPred CoreArithmeticNs1730)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
variable {l M N N' : ℕ} {D : PolynomialRingsNs280} {α β : CoreArithmeticNs1920 D.n ℚ} {γ γ' : matrixLinearDef_768 D.n} {B T W : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {g : CoreArithmeticNs1920 D.n ℝ} {U : MatrixLinearNs1520 D.n}
  {b y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem IsCoreArithmeticExistsPred22 (ir : D.IsMvpolyPolyEqZeroPred22 B) (m : b ∈ B) (mvpoly_poly_eq_lem_126 : B ⊆ D.X) {𝒞 : Set (Set (IsPolynomialRingsEqPred490 D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 Y) (h : ∀ f ∈ D.IsNormAbsExistsPred8, (∀ x ∈ ⋃₀ 𝒞, f x = 0) → ∀ x ∈ B, f x = 0) :
    ∃ Y ∈ 𝒞, B ⊆ Y := by
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact absurd (h 1 (CoreArithmeticNs3660 D).one_mem (by simp) b m) one_ne_zero
  | @insert Y 𝒞 _ _ ih =>
    by_cases s : B ⊆ Y
    · exact ⟨Y, Set.mem_insert _ _, s⟩
    obtain ⟨x, p, q⟩ := Set.not_subset.1 s
    obtain ⟨f', a, c, d⟩ := (closed_iff_lem.1 (cl Y (Set.mem_insert _ _))).2 x (mvpoly_poly_eq_lem_126 p) q
    exact (ih (fun Z u => cl Z (Set.mem_insert_of_mem _ u)) fun f u v => (ir f' f a.1 u.1 (h _ ((CoreArithmeticNs3660 D).mul_mem a u) fun x w =>
      mul_eq_zero.2 (((Set.sUnion_insert _ _).le w).imp (c x) (v x)))).resolve_left fun z => d (z x p)).imp
        fun Z u => ⟨Set.mem_insert_of_mem _ u.1, u.2⟩
def tac_step_34 (T : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {x ∈ D.X | ∀ f ∈ {f ∈ D.IsNormAbsExistsPred8 | ∀ y ∈ T, f y = 0}, f x = 0}
theorem matrix_linear_mem_lem_338 (h : y ∈ D.X) (m : y ∈ T) : y ∈ tac_step_34 T := ⟨h, fun _ a => a.2 y m⟩
theorem matrix_linear_subset_lem_46 (h : MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 W) (s : T ⊆ W) : tac_step_34 T ⊆ W := fun x m => by_contra fun n =>
  let ⟨f, a, b, c⟩ := (closed_iff_lem.1 h).2 x m.1 n; c (m.2 f ⟨a, fun y u => b y (s u)⟩)
theorem matrix_linear_eq_of_abs_lem_2 (h : MatrixLinearNs2372.F.Closed2 D.X {f | ∃ k, D.ArtinGaloisNs1316 N k f} W) : ConvexMeasureGenNs D N W := by
  obtain ⟨a, c⟩ := closed_iff_lem.1 h
  refine ⟨closed_iff_lem.2 ⟨a, fun y m n => (c y m n).imp fun f e => ⟨e.1.choose_spec.1, e.2⟩⟩, Set.Subset.antisymm ?_ fun _ => artin_galois_mem_lem_1248⟩
  rintro _ ⟨γ, u, y, m, rfl⟩
  by_contra n
  obtain ⟨f, ⟨k, p⟩, q, r⟩ := c _ (polynomial_rings_mem_lem_224 u (a m)) n
  exact r (polynomial_rings_eq_zero_lem_46 (Γ := D.core_arithmetic_eq_of_matrix_lem_476 N) p a q _ ⟨γ, u, y, m, rfl⟩)
theorem matrix_linear_mem_lem_970 (h : B ⊆ D.X) : abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 N) B ⊆ D.X := by rintro _ ⟨γ, u, y, m, rfl⟩; exact polynomial_rings_mem_lem_224 u (h m)
theorem matrix_linear_mem_lem_870 (u : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (m : y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 N) B) : arithmeticAction γ y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 N) B :=
  let ⟨δ, v, x, p, e⟩ := m; ⟨γ * δ, mul_mem u v, x, p, by rw [e, core_arithmetic_eq_lem_24950]⟩
theorem matrix_eq_lem_412 : (submoduleDef_162 γ * α * submoduleDef_162 γ')⁻¹ = submoduleDef_162 γ'⁻¹ * α⁻¹ * submoduleDef_162 γ⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, show (submoduleDef_162 γ)⁻¹ = submoduleDef_162 γ⁻¹ from inv_eq_right_inv (matrix_linear_eq_lem_8980 γ).1,
    show (submoduleDef_162 γ')⁻¹ = submoduleDef_162 γ'⁻¹ from inv_eq_right_inv (matrix_linear_eq_lem_8980 γ').1]
theorem matrix_linear_eq_lem_10232 (γ γ' : matrixLinearDef_768 D.n) (h : CoreArithmeticNs3878 N α) : CoreArithmeticNs3878 N (submoduleDef_162 γ * α * submoduleDef_162 γ') := by
  obtain ⟨MatrixLinearNs996, d, A, A', a, a'⟩ := h
  have k : ∀ (γ γ' : matrixLinearDef_768 D.n) {A α}, matrixMatrixDef_106 A = (N : ℚ) • α → matrixMatrixDef_106 (γ.1 * A * γ'.1) = (N : ℚ) • (submoduleDef_162 γ * α * submoduleDef_162 γ') := fun γ γ' A α e => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← e]
    exact (map_mul (matrixMatrixDef_208 _) _ _).trans (congrArg (· * _) (map_mul (matrixMatrixDef_208 _) _ _))
  have z : ∀ γ : matrixLinearDef_768 D.n, (submoduleDef_162 γ).det ≠ 0 := fun γ => (isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 γ).1).ne_zero
  exact ⟨MatrixLinearNs996, by rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero (z γ) d) (z γ'), _, _, k γ γ' a,
    (k γ'⁻¹ γ⁻¹ a').trans (congrArg _ matrix_eq_lem_412.symm)⟩
theorem matrix_linear_eq_lem_3958 (i : D.MatrixLinearNs62 D α) (U : MatrixLinearNs1520 D.n) : (U.map α⁻¹.mulVecLin).map α.mulVecLin = U ∧
    (U.map α.mulVecLin).map α⁻¹.mulVecLin = U := by
  simp only [← Submodule.map_comp, ← mulVecLin_mul, mul_nonsing_inv _ (det_mem_lem_28 i), nonsing_inv_mul _ (det_mem_lem_28 i),
    mulVecLin_one, Submodule.map_id, and_self]
theorem mvpoly_poly_det_exists_lem_6 (i : D.MatrixLinearNs62 D α) : (U.map α.mulVecLin = ⊥ → U = ⊥) ∧ (U.map α.mulVecLin = ⊤ → U = ⊤) :=
  ⟨fun e => by rw [← (matrix_linear_eq_lem_3958 i U).2, e, Submodule.map_bot], fun e => top_unique (by
    rw [← (matrix_linear_eq_lem_3958 i U).2, e]; exact (matrix_linear_eq_lem_3958 i ⊤).2.ge.trans (Submodule.map_mono le_top))⟩
section
variable [Fact l.Prime] {ε : CoreArithmeticNs1920 D.n ℚ_[l]} {j : ℕ}
theorem matrix_linear_eq_lem_1514 {A A' : Set (CoreArithmeticNs1920 D.n ℚ)} (h : ConvexMeasureCalculusNs (l := l) A') (k : ∀ α ∈ A, ∃ γ γ', submoduleDef_162 γ * α * submoduleDef_162 γ' ∈ A') : ConvexMeasureCalculusNs (l := l) A :=
  h.imp fun j a α m => by
    obtain ⟨γ, γ', e⟩ := k α m
    have := matrix_linear_eq_lem_10232 γ⁻¹ γ'⁻¹ (a _ e)
    rwa [mul_assoc, mul_assoc _ (submoduleDef_162 γ'), show submoduleDef_162 γ' * submoduleDef_162 γ'⁻¹ = 1 from (matrix_linear_eq_lem_8980 γ').1, mul_one, ← mul_assoc,
      show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (matrix_linear_eq_lem_8980 γ).2, one_mul] at this
theorem norm_le_lem_946 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ j)) : ‖coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 γ) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j ∧ ‖coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 γ)‖ ≤ 1 := by
  have z : ∀ A : CoreArithmeticNs1920 D.n ℤ, ‖coeff_deg_sum_mem_lem ℚ_[l] (matrixMatrixDef_208 _ A)‖ ≤ 1 := fun A => (norm_le_lem_1184 zero_le_one).2 fun p q =>
    (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  obtain ⟨_, ⟨S, rfl⟩, e⟩ := core_arithmetic_exists_lem_1254 (MatrixLinearNs806.core_arithmetic_eq_lem_21510 (dvd_mul_left _ M) (core_arithmetic_mem_lem_1012 h))
  refine ⟨?_, z _⟩
  rw [show submoduleDef_162 γ = _ from e, map_add, map_one, add_sub_cancel_left, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Nat.cast_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (z S)
theorem prime_mem_lem_14 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ j)) (h' : γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ j)) (a : α ∈ CoreArithmeticNs1252 D l M) : submoduleDef_162 γ * α * submoduleDef_162 γ' ∈ CoreArithmeticNs1252 D l M :=
  matrix_linear_eq_lem_7206 (matrix_linear_eq_lem_7206 (matrix_linear_mem_lem_1630 (Fact.out : l.Prime).pos (MatrixLinearNs806.core_arithmetic_le_lem_6248 (dvd_mul_right _ _) h)) a)
    (matrix_linear_mem_lem_1630 (Fact.out : l.Prime).pos (MatrixLinearNs806.core_arithmetic_le_lem_6248 (dvd_mul_right _ _) h'))
theorem matrix_linear_mem_lem_672 (p : CoreArithmeticNs226 D ε) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1))) (h' : γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1))) (a : α ∈ absDef_370 D M ε) :
    submoduleDef_162 γ * α * submoduleDef_162 γ' ∈ absDef_370 D M ε := by
  have e1 := (norm_le_lem_1184 zero_le_one).2 p.2
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1)), ∀ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1)), ∀ α, ArtinGaloisNs2372 1 (ε + (1 - ε) * core_arithmetic_eq_lem_218 α) →
      ArtinGaloisNs2372 1 (ε + (1 - ε) * core_arithmetic_eq_lem_218 (submoduleDef_162 γ * α * submoduleDef_162 γ')) := fun γ h γ' h' α a => by
    obtain ⟨n1, polynomial_rings_not_lem_24⟩ := norm_le_lem_946 h
    obtain ⟨convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := norm_le_lem_946 (inv_mem h)
    have i : coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 γ) * coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 γ⁻¹) = 1 := by rw [← map_mul, show submoduleDef_162 γ * submoduleDef_162 γ⁻¹ = 1 from (matrix_linear_eq_lem_8980 γ).1, map_one]
    have hm : L.MatrixLinearNs2814 D.L (coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 γ)) := matrix_eq_lem_1494 _ (core_arithmetic_mem_lem_410 h).2.2.1
    change ArtinGaloisNs2372 1 (ε + (1 - ε) * coeff_deg_sum_mem_lem ℚ_[l] _)
    rw [map_mul, map_mul]
    generalize coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 γ) = G, coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 γ⁻¹) = G' at n1 polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 i hm
    have i' := mul_eq_one_comm.1 i
    have c := MatrixLinearNs826.MatrixLinearNs1796.LinearRecurrenceNs142.matrix_linear_mem_lem_14 (D := D) (S := ε) (T := G' * ε * G) (fun x => (p.1.2.1 x).symm) fun x => by
      rw [mul_assoc (G' * ε), hm x, ← mul_assoc (G' * ε), mul_assoc G' ε (ad _ _ _), p.1.2.1, ← mul_assoc G', hm.core_arithmetic_eq_lem_90 i,
        mulVec_mulVec, i', one_mulVec]
      simp only [mul_assoc]
    have s : G' * ε * G * (G' * ε * G) = G' * ε * G := by
      rw [mul_assoc _ G, ← mul_assoc G, ← mul_assoc G, i, one_mul, ← mul_assoc, mul_assoc G', p.1.1]
    have d : ‖ε - G' * ε * G‖ < 1 := by
      rw [show ε - G' * ε * G = -((G' - 1) * ε + G' * (ε * (G - 1))) by noncomm_ring, norm_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt ((max_le ((norm_sum_eq_lem_28 e1 _).trans convexMeasureDef_106) ((matrixLinearDef_216 polynomial_rings_le_lem_1608 _).trans
        ((matrixLinearDef_216 e1 _).trans n1))).trans_lt (pow_lt_one₀ (norm_nonneg _) matrixDef_4 j.succ_ne_zero))
    have z : ε = G' * ε * G := by
      generalize G' * ε * G = ε' at c s d
      have := norm_le_lem_446 (w := -((ε - ε') * (ε - ε'))) (by rw [norm_neg]; exact (matrixLinearDef_216 d.le _).trans_lt d) (ε - ε')
      rw [show (ε - ε') * (ε - ε') = ε - ε * ε' - ε * ε' + ε' by rw [mul_sub, sub_mul, sub_mul, p.1.1, s, ← c]; abel,
        show -(ε - ε * ε' - ε * ε' + ε') * (ε - ε') = -(ε - ε') by
          simp only [neg_mul, mul_sub, sub_mul, add_mul, mul_assoc, p.1.1, s, ← c]
          rw [← mul_assoc, p.1.1]; abel, add_neg_cancel, norm_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have z' : ε * G = G * ε := (congrArg (G * ·) z).symm ▸ by
      beta_reduce
      rw [← mul_assoc, ← mul_assoc, i, one_mul]
    rw [show (1 - ε) * (G * coeff_deg_sum_mem_lem ℚ_[l] α * coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 γ')) = G * ((ε + (1 - ε) * coeff_deg_sum_mem_lem ℚ_[l] α + -ε) * coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 γ')) by
      rw [add_neg_cancel_comm]; simp only [← mul_assoc, sub_mul, mul_sub, one_mul, mul_one, z']]
    exact (norm_le_lem_1184 zero_le_one).1 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 ((matrixLinearDef_216 polynomial_rings_not_lem_24 _).trans ((norm_sum_eq_lem_28 (norm_le_lem_946 h').2 _).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_le_lem_1184 zero_le_one).2 a) ((norm_neg _).trans_le e1)))))))
  exact ⟨prime_mem_lem_14 h h' a.1, k γ h γ' h' α a.2.1, by rw [matrix_eq_lem_412]; exact k _ (inv_mem h') _ (inv_mem h) _ a.2.2⟩
theorem matrix_linear_eq_lem_10716 (p : CoreArithmeticNs226 D ε) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1))) (m : y ∈ D.X) (a : GeneralPosition D M ε (arithmeticAction γ y)) : GeneralPosition D M ε y :=
  ⟨m, matrix_linear_eq_lem_1514 a.2.1 fun α u => ⟨γ, γ⁻¹, matrix_linear_mem_lem_672 p h (inv_mem h) u.1, show matrix_linear_eq_lem_120 D _ _ = _ by
    rw [submodule_eq_lem_418, submodule_eq_lem_418, core_arithmetic_mem_lem_614, core_arithmetic_mem_lem_614, matrix_linear_eq_lem_4446, show matrix_linear_eq_lem_120 D α y = y from u.2]⟩, fun U t n n' => matrix_linear_eq_lem_1514 (a.2.2 _
      (core_arithmetic_mem_lem_614 γ y ▸ (matrix_linear_eq_lem_10740 D D _ U y (core_arithmetic_mem_lem_410 h) t.1).2.2.2.2 t) (mt (mvpoly_poly_det_exists_lem_6 (core_arithmetic_mem_lem_410 h)).1 n) (mt (mvpoly_poly_det_exists_lem_6 (core_arithmetic_mem_lem_410 h)).2 n'))
    fun α u => ⟨γ, γ⁻¹, matrix_linear_mem_lem_672 p h (inv_mem h) u.1, by
      rw [← Submodule.map_comp, ← mulVecLin_mul, mul_assoc, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (matrix_linear_eq_lem_8980 γ).2, mul_one, mulVecLin_mul,
        Submodule.map_comp, u.2]⟩⟩
theorem matrix_linear_exists_of_submodule_coprime_lem (c : M.Coprime l) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M * l ^ j) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ
    {A | ∃ γ, (γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ j) ∧ ∀ y ∈ B, arithmeticAction γ y ∈ B) ∧ A = matrixMatrixDef_106 γ.1 - 1}) :
    ∃ j₀, ∀ i, abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + j₀))) B ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ i)) B := by
  have le : Subgroup.closure {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ j) | ∀ y ∈ B, arithmeticAction γ y ∈ B} ≤ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ j) :=
    (Subgroup.closure_le _).2 fun _ a => a.1
  obtain ⟨ε, e, H⟩ := E.MatrixLinearNs1604.val_lt_lem_294 D l _ (le.trans (MatrixLinearNs806.core_arithmetic_le_lem_6248 LinearRecurrenceNs110)) fun x => Submodule.span_mono
    (fun A => Exists.imp fun γ => And.imp_left fun a => Subgroup.subset_closure a) (s x)
  obtain ⟨j₀, h0⟩ := (matrixLinearDef_60 (l := l) (‖(l : ℚ_[l])‖ ^ j) e).exists
  refine ⟨j₀, fun i => ?_⟩
  haveI : NeZero (M * l ^ i) := ⟨mul_ne_zero M0.ne' (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)⟩
  have st : ∀ γ ∈ Subgroup.closure {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ j) | ∀ y ∈ B, arithmeticAction γ y ∈ B}, ∀ y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ i)) B,
      arithmeticAction γ y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ i)) B := fun γ a => by
    induction a using Subgroup.closure_induction with
    | mem γ a =>
      rintro _ ⟨δ, u, y, m, rfl⟩
      exact ⟨_, polynomial_rings_mem_lem_108 a.1 u, _, a.2 y m, by rw [← core_arithmetic_eq_lem_24950, ← core_arithmetic_eq_lem_24950, inv_mul_cancel_right]⟩
    | one => exact fun y m => by rwa [core_arithmetic_eq_lem_248]
    | mul γ δ _ _ p q => exact fun y m => by rw [core_arithmetic_eq_lem_24950]; exact p _ (q y m)
    | inv γ a p =>
      obtain ⟨r, abelianHeightsDef_526, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite
        (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom γ))
      rw [← map_pow, ← map_one (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom)] at hr
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero abelianHeightsDef_526.ne'
      intro y m
      rw [show γ⁻¹ = (γ ^ (r + 1))⁻¹ * γ ^ r by group, core_arithmetic_eq_lem_24950]
      refine matrix_linear_mem_lem_870 (inv_mem (core_arithmetic_exists_lem_1084 (pow_mem (le a) _) (MatrixLinearNs806.matrix_norm_iff_of_prime_lem.2 (congrArg Units.val hr)))) ?_
      clear hr abelianHeightsDef_526
      induction r with
      | zero => rwa [pow_zero, core_arithmetic_eq_lem_248]
      | succ r ih => rw [pow_succ', core_arithmetic_eq_lem_24950]; exact p _ ih
  rintro _ ⟨δ, u, y, m, rfl⟩
  obtain ⟨γ, a, d⟩ := H (coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 δ)) ⟨(δ.isUnit.map (matrixMatrixDef_208 _)).map _, matrix_eq_lem_1494 _ (core_arithmetic_mem_lem_410 u).2.2.1⟩ ((matrix_norm_iff_lem e).1
    ((norm_le_lem_946 u).1.trans_lt (by rwa [pow_add, mul_comm]))) _ (pow_pos (abelianHeightsDef_526 (l := l)) i)
  rw [← inv_mul_cancel_right δ γ, core_arithmetic_eq_lem_24950]
  refine matrix_linear_mem_lem_870 ((core_arithmetic_iff_lem_334 (val_le_lem_266 u) (val_le_lem_266 (le a))).2 (MatrixLinearNs806.matrix_eq_lem_450 fun p q => ?_)) (st γ a y (artin_galois_mem_lem_1248 m))
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (Nat.isCoprime_iff_coprime.2 c).pow_right.mul_dvd (MatrixLinearNs806.core_arithmetic_dvd_lem_168 (MatrixLinearNs806.core_arithmetic_eq_lem_21510 (dvd_mul_right _ _) (core_arithmetic_mem_lem_1012 (le a)))
    (MatrixLinearNs806.matrix_eq_lem_450 (MatrixLinearNs806.core_arithmetic_eq_lem_21510 (dvd_mul_right _ _) (core_arithmetic_mem_lem_1012 u))) p q) (val_iff_lem_160 (le_of_eq_of_le (congrArg norm ((Int.cast_sub _ _).trans
      (congrArg₂ _ (Rat.cast_intCast _).symm (Rat.cast_intCast _).symm))) (d p q).le))
end

variable (cn : IsDiffAbsExistsPred) (c : ComplexAnalyticNs30 D)
include c
theorem abs_mem_lem_424 (a : CoreArithmeticNs1730 D g) (h : MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 W) : MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 {x ∈ D.X | g *ᵥ x ∈ W} :=
  closed_iff_lem.2 ⟨fun _ m => m.1, fun y m n => let ⟨_, p, q, r⟩ := (closed_iff_lem.1 h).2 _ (a.2 y m) fun z => n ⟨m, z⟩
    ⟨_, core_arithmetic_mem_lem_486 matrix_linear_eq_lem_10916 submodule_eq_lem_448 c a p, fun x u => q _ u.2, r⟩⟩
theorem matrix_linear_mem_lem_1076 {T' : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (a : CoreArithmeticNs1730 D g) (h : ∀ y ∈ T, g *ᵥ y ∈ tac_step_34 T') (m : y ∈ tac_step_34 T) : g *ᵥ y ∈ tac_step_34 T' :=
  ⟨a.2 y m.1, fun f p => m.2 _ ⟨core_arithmetic_mem_lem_486 matrix_linear_eq_lem_10916 submodule_eq_lem_448 c a p.1, fun x u => (h x u).2 f p⟩⟩
include cn
theorem matrix_linear_eq_lem_12094 (h : B ⊆ D.X) : ConvexMeasureGenNs D N (tac_step_34 (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 N) B)) := ⟨⟨_, fun _ a => a.1, rfl⟩, Set.Subset.antisymm (by
  rintro _ ⟨γ, u, y, m, rfl⟩
  exact matrix_linear_mem_lem_1076 c (det_eq_lem_310 cn u) (fun x v => matrix_linear_mem_lem_338 (polynomial_rings_mem_lem_224 u (matrix_linear_mem_lem_970 h v)) (matrix_linear_mem_lem_870 u v)) m) fun _ => artin_galois_mem_lem_1248⟩
theorem matrix_linear_eq_lem_9856 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (h : D.ArtinGaloisNs1668 U y) : MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 (D.submoduleAbsDef U y) := closed_iff_lem.2 ⟨fun _ m => m.1, fun x m n => by
  have e := (core_arithmetic_le_lem_6338 D U y h).2.2.2.2.2.1
  obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem (mt (e x m).2 n)
  refine ⟨fun x => φ (D.co y x), ?_, fun x u => q ((e x u.1).1 u), p⟩
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.PolynomialRingsNs1000.combinatorics_graph_exists_lem_284 h.1
  obtain ⟨C, _, IsMvpolyPolyCardExistsPred10, -⟩ := (cn D).2.2.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] ℂ, ∀ v, μ v = φ (a.map ofReal *ᵥ v) :=
    ⟨(φ ∘ₗ (a.map ofReal).mulVecLin).toContinuousLinearMap, fun _ => rfl⟩
  exact CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 (core_arithmetic_mem_lem_486 matrix_linear_eq_lem_10916 submodule_eq_lem_448 c r' (f := fun x => μ (D.co D.y₀ x)) ⟨⟨μ, μ.differentiableOn, fun _ _ => rfl⟩,
    ‖μ‖ * C, 0, fun x m => by rw [pow_zero, mul_one]; exact μ.le_opNorm_of_le (IsMvpolyPolyCardExistsPred10 x m).2.2.2.2⟩) fun x m => by
      beta_reduce
      rw [hμ, ← ArtinGaloisNs2080.Q.matrix_linear_eq_lem_9674 r.1, mulVec_mulVec x, u, one_mulVec]⟩
theorem matrix_linear_exists_lem_124 (MatrixLinearNs996 : 0 < N') (ir : D.IsMvpolyPolyEqZeroPred22 B) (m : b ∈ B) (mvpoly_poly_eq_lem_126 : B ⊆ D.X) (a : CoreArithmeticNs1730 D g) (cl : ConvexMeasureGenNs D N' W)
    (h : ∀ x ∈ B, g *ᵥ x ∈ tac_step_34 (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 N) W)) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ∀ x ∈ B, arithmeticAction γ (g *ᵥ x) ∈ W := by
  obtain ⟨Q, _, r, r1, r2, -⟩ := artin_galois_prop_lem_1718 MatrixLinearNs996 le_rfl (le_refl (D.core_arithmetic_eq_of_matrix_lem_476 N))
  have a' := ((cn D).2.1 g a).1
  obtain ⟨_, ⟨q, rfl⟩, s⟩ := IsCoreArithmeticExistsPred22 ir m mvpoly_poly_eq_lem_126 (Set.finite_range fun q => {x ∈ D.X | g *ᵥ x ∈ {x ∈ D.X | artinGaloisDef_1108 ℝ (r q) *ᵥ x ∈ W}})
    (Set.forall_mem_range.2 fun q => abs_mem_lem_424 c a (abs_mem_lem_424 c (det_eq_lem_310 cn (r1 q)) cl.1)) fun f p z x u => by
      have := (h x u).2 _ ⟨core_arithmetic_mem_lem_486 matrix_linear_eq_lem_10916 submodule_eq_lem_448 c a' p, fun y v => z _ (by
        have artinGaloisDef_632 := matrix_linear_mem_lem_970 (closed_iff_lem.1 cl.1).1 v
        obtain ⟨δ, d, w, submodule_eq_lem_196, rfl⟩ := v
        obtain ⟨q, e⟩ := r2 _ (inv_mem d)
        refine ⟨_, ⟨q, rfl⟩, a'.2 _ artinGaloisDef_632, ?_⟩
        rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]
        exact ⟨artinGaloisDef_632, cl.2.le ⟨_, inv_mem e, w, submodule_eq_lem_196, (core_arithmetic_eq_lem_24950 _ _ _).symm.trans (congrArg (arithmeticAction · w) (by group))⟩⟩)⟩
      beta_reduce at this
      rwa [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec] at this
  exact ⟨r q, r1 q, fun x u => (s u).2.2⟩
omit c

theorem core_arithmetic_eq_lem_244 (ch : ComplexAnalyticNs6.IsDiffExistsPred10) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (matrixDef_896 : MvpolyPolyCoeffStruct26) (al : ArtinGaloisStruct436) (sum_le_lem_864 : WittSubspaceNs26) (polynomial_rings_eq_lem_7266 : H.MatrixLinearNs744.IsMatrixLinearEventuallyPred28) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912)
    (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (ta : IsPrimeCoprimeExistsPred2) (bu : SubmoduleMatrixNormStruct) (id : CardStruct106) : IsPolynomialRingsExistsPred34 := by
  intro D l _ M ε s LinearRecurrenceNs110 cp d pl y j W ge schemesCurvesDef_666 my prop_fld_2348
  obtain ⟨c, -⟩ := ch D
  have M0 : 0 < M := by omega
  have MatrixLinearNs996 : ∀ i, 0 < M * l ^ i := fun i => mul_pos M0 (pow_pos (Fact.out : l.Prime).pos i)
  have MatrixLinearNs1366 := d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))
  obtain ⟨_, θ, 𝒯, hB⟩ := poly_prop_of_coeff_lem_4 D _ (MatrixLinearNs996 _) MatrixLinearNs1366
  obtain ⟨K, G⟩ := polynomial_rings_exists_lem_170 hB
  have matrixDef_896 := matrixDef_896 D _ _ θ 𝒯 (MatrixLinearNs996 _) MatrixLinearNs1366 hB
  have coreArithmeticDef_1054 := matrix_linear_eq_of_abs_lem_2 schemesCurvesDef_666.1
  have h_eq_hyp_9278 := (closed_iff_lem.1 coreArithmeticDef_1054.1).1
  have up : ∀ Y, MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) Y → MatrixLinearNs2372.F.Closed2 D.X {f | ∃ k, D.ArtinGaloisNs1316 (M * l ^ (j + 1)) k f} Y := fun Y =>
    Exists.imp fun T => And.imp_left fun a f m => by
      obtain ⟨k, P, p, -, rfl⟩ := a m
      exact ⟨_, witt_subspace_eq_of_mvpoly_poly_lem G.matrixLinearDef_1292 G.finrankDef_12.2.2 p⟩
  have hW : MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) W := ⟨(matrixDef_896 W).2 coreArithmeticDef_1054, schemesCurvesDef_666.2.1, fun Y Z p q => schemesCurvesDef_666.2.2 Y Z (up Y p) (up Z q)⟩
  have polynomial_rings_iff_lem_290 : ∀ h ∈ polynomial_rings_iff_lem_218 θ, (∃ y ∈ W, h y ≠ 0) → ∀ Z, MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) Z → (∀ y ∈ W, h y ≠ 0 → y ∈ Z) → W ⊆ Z :=
    fun h p ⟨y, q, r⟩ Z u v => (hW.2.2 Z {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} u ⟨_, Set.singleton_subset_iff.2 p, rfl⟩
      fun x m => (ne_or_eq (h x) 0).imp (v x m) fun k => ⟨h_eq_hyp_9278 m, fun f e => e ▸ k⟩).resolve_right fun k => r ((k q).2 h rfl)
  have om : ∀ {B T : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {N}, B ⊆ T → abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 N) B ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 N) T := fun e x ⟨γ, p, y, q, r⟩ => ⟨γ, p, y, e q, r⟩
  have step : ∀ B b, D.IsMvpolyPolyEqZeroPred22 B → b ∈ B → B ⊆ W → ∀ α : CoreArithmeticNs1920 D.n ℚ, (∃ j' W', LinearRecurrenceNs128 D (M * l ^ (j + 1 + j')) W' ∧
      abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1))) W' = W ∧ matrix_linear_eq_lem_120 D α '' W' ⊆ W) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1)), ∀ x ∈ B, matrix_linear_eq_lem_120 D (α * submoduleDef_162 γ) x ∈ W :=
    fun B b ir m le α ⟨j', W', p, q, r⟩ => (matrix_linear_exists_lem_124 cn c (MatrixLinearNs996 _) ir m (le.trans h_eq_hyp_9278) (matrix_linear_mem_lem_54 core_arithmetic_eq_lem_15778) (matrix_linear_eq_of_abs_lem_2 p.1) fun x u =>
      Set.mem_of_eq_of_mem (submodule_eq_lem_66 x) (matrix_linear_mem_lem_338 (h_eq_hyp_9278 (le u)) (q.ge (le u)))).imp fun γ e => ⟨e.1, fun x u =>
        r ⟨_, e.2 x u, by rw [submodule_eq_lem_418, core_arithmetic_mem_lem_614, show submoduleMatrixMatrixDef_2 1 *ᵥ x = x from submodule_eq_lem_66 x]⟩⟩
  obtain ⟨B, h, U, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, ir, val_fld_2500, Γ, -, 𝓡, st, coreArithmeticDef_584, sum_prop_of_coeff_lem⟩ := polynomial_rings_eq_lem_7266 D _ _ θ 𝒯 (MatrixLinearNs996 _) MatrixLinearNs1366 hB W hW
  obtain ⟨-, -, b, coreArithmeticDef_2492, -⟩ := polynomial_rings_exists_lem_690 _ polynomial_rings_eq_lem_3516.choose_spec.1 polynomial_rings_eq_lem_3516.choose_spec.2
  obtain ⟨t, sub, lc⟩ := val_fld_2500 b coreArithmeticDef_2492
  have mvpoly_poly_eq_lem_126 := mvpoly_poly_eq_lem_1986.trans h_eq_hyp_9278
  have least : ∀ U' y', B ⊆ D.submoduleAbsDef U' y' → D.submoduleAbsDef U b ⊆ D.submoduleAbsDef U' y' := fun U' y' le x m => ⟨m.1, by_contra fun n => by
    obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem n
    obtain ⟨z, u, e⟩ := H.MatrixLinearNs744.matrix_linear_exists_lem_372 val_fld_3436 t.1 m
    have := sum_prop_of_coeff_lem (fun x => (φ (x - y') : ℝ)) (Set.mem_of_eq_of_mem (funext fun x => by
        rw [LinearMap.pi_apply_eq_sum_univ]; simp [mvpoly_poly_eq_lem_10]) (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (sub_mem (coreArithmeticDef_584 i)
      (𝓡.algebraMap_mem (y' i))) (𝓡.algebraMap_mem (φ fun j => if i = j then 1 else 0 : ℝ)))) b
      (fun γ v => ofReal_eq_zero.2 (q (le (st γ v b coreArithmeticDef_2492)).2)) b coreArithmeticDef_2492 z u 1 (one_mem _)
    rw [core_arithmetic_eq_lem_248, ← e] at this
    exact p (ofReal_eq_zero.1 this)⟩
  have one : ∀ α U' y', D.MatrixLinearNs62 D α → D.ArtinGaloisNs1668 U' y' → (∀ x ∈ B, matrix_linear_eq_lem_120 D α x ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1))) (D.submoduleAbsDef U' y')) →
      ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1)), D.submoduleAbsDef U b ⊆ matrix_linear_eq_lem_120 D (submoduleDef_162 γ * α)⁻¹ '' D.submoduleAbsDef U' y' ∧ U ≤ U'.map (submoduleDef_162 γ * α)⁻¹.mulVecLin :=
    fun α U' y' i n e => by
    obtain ⟨_, ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩, le⟩ := IsCoreArithmeticExistsPred22 ir coreArithmeticDef_2492 mvpoly_poly_eq_lem_126 ((((matrix_linear_le_lem_842 D U' y' n).1 _ Set.inter_subset_right
      ((isCompact_closedBall (matrix_linear_eq_lem_120 D α b) 1).inter_right (matrix_linear_eq_lem_10916 _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y =>
        ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1)), Y = arithmeticAction γ '' D.submoduleAbsDef U' y')).image fun Y => {x ∈ D.X | submoduleMatrixMatrixDef_2 α *ᵥ x ∈ Y}) (by
      rintro _ ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩
      obtain ⟨_, p, q⟩ := absDef_436 u n
      exact abs_mem_lem_424 c (matrix_linear_mem_lem_54 i) (q ▸ matrix_linear_eq_lem_9856 cn c core_arithmetic_le_lem_6338 p)) fun f p z => lc f p.1 (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((continuous_const.matrix_mulVec continuous_id :
        Continuous (matrix_linear_eq_lem_120 D α)).continuousAt.preimage_mem_nhds (closedBall_mem_nhds (matrix_linear_eq_lem_120 D α b) one_pos))] with x p q
      obtain ⟨γ, u, w, submodule_eq_lem_196, r⟩ := e x p
      exact z x ⟨_, ⟨_, ⟨⟨⟨γ, (((card_abs_eq_lem_4 D _).1 γ).1 u).1, rfl⟩, _, ⟨w, submodule_eq_lem_196, r.symm⟩, q, core_arithmetic_mem_lem_602 i (mvpoly_poly_eq_lem_126 p)⟩, γ, u, rfl⟩, rfl⟩,
        mvpoly_poly_eq_lem_126 p, w, submodule_eq_lem_196, r.symm⟩)
    have i' := det_eq_lem_328 (core_arithmetic_mem_lem_410 (inv_mem u)) i
    obtain ⟨p, q, -⟩ := matrix_linear_eq_lem_10740 D D _ U' y' (det_eq_lem_346 i') n
    have k := least _ _ fun x v => q.le (let ⟨w, submodule_eq_lem_196, r⟩ := (le v).2; ⟨w, submodule_eq_lem_196, show matrix_linear_eq_lem_120 D _ w = x by
      rw [← matrix_linear_eq_lem_4446 γ w, r, ← core_arithmetic_mem_lem_614, show submoduleMatrixMatrixDef_2 α *ᵥ x = matrix_linear_eq_lem_120 D α x from rfl, ← submodule_eq_lem_418, ← submodule_eq_lem_418, mul_assoc,
        nonsing_inv_mul _ (det_mem_lem_28 i'), submodule_eq_lem_66]⟩)
    exact ⟨γ⁻¹, inv_mem u, k.trans q.ge, ((val_fld_3346 D U b).2 t).2.2 _ _ p k⟩
  by_cases top : U = ⊤
  · obtain ⟨B₁, h₁, U₁, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, h_step_hyp_55306, polynomial_rings_prop_lem_1164, mvpolyPolyDef_182⟩ := sum_le_lem_864 D _ _ θ 𝒯 (MatrixLinearNs996 _) MatrixLinearNs1366 hB W hW
    obtain ⟨-, -, b₁, m₁, -⟩ := combinatoricsGraphDef_634 _ matrix_linear_eq_lem_12938.choose_spec.1 matrix_linear_eq_lem_12938.choose_spec.2
    obtain ⟨γ, u, -, le⟩ := one 1 U₁ b₁ core_arithmetic_eq_lem_15778 (polynomial_rings_prop_lem_1164 _ m₁).1.1 fun x v => Set.mem_of_eq_of_mem (submodule_eq_lem_66 x) (polynomial_rings_iff_lem_290 _ c2 matrix_linear_eq_lem_12938 _
      (al D _ _ θ 𝒯 (MatrixLinearNs996 _) MatrixLinearNs1366 hB _ _ (polynomial_rings_prop_lem_1164 _ m₁).1.1).1.1 (fun y p q => om (polynomial_rings_prop_lem_1164 _ m₁).2 (combinatoricsGraphDef_634 y p q)) (mvpoly_poly_eq_lem_1986 v))
    obtain rfl := (mvpoly_poly_det_exists_lem_6 (det_eq_lem_346 (det_eq_lem_328 (core_arithmetic_mem_lem_410 u) core_arithmetic_eq_lem_15778))).2 (top_unique (top.ge.trans le))
    obtain ⟨j₀, dp⟩ := matrix_linear_exists_of_submodule_coprime_lem (B := B₁) cp M0 MatrixLinearNs1366 fun x => by
      obtain ⟨m, a, γ, p, e⟩ := mvpolyPolyDef_182 x trivial
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, p i, rfl⟩)
    have x1 := c1.trans h_eq_hyp_9278
    have cl := matrix_linear_eq_lem_12094 cn c (N := M * l ^ (j + 1 + j₀)) x1
    have s1 : ∀ x ∈ B₁, x ∈ tac_step_34 (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1 + j₀))) B₁) := fun x v => matrix_linear_mem_lem_338 (x1 v) (artin_galois_mem_lem_1248 v)
    refine matrix_linear_eq_lem_1514 (matrix_linear_prop_of_coprime_lem_2 IsMvpolyPolyCardExistsPred10 ta bu id s M0 cp (MatrixLinearNs1366.trans (mul_dvd_mul_left M (pow_dvd_pow l (Nat.le_add_right _ _)))) cl
      ⟨_, s1 _ m₁⟩ fun e => prop_fld_2348 (h_eq_hyp_9278.antisymm (e.ge.trans (matrix_linear_subset_lem_46 coreArithmeticDef_1054.1 ((dp _).trans ((om c1).trans coreArithmeticDef_1054.2.le)))))) fun α m => ?_
    obtain ⟨γ, u, e⟩ := step B₁ b₁ h_step_hyp_55306 m₁ c1 α m.2
    obtain ⟨γ', u', e'⟩ := matrix_linear_exists_lem_124 cn c (MatrixLinearNs996 _) h_step_hyp_55306 m₁ x1 (matrix_linear_mem_lem_54 (det_eq_lem_328 (det_card_eq_lem_14 m.1.1) (core_arithmetic_mem_lem_410 u))) cl fun x v => polynomial_rings_iff_lem_290 _ c2 matrix_linear_eq_lem_12938 _
      ((matrixDef_896 _).2 (matrix_linear_eq_lem_12094 cn c (closed_iff_lem.1 cl.1).1)) (fun y p q => matrix_linear_mem_lem_338 (h_eq_hyp_9278 p) (om s1 (combinatoricsGraphDef_634 y p q))) (e x v)
    have un := prime_mem_lem_14 u' u m.1.1
    replace e' : ∀ x ∈ B₁, matrix_linear_eq_lem_120 D (submoduleDef_162 γ' * α * submoduleDef_162 γ) x ∈ tac_step_34 (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1 + j₀))) B₁) := fun x v => by
      rw [mul_assoc, submodule_eq_lem_418, core_arithmetic_mem_lem_614]; exact e' x v
    refine ⟨γ', γ, un, Set.image_subset_iff.2 fun x v => matrix_linear_mem_lem_1076 c (matrix_linear_mem_lem_54 (det_card_eq_lem_14 un)) (fun y p => ?_) v⟩
    generalize submoduleDef_162 γ' * α * submoduleDef_162 γ = β at un e'
    obtain ⟨i, hi⟩ := (matrixLinearDef_60 (l := l) (‖coeff_deg_sum_mem_lem ℚ_[l] β‖ * ‖coeff_deg_sum_mem_lem ℚ_[l] β⁻¹‖) (pow_pos (abelianHeightsDef_526 (l := l)) (j + 1 + j₀))).exists
    obtain ⟨δ, o, w, submodule_eq_lem_196, rfl⟩ := dp i p
    have uβ := det_mem_lem_28 (det_card_eq_lem_14 un)
    obtain ⟨δ', o', e1⟩ := norm_le_lem_978 cp (matrix_linear_eq_lem_7206 (matrix_linear_eq_lem_7206 un (show submoduleDef_162 δ ∈ CoreArithmeticNs1252 D l M from matrix_linear_mem_lem_1630 (Fact.out : l.Prime).pos
        (MatrixLinearNs806.core_arithmetic_le_lem_6248 (dvd_mul_right _ _) o))) (core_arithmetic_ne_zero_lem_188 un)) (j := j + 1 + j₀) (by
      rw [show coeff_deg_sum_mem_lem ℚ_[l] (β * submoduleDef_162 δ * β⁻¹) - 1 = coeff_deg_sum_mem_lem ℚ_[l] β * ((coeff_deg_sum_mem_lem ℚ_[l] (submoduleDef_162 δ) - 1) * coeff_deg_sum_mem_lem ℚ_[l] β⁻¹) by
        rw [sub_mul, mul_sub, one_mul, ← map_mul _ β β⁻¹, mul_nonsing_inv _ uβ, map_one, map_mul, map_mul, mul_assoc]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_le_lem_946 o).1 (norm_nonneg _))) (norm_nonneg _)).trans ((mul_left_comm _ _ _).trans_le hi.le)))
    exact cl.2.le ⟨δ', o', _, e' w submodule_eq_lem_196, show matrix_linear_eq_lem_120 D β _ = _ by
      rw [← core_arithmetic_mem_lem_614, ← core_arithmetic_mem_lem_614, ← submodule_eq_lem_418, ← submodule_eq_lem_418, e1, nonsing_inv_mul_cancel_right _ _ uβ]⟩
  have h_step_hyp_39778 := polynomial_rings_iff_lem_290 _ polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 _ (al D _ _ θ 𝒯 (MatrixLinearNs996 _) MatrixLinearNs1366 hB _ _ t.1).1.1 fun y p q => om sub (polynomial_rings_exists_lem_690 y p q)
  obtain ⟨γ₀, u₀, y₀, m₀, rfl⟩ := h_step_hyp_39778 my
  replace ge := matrix_linear_eq_lem_10716 pl u₀ m₀.1 ge
  have key : ∀ α ∈ absDef_370 D M ε, (∃ j' W', LinearRecurrenceNs128 D (M * l ^ (j + 1 + j')) W' ∧ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ (j + 1))) W' = W ∧
      matrix_linear_eq_lem_120 D α '' W' ⊆ W) → ∃ γ' γ, submoduleDef_162 γ' * α * submoduleDef_162 γ ∈ absDef_370 D M ε ∧ matrix_linear_eq_lem_120 D (submoduleDef_162 γ' * α * submoduleDef_162 γ) y₀ ∈ D.submoduleAbsDef U b ∧
        U.map (submoduleDef_162 γ' * α * submoduleDef_162 γ).mulVecLin = U := fun α m a => by
    obtain ⟨γ, u, e⟩ := step B b ir coreArithmeticDef_2492 mvpoly_poly_eq_lem_1986 α a
    obtain ⟨γ', u', p, q⟩ := one _ U b (det_eq_lem_328 (det_card_eq_lem_14 m.1) (core_arithmetic_mem_lem_410 u)) t.1 fun x v => h_step_hyp_39778 (e x v)
    have i := det_card_eq_lem_14 (prime_mem_lem_14 u' u m.1)
    rw [← mul_assoc] at p q
    obtain ⟨w, submodule_eq_lem_196, e⟩ := p m₀
    exact ⟨γ', γ, matrix_linear_mem_lem_672 pl u' u m, by rwa [← e, ← submodule_eq_lem_418, mul_nonsing_inv _ (det_mem_lem_28 i), submodule_eq_lem_66],
      (congrArg _ (Submodule.eq_of_le_of_finrank_le q (Submodule.finrank_map_le _ _))).trans (matrix_linear_eq_lem_3958 i U).1⟩
  by_cases bot : U = ⊥
  · have e : ∀ x ∈ D.submoduleAbsDef U b, x = b := fun x v => sub_eq_zero.1 ((L.submodule_iff_lem_198 (W := ⊥)).2 (fun a p => by
      rw [show a = 0 from bot.le p]; exact funext fun _ => Rat.cast_zero) v.2)
    exact matrix_linear_eq_lem_1514 ge.2.1 fun α m => (key α m.1 m.2).imp fun _ => Exists.imp fun _ a => ⟨a.1, (e _ a.2.1).trans (e _ m₀).symm⟩
  · exact matrix_linear_eq_lem_1514 (ge.2.2 U (((val_fld_3346 D U b).2 t).1 _ m₀) bot top) fun α m => (key α m.1 m.2).imp fun _ =>
      Exists.imp fun _ a => ⟨a.1, a.2.2⟩

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
