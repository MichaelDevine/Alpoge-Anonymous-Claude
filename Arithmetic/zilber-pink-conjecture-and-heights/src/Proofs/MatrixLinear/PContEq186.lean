import Proofs.CoreArithmetic.PMatrixEq1374
import Proofs.MatrixLinear.LieMatrixLinearLe
import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixDetExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.P
open Matrix Complex Filter Topology MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs2792
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 PolynomialRingsMapsNs IsArtinGaloisExistsPred448)
open PureShimura.Lie (IsFinrankClosedConvexExistsPred CoreArithmeticNs1244 MvpolyPolyCoeffStruct60 MatrixLinearNs2598)
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem cont_eq_lem_186 : Continuous (ad D.L ℂ) := (matrixDef_478 D.L ℂ).continuous_of_finiteDimensional
theorem matrix_linear_eq_lem_9996 : Continuous D.e2 := (continuous_const.add cont_eq_lem_186).add ((cont_eq_lem_186.pow 2).const_smul (2 : ℂ)⁻¹)
theorem matrix_linear_eq_lem_11858 {n : ℕ} : Continuous (mvpoly_poly_eq_lem_10 (n := n)) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
theorem matrix_linear_eq_zero_lem_1088 : Continuous D.mvpoly_poly_coeff_ne_zero_lem :=
  ((((cont_eq_lem_186.comp matrix_linear_eq_lem_11858).const_smul I).add ((cont_eq_lem_186.comp matrix_linear_eq_lem_11858).pow 2)).const_smul (2 : ℂ)⁻¹).neg
theorem cont_eq_lem_154 : Continuous (matrix_linear_le_lem_12 D) :=
  continuous_const.matrix_mul (continuous_id.matrix_conjTranspose.matrix_mul continuous_const)
theorem cont_det_norm_exists_lem (P : CoreArithmeticNs1920 D.n ℂ) : Continuous (computable_eq_lem_48 P) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const

theorem size {ι : Type} {g : ι → CoreArithmeticNs1920 D.n ℂ} {y : ι → IsPolynomialRingsEqPred490 D.n ℝ} (c : LinearRecurrenceNatNs8 g) (m : ∀ i, CombinatoricsGraphNs820 (D.mvpoly_poly_coeff_ne_zero_lem x) (D.mvpoly_poly_coeff_ne_zero_lem (y i)) (g i)) :
    ∃ C, ∀ i, ‖y i‖ * ‖(computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem x) (matrix_linear_le_lem_12 D (g i) * g i)).det‖ ≤ C := by
  have mvpoly_poly_eq_lem_1628 := c.map (continuous_id'.matrix_mul (((cont_det_norm_exists_lem (D.mvpoly_poly_coeff_ne_zero_lem x)).comp' (cont_eq_lem_154.matrix_mul
    continuous_id')).matrix_adjugate.matrix_mul (continuous_const.matrix_mul cont_eq_lem_154))) fun i => (m i).matrix_linear_eventually_lem_2 (m i).matrix_linear_le_lem_12
  have c1 := LinearRecurrenceNatNs8.matrix_linear_prop_of_matrix_inj_lem_2 (matrixDef_478 D.L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => matrix_linear_eq_zero_lem_210 D.mem)
    (f := fun i => ‖(computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem x) (matrix_linear_le_lem_12 D (g i) * g i)).det‖ • y i) (LinearRecurrenceNatNs8.coreArithmeticDef_34 fun p => LinearRecurrenceNatNs8.coreArithmeticDef_34 fun q => by
      obtain ⟨C, e⟩ := (mvpoly_poly_eq_lem_1628.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine LinearRecurrenceNatNs8.exp_eventually_of_matrix_lem fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm, core_arithmetic_ne_zero_lem_494 (y i), matrix_eq_lem_994]
      exact mul_le_mul_of_nonneg_left (norm_le_of_matrix_lem_12 _ p q) (norm_nonneg _))
  exact (c1.map continuous_norm fun i => by rw [norm_smul, norm_norm, mul_comm]).le

theorem matrix_linear_eq_lem_6802 (hc : IsFinrankClosedConvexExistsPred) (co : CoreArithmeticNs1244) : LinearRecurrenceNatNs8 fun y : D.X => D.co D.y₀ y := by
  obtain ⟨b, -, o, -⟩ := hc _ D.L _ D.mem
  refine ⟨_, o.isCompact_closure.image (f := Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀) (matrix_linear_eq_lem_11858.add ((matrix_linear_eq_lem_11858.comp
    (continuous_const.matrix_mulVec continuous_id)).const_smul I)), fun y => ?_⟩
  obtain ⟨v, h, e⟩ := b.surjOn y.2
  exact ⟨v, subset_closure h, ((co D _ mvpoly_poly_coeff_le_lem_62).2.2 v h).1.symm.trans (congrArg _ e)⟩

theorem matrixDef_10 : ∃ B, IsFrame D.L D.y₀ D.y₀ B := by
  have p := D.mem
  have t := matrix_linear_eq_of_matrix_lem_750 (e := -(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).rank = (ad D.L ℝ D.y₀).rank := le_antisymm
    (by rw [← mul_neg]; exact rank_mul_le_left _ _) (le_of_eq_of_le (by rw [mul_neg, ← pow_three, p.1, neg_neg])
      (rank_mul_le_right (ad D.L ℝ D.y₀) _))
  have u := congrArg re (matrix_linear_eq_of_matrix_lem_750 (matrix_linear_eq_lem_7698 (mvpoly_poly_coeff_le_lem_62 (D := D))))
  have submoduleDef_184 : (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).trace.re = 2⁻¹ * (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).trace := by
    rw [core_arithmetic_ne_zero_lem_494, matrix_eq_lem_994, card_abs_prod_le_lem, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  rw [submoduleDef_184, t, r, natCast_re] at u
  have v : (ad D.L ℝ D.y₀).rank = 2 * (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).rank := by
    have : ((ad D.L ℝ D.y₀).rank : ℝ) = 2 * (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).rank := by linarith
    exact_mod_cast this
  let b := Module.finBasisOfFinrankEq ℂ (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).mulVecLin.range (n := matrixLinearDef_510 D.L D.y₀)
    (show (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).rank = (ad D.L ℝ D.y₀).rank / 2 by omega)
  refine ⟨fun i j => (b j).1 i, mvpoly_poly_coeff_le_lem_62, Matrix.ext fun i j => ?_, ?_⟩
  · obtain ⟨w, e⟩ := (b j).2
    refine congrFun (?_ : polynomial_rings_eq_of_matrix_lem_166 (ad D.L ℝ D.y₀) *ᵥ (b j).1 = I • (b j).1) i
    rw [← e, mulVecLin_apply, mulVec_mulVec, ← matrix_eq_lem_994, core_arithmetic_mem_lem_558 mvpoly_poly_coeff_le_lem_62, smul_mulVec]
  · rw [← rank_transpose]
    exact (LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _)

theorem det_eq_lem_358 {B : MatrixLinearNs718 D.L D.y₀} (h : IsFrame D.L D.y₀ D.y₀ B) (M : CoreArithmeticNs1920 D.n ℂ) :
    (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) M).det * ((of B)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * of B).det = ((of B)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * (M * of B)).det := by
  have s := matrix_linear_eq_lem_8126 h
  have a := matrix_linear_lt_lem_34 (D := polynomial_rings_eq_of_matrix_lem_166 _) h.2.1
  rw [← matrix_eq_lem_994, ← core_arithmetic_ne_zero_lem_494] at s a
  have e : computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) M = 1 + of B * (((of B)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * of B)⁻¹ * ((of B)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ) * ((M - 1) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀)) := by
    rw [← Matrix.mul_assoc (of B), ← s, computable_eq_lem_48, sub_mul, mul_sub, one_mul, matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62, mul_assoc]
    abel
  rw [e, det_one_add_mul_comm, mul_comm, ← det_mul, Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹,
    Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ (MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 h).isUnit, Matrix.mul_one,
    Matrix.mul_assoc _ (_ * D.mvpoly_poly_coeff_ne_zero_lem _), Matrix.mul_assoc (M - 1), a,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, add_sub_cancel]

theorem matrix_linear_lt_lem_450 (hc : IsFinrankClosedConvexExistsPred) (co : CoreArithmeticNs1244) (fr : MvpolyPolyCoeffStruct60) (norm_sum_eq_lem_28 : MatrixLinearNs2598) (hy : y ∈ D.X) (ne : y ≠ D.y₀) : matrixMatrixDef_4 D y < 1 := by
  obtain ⟨b, h, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  obtain ⟨s, t, c, f, ht, -⟩ := fr _ D.L _ D.mem b h.1
  obtain ⟨B, hB⟩ := matrixDef_10 (D := D)
  have e := norm_sum_eq_lem_28 _ D.L _ D.mem b h s t c f B hB
  have a := det_eq_lem_358 hB (matrix_linear_le_lem_12 D (Lie.matrixDef_140 D.L (Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀ b)) * Lie.matrixDef_140 D.L (Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀ b))
  rw [Matrix.mul_assoc (matrix_linear_le_lem_12 _ _), ← Matrix.mul_assoc _ (matrix_linear_le_lem_12 _ _), Matrix.mul_assoc _ _ (matrix_linear_le_lem_12 _ _),
    show ∀ M, matrix_linear_mem_lem_2370 D.L ℂ * matrix_linear_le_lem_12 D M = Mᴴ * matrix_linear_mem_lem_2370 D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ det_eq_lem_170,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 h i) two_ne_zero)
  rw [core_arithmetic_eq_lem_4392, E, ((co D _ mvpoly_poly_coeff_le_lem_62).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 hB) a)).trans_lt ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
  refine (Finset.prod_lt_prod_of_nonempty₀ (g := fun _ => 1) (fun i _ => Real.rpow_pos_of_pos (q i) _) (fun i _ =>
    Real.rpow_lt_one (q i).le (sub_lt_self _ (pow_pos (f.pos i).1 2)) ?_)
    (Finset.nonempty_iff_ne_empty.2 fun z => ne ?_)).trans_eq Finset.prod_const_one
  · have p := D.mem.2.dotProduct_mulVec_pos (f.pos i).2.1
    have k : (1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ c i = 0 := (f.pos i).2.2.1
    rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, two_smul, ← add_assoc, add_mulVec, k, zero_add,
      eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans k), one_mulVec, mulVec_neg, neg_neg] at p
  · rw [f.sum, z, Finset.sum_empty, Lie.MatrixLinearNs1182, matrix_linear_eq_lem_13338, map_zero]
    simp

abbrev IsCoreArithmeticEqPred2272 (hx : x ∈ D.X) : PolynomialRingsNs280 := ⟨D.n, D.L, x, IsConvexMeasureExistsPred2 hx⟩
theorem norm_mem_lem (hx : x ∈ D.X) : (IsCoreArithmeticEqPred2272 hx).X = D.X := (connectedComponentIn_eq hx).symm
theorem card_eq_lem_12 (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    matrixMatrixDef_4 (IsCoreArithmeticEqPred2272 hx) y * ‖D.detDef_26 (tensorKronecker D x) y‖ ^ 2 = matrixMatrixDef_4 D x * matrixMatrixDef_4 D y := by
  obtain ⟨a, t, p⟩ := artin_galois_eq_lem_7100 (D := IsCoreArithmeticEqPred2272 hx) ch artinGaloisDef_260 ((norm_mem_lem hx).ge hy)
  have m : ∀ M, ‖D.detDef_26 (matrix_linear_le_lem_12 D (E D x) * M) x‖ = matrixMatrixDef_4 D x * ‖(computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem x) M).det‖ := fun M => by
    rw [det_norm_eq_lem_22, (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hx).det (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hx).matrix_linear_le_lem_12, norm_mul, core_arithmetic_eq_lem_4392]
  have e1 := m (E (IsCoreArithmeticEqPred2272 hx) y)
  have e2 := m (matrix_linear_le_lem_12 D (E (IsCoreArithmeticEqPred2272 hx) y) * E (IsCoreArithmeticEqPred2272 hx) y)
  rw [core_arithmetic_eq_lem_25450 ch artinGaloisDef_260 hx a ⟨hy, t.2⟩, core_arithmetic_eq_zero_lem_1030 ((congrArg (· * D.mvpoly_poly_coeff_ne_zero_lem x) (show D.mvpoly_poly_coeff_ne_zero_lem x * _ = D.mvpoly_poly_coeff_ne_zero_lem x from p)).trans (matrix_linear_eq_lem_7698 hx)), det_one, norm_one, mul_one, norm_mul,
    det_norm_eq_lem_4] at e1
  rw [← mul_assoc, norm_eq_lem_318 ch artinGaloisDef_260 hx a ⟨hy, t.2⟩] at e2
  refine mul_left_cancel₀ (norm_lt_lem_84 ch artinGaloisDef_260 hx).ne' ?_
  rw [← mul_assoc, (congrArg _ (core_arithmetic_eq_lem_4392 (D := IsCoreArithmeticEqPred2272 hx) y)).trans e2.symm, ← e1, tensorKronecker]
  ring

theorem mvpoly_poly_le_of_card_lem : LinearRecurrenceNatNs8 fun y : IsPolynomialRingsEqPred490 D.n ℝ => ((1 + ‖y‖)⁻¹, (1 + ‖y‖)⁻¹ • y) :=
  have p : ∀ y : IsPolynomialRingsEqPred490 D.n ℝ, 0 < 1 + ‖y‖ := fun y => by positivity
  (LinearRecurrenceNatNs8.exp_eventually_of_matrix_lem fun y => (Real.norm_of_nonneg (inv_pos.2 (p y)).le).trans_le
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg y)))).sum_prod_mem_of_mvpoly_poly_lem (LinearRecurrenceNatNs8.exp_eventually_of_matrix_lem (C := 1) fun y => by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (p y)).le]
      exact (inv_mul_le_one₀ (p y)).2 (le_add_of_nonneg_left zero_le_one))

theorem low (P : CoreArithmeticNs1920 D.n ℂ) : ∃ C, ∀ y : IsPolynomialRingsEqPred490 D.n ℝ, ‖(computable_eq_lem_48 P (D.mvpoly_poly_coeff_ne_zero_lem y)).det‖ ≤ C * (1 + ‖y‖) ^ (2 * D.n) := by
  have matrix_deriv_coeff_eq_lem := (cont_eq_lem_186 (D := D)).comp (matrix_linear_eq_lem_11858.comp (continuous_snd (X := ℝ)))
  have cr := continuous_ofReal.comp (continuous_fst (Y := IsPolynomialRingsEqPred490 D.n ℝ))
  obtain ⟨C, h⟩ := (mvpoly_poly_le_of_card_lem.map (φ := fun p => ‖(P * -((2 : ℂ)⁻¹ • (((p.1 : ℂ) * I) • D.artinGaloisDef_152 p.2 + D.artinGaloisDef_152 p.2 ^ 2)) * P +
      (p.1 : ℂ) ^ 2 • (1 - P)).det‖) (((continuous_const.matrix_mul ((((cr.mul continuous_const).smul matrix_deriv_coeff_eq_lem).add
        (matrix_deriv_coeff_eq_lem.pow 2)).const_smul (2 : ℂ)⁻¹).neg).matrix_mul continuous_const).add
          ((cr.pow 2).smul continuous_const)).matrix_det.norm
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ (2 * D.n) * ‖(computable_eq_lem_48 P (D.mvpoly_poly_coeff_ne_zero_lem y)).det‖) fun y => by
      dsimp only
      generalize (1 + ‖y‖)⁻¹ = s
      rw [show D.artinGaloisDef_152 (s • y) = (s : ℂ) • D.artinGaloisDef_152 y from (congrArg (ad D.L ℂ) (funext fun _ => ofReal_mul _ _)).trans
        (L.matrix_linear_eq_zero_lem_1314 (s : ℂ) (mvpoly_poly_eq_lem_10 y)), pow_mul, ← sq_abs, ← Real.norm_eq_abs, ← norm_real, ← norm_pow, ← norm_pow, ← norm_mul]
      refine congrArg _ (((det_smul _ _).trans (by rw [Fintype.card_fin])).symm.trans (congrArg _ ?_))
      simp only [computable_eq_lem_48, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, smul_pow, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
      module).le
  exact ⟨C, fun y => by rw [mul_comm, ← inv_mul_le_iff₀ (by positivity), ← inv_pow]; exact h y⟩

theorem artinGaloisDef_934 {ι κ : Type} [Fintype κ] {A : ι → Matrix κ κ ℝ} (h : LinearRecurrenceNatNs8 A) : ∃ C, ∀ i p q, |A i p q| ≤ C :=
  let ⟨C, e⟩ := (h.map (continuous_norm (E := κ → κ → ℝ)) fun _ => rfl).le
  ⟨C, fun i p q => ((norm_le_pi_norm (A i p) q).trans (norm_le_pi_norm (G := fun _ => κ → ℝ) (A i) p)).trans (e i)⟩

theorem matrix_linear_eq_zero_lem_1236 {g : CoreArithmeticNs1920 D.n ℝ} (a : MatrixLinearNs34 D g) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.exp_norm_exists_lem_6 (g *ᵥ y) = g⁻¹ᵀ * (D.exp_norm_exists_lem_6 y * g⁻¹) := by
  have e := mul_nonsing_inv g a.1
  have k := (L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.2 e).matrix_linear_mem_lem_2370 (nonsing_inv_mul g a.1)
  refine (congrArg (fun M => -(matrix_linear_mem_lem_2370 D.L ℝ * M)) (L.MatrixLinearNs2814.matrixDef_210 (y := y) a.2 e)).trans ?_
  rw [PolynomialRingsNs280.exp_norm_exists_lem_6, neg_mul, mul_neg, ← L.matrixDef_210]
  nth_rw 1 [← k]
  simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ a.1]

theorem core_arithmetic_le_lem_104 : ∃ C, ∀ g, MatrixLinearNs34 D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) := by
  obtain ⟨C, h⟩ := artinGaloisDef_934 (mvpoly_poly_le_of_card_lem.map (φ := fun p => -(matrix_linear_mem_lem_2370 D.L ℝ * (p.1 ^ 2 • 1 + (2 : ℝ) • ad D.L ℝ p.2 ^ 2)))
    (continuous_const.matrix_mul (((continuous_fst.pow 2).smul continuous_const).add
      ((((matrixDef_478 D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).pow 2).const_smul (2 : ℝ)))).neg
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ 2 • D.exp_norm_exists_lem_6 y) fun y => by
      simp only [PolynomialRingsNs280.exp_norm_exists_lem_6, L.matrix_linear_eq_zero_lem_1314, smul_pow, mul_add, Matrix.mul_smul]
      module)
  have c1 : LinearRecurrenceNatNs8 fun g : {g : CoreArithmeticNs1920 D.n ℝ // MatrixLinearNs34 D g} => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹ :=
    LinearRecurrenceNatNs8.coreArithmeticDef_34 fun p => LinearRecurrenceNatNs8.coreArithmeticDef_34 fun q => LinearRecurrenceNatNs8.exp_eventually_of_matrix_lem fun g => by
      have := h (g.1 *ᵥ D.y₀) q q
      rw [matrix_linear_eq_zero_lem_1236 g.2, sq, ← smul_mul_smul_comm, ← Matrix.mul_smul, ← transpose_smul] at this
      exact (CoreArithmeticNs192.MatrixLinearNs1270.sum_le_lem_1390 D.mem.2 (fun k => ((1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹) k q) p).trans
        (add_le_add le_rfl (le_of_abs_le this))
  obtain ⟨C₁, h₁⟩ := artinGaloisDef_934 c1
  obtain ⟨C₂, h₂⟩ := artinGaloisDef_934 (c1.map (φ := fun M => (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ * (Mᵀ * matrix_linear_mem_lem_2370 D.L ℝ)) (continuous_const.matrix_mul
    (continuous_id.matrix_transpose.matrix_mul continuous_const)) (f' := fun g => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1) fun g => by
      have k := congrArg (· * g.1) ((L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 g.2.2 (mul_nonsing_inv _ g.2.1)).matrix_linear_mem_lem_2370 (nonsing_inv_mul _ g.2.1))
      simp only [nonsing_inv_mul_cancel_right _ _ g.2.1] at k
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, k,
        nonsing_inv_mul_cancel_left _ _ (det_ne_zero_lem_14 (R := ℝ) D.mem).isUnit])
  have u : ∀ s a : ℝ, 0 < s → |s⁻¹ * a| ≤ max C₂ C₁ → |a| ≤ max C₂ C₁ * s := fun s a p e => by
    rwa [abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀' p] at e
  exact ⟨_, fun g a i j => ⟨u _ _ (by positivity) (le_max_of_le_left (h₂ ⟨g, a⟩ i j)),
    u _ _ (by positivity) (le_max_of_le_right (h₁ ⟨g, a⟩ i j))⟩⟩

theorem matrix_linear_eq_lem_916 {g : CoreArithmeticNs1920 D.n ℝ} (a : CoreArithmeticNs1730 D g) : CoreArithmeticNs1730 D g⁻¹ := by
  have i := L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.1.2 (mul_nonsing_inv g a.1.1)
  refine ⟨⟨isUnit_nonsing_inv_det _ a.1.1, i⟩, fun y hy => ?_⟩
  exact (isPreconnected_connectedComponentIn.image (g⁻¹ *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨_, a.2 _ mvpoly_poly_coeff_le_lem_62, by simp only [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
      (by rintro _ ⟨w, h, rfl⟩; exact i.matrix_linear_nonempty_lem_12 (nonsing_inv_mul g a.1.1) (IsConvexMeasureExistsPred2 h)) ⟨y, hy, rfl⟩

theorem convex_measure_eq_zero_lem_482 (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (hc : IsFinrankClosedConvexExistsPred) (co : CoreArithmeticNs1244) (fr : MvpolyPolyCoeffStruct60) (norm_sum_eq_lem_28 : MatrixLinearNs2598) : IsDiffAbsExistsPred := fun D => by
  refine ⟨fun g a x hx y t => ⟨fun z => ?_, core_arithmetic_eq_lem_25450 ch artinGaloisDef_260 hx a t, ?_⟩,
    fun g a => ⟨matrix_linear_eq_lem_916 a, fun y hy => ⟨a.2 y hy, by rw [L.matrix_linear_eq_of_matrix_lem_1158, sub_self, mulVec_zero]⟩⟩,
    fun γ h => ⟨⟨isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 γ).1, matrix_linear_eq_lem_11240 h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩,
    fun x hx y hy ne => ?_, ?_⟩
  · have := core_arithmetic_eq_lem_25450 ch artinGaloisDef_260 hx a t g⁻¹
    rw [z, mul_zero, nonsing_inv_mul _ a.1, det_norm_eq_lem_22, one_mul, core_arithmetic_eq_zero_lem_1030 (by rw [(artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx).2.2, matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62]), det_one] at this
    exact one_ne_zero this
  · have k := congrArg conjTranspose (congrArg transpose (congrArg transpose
      (L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 a.2 (mul_nonsing_inv g a.1))))
    rw [transpose_transpose, transpose_transpose, conjTranspose_mul, conjTranspose_mul, matrix_linear_eq_zero_lem_98] at k
    rw [← norm_eq_lem_318 ch artinGaloisDef_260 hx a t, det_norm_eq_lem_4, tensorKronecker, inv_eq_left_inv (B := matrix_linear_le_lem_12 D g) (by
      rw [matrix_linear_le_lem_12, mul_assoc, mul_assoc]
      exact (congrArg _ k).trans (nonsing_inv_mul _ det_eq_lem_170))]
  · have k := card_eq_lem_12 ch artinGaloisDef_260 hx hy
    have p := mul_pos (norm_lt_lem_84 ch artinGaloisDef_260 hx) (norm_lt_lem_84 ch artinGaloisDef_260 hy)
    rw [← k] at p ⊢
    exact mul_lt_of_lt_one_left (pos_of_mul_pos_right p (norm_nonneg _))
      (matrix_linear_lt_lem_450 (D := IsCoreArithmeticEqPred2272 hx) hc co fr norm_sum_eq_lem_28 ((norm_mem_lem hx).ge hy) ne.symm)
  obtain ⟨C₁, h₁⟩ := size ((matrix_linear_eq_lem_6802 (D := D) hc co).map matrix_linear_eq_lem_9996 fun _ => rfl) fun y => core_arithmetic_mem_lem_278 ch artinGaloisDef_260 y.2
  obtain ⟨C₂, h₂⟩ := low (D.mvpoly_poly_coeff_ne_zero_lem D.y₀)
  obtain ⟨C₃, h₃⟩ := ((matrix_linear_eq_lem_6802 (D := D) hc co).map continuous_norm fun _ => rfl).le
  obtain ⟨C₄, h₄⟩ := core_arithmetic_le_lem_104 (D := D)
  obtain ⟨C, b₁, b₂, b₃, b₄⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C := ⟨max (max C₁ C₂) (max C₃ C₄), by simp⟩
  refine ⟨C, 2 * D.n, fun y hy => ⟨norm_lt_lem_84 ch artinGaloisDef_260 hy, ?_, (core_arithmetic_eq_lem_4392 y ▸ h₁ ⟨y, hy⟩ :).trans b₁, ?_, (h₃ ⟨y, hy⟩).trans b₃⟩,
    fun g a i j => (h₄ g a.1 i j).imp (·.trans (by gcongr)) (·.trans (by gcongr))⟩
  · rcases eq_or_ne y D.y₀ with rfl | ne
    · have := det_norm_eq_lem_18 (D := D) ch artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62
      rw [core_arithmetic_eq_zero_lem_1030 (by rw [matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62, matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62]), det_one, norm_one, mul_one] at this
      exact this.le
    · exact (matrix_linear_lt_lem_450 hc co fr norm_sum_eq_lem_28 hy ne).le
  · refine ((det_norm_eq_lem_18 ch artinGaloisDef_260 hy).symm.trans (mul_comm _ _)).trans_le
      (mul_le_mul_of_nonneg_right ((h₂ y).trans (by gcongr)) (norm_nonneg _))

end PureShimura.CombinatoricsGraphNs1064.P
