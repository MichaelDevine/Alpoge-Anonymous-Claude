import Proofs.MatrixLinear.TensorLiouvilleNs180LinIndepEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.TensorLiouvilleNs180MatrixDetExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix PolynomialRingsNs280
open Top (CoreArithmeticNs2402)
open PolynomialRingsNs1684 (ArtinGaloisNs2550)
open CoreArithmeticNs1734 (LinearRecurrenceNs158 LinearRecurrenceNs20)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
theorem matrix_linear_eq_lem_6898 : IsArtinGaloisEqPred804 := by
  intro h_le_hyp_1552 h_separable_hyp_16 h_step_hyp_37914 h_step_hyp_25098 h_step_hyp_51534 S h_step_hyp_36482 D prop_fld_1984
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := h_step_hyp_36482 D prop_fld_1984
  obtain ⟨c₁, -, hF⟩ := h_step_hyp_51534 D (S.C D) g prop_fld_1984
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨h_step_hyp_46282, diff_det_eq_of_matrix_lem_6, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6
  have hX : x ∈ D.X := hm.1.1
  have matrix_linear_mem_lem_1702 : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ₀ x = x := matrix_linear_eq_lem_11316 hm hfix
  have h_lin_indep_hyp_32 : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := h_step_hyp_46282.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := matrix_linear_mem_lem_1702
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have h_eq_hyp_4772 : D.Hom D δ₀⁻¹ :=
    (h_step_hyp_37914 D x hX δ₀⁻¹ h_lin_indep_hyp_32 (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, h_diff_on_diff_hyp_6⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have h_step_hyp_6248 : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := matrix_linear_lt_lem_338 h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose mvpoly_poly_det_exists_lem_2 h_step_hyp_12426 h_step_hyp_61252 using h_step_hyp_6248
  obtain ⟨P, hP, h_eq_hyp_4996⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, ∀ b' ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, mvpoly_poly_det_exists_lem_2 (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, mvpoly_poly_det_exists_lem_2 (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => h_step_hyp_12426 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => mvpoly_poly_det_exists_lem_2 (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, mvpoly_poly_det_exists_lem_2 (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw h_step_hyp_1004 => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have h_dvd_hyp_110 : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have h_lt_hyp_792 : c + c₁ + 1 < q := by
    by_contra hle
    exact h_dvd_hyp_110 _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have schemes_curves_mem_lem_272 : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀)) ha)⟩
  have h_step_hyp_11184 : w.σ ζ = ζ := matrix_linear_lt_lem_362 schemes_curves_mem_lem_272 ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, h_eq_hyp_1312⟩ := hE q w (by omega) hw.1 h_step_hyp_11184
  have h_ne_zero_hyp_1302 := hF q e h_eq_hyp_1312 (by omega)
  have h_step_hyp_4060 : MatrixLinearNs2330 e x δ₀ := by
    obtain ⟨wt, hwt⟩ := matrix_linear_eq_lem_13080 hm hs
    refine ⟨e.cm x hX (matrix_linear_eq_zero_lem_360 hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (h_dvd_hyp_110 d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, h_step_hyp_46282, δ₀⁻¹, h_eq_hyp_4772, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨matrix_linear_eq_lem_1566 _ (h_diff_on_diff_hyp_6 i j).1, matrix_linear_eq_lem_1566 _ (h_diff_on_diff_hyp_6 j i).2⟩⟩, matrix_linear_mem_lem_1702, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀))
          (IntermediateField.subset_adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases h_ne_zero_hyp_1932 : b = b'
    · rw [h_ne_zero_hyp_1932]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have h_step_hyp_35732 : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub h_step_hyp_35732).isAlgebraic.inv.isIntegral
      have h1 := matrix_linear_le_lem_1504 e.v.sum_le_lem_288 (h_step_hyp_61252 _ hint)
      have h2 := coprime_eq_lem_12 e.v (h_dvd_hyp_110 _ ((h_eq_hyp_4996 b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 h_ne_zero_hyp_1932)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, h_step_hyp_7586⟩, hαx, h_step_hyp_4828, h_step_hyp_49996⟩ := h_ne_zero_hyp_1302 x δ₀ h_step_hyp_4060 x u h_step_hyp_1004
  refine ⟨α, ⟨h_step_hyp_7586.2.1, ?_, ?_⟩, h_step_hyp_4828, fun z k a h_step_hyp_21172 matrix_linear_eq_lem_8390 hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := h_step_hyp_7586
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, h_finrank_le_hyp_74⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : IsPolynomialRingsEqPred490 D.n ℤ, submoduleDef_248 a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (matrix_linear_eq_lem_1566 _ (h_finrank_le_hyp_74 i))
    have h_step_hyp_14332 : ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a') = 0 := by
      rw [ha']; exact matrix_linear_eq_zero_lem_1488 hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := h_le_hyp_1552 D (S.C D) e.v.σ x u h_step_hyp_1004 a' h_step_hyp_14332
    suffices hs' : α *ᵥ submoduleDef_248 a' = submoduleDef_248 a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra coeff_ne_zero_of_val_lem
    have hr : (α *ᵥ submoduleDef_248 a') i - submoduleDef_248 a' i ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
    have hs0 : ((α *ᵥ submoduleDef_248 a') i - submoduleDef_248 a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, h_step_hyp_22344⟩ : ∃ r : ℚ, r = (α *ᵥ submoduleDef_248 a') i - submoduleDef_248 a' i := ⟨_, rfl⟩
    rw [← h_step_hyp_22344] at hs0
    obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have := PureShimuraBounds.Y.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 h_step_hyp_22732.le
    have prop_fld_1538 : 0 < M := by rw [h_step_hyp_22732]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (h_step_hyp_22732 ▸ h))))
    obtain ⟨combinatoricsGraphDef_306, A, hA⟩ := h_step_hyp_4828 M prop_fld_1538 hMq
    obtain ⟨K1, hK1⟩ := hT M i prop_fld_1538
    have e1 := congrFun (congrArg (· *ᵥ submoduleDef_248 a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, matrix_mem_lem_64, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have h_le_hyp_2806 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ combinatoricsGraphDef_306 * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ combinatoricsGraphDef_306 * K1) := by
      rw [h_step_hyp_22344]
      have h0 : submoduleDef_248 a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : submoduleDef_248 (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : submoduleDef_248 (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ combinatoricsGraphDef_306 * h_le_hyp_2806
    have IsConvexMeasureExistsPred82 : ((q : ℤ) ^ combinatoricsGraphDef_306 * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ combinatoricsGraphDef_306 * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ combinatoricsGraphDef_306 * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ combinatoricsGraphDef_306 * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have h_step_hyp_42908 : M ∣ q ^ combinatoricsGraphDef_306 * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ IsConvexMeasureExistsPred82.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have h_dvd_hyp_174 : M ∣ r.num.natAbs := (hMq.pow_right combinatoricsGraphDef_306).dvd_of_dvd_mul_left h_step_hyp_42908
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) h_dvd_hyp_174
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have core_arithmetic_eq_lem_23628 : r.num.natAbs < M := by rw [h_step_hyp_22732]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 core_arithmetic_eq_lem_23628)
  · exact h_step_hyp_49996 1 1 (Nat.coprime_one_left q) (matrix_linear_eq_lem_8312 D)
      (by show (1 : CoreArithmeticNs1920 D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a h_step_hyp_21172 matrix_linear_eq_lem_8390 (by rw [Matrix.one_mul]; exact hza)
end PureShimura.TensorLiouvilleNs180
