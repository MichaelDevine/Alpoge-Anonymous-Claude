import Proofs.MatrixLinear.TMatrixEq766

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem surj_eq_lem {Q : AbelianHeightsNs14 g ℝ} (hQ : Q.PosSemidef) (h : J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1) :
    ∃ τ ∈ absDef_314 g, artinGaloisDef_132 τ = J (Fin g) ℝ * Q := by
  have hp : Q.PosDef := hQ.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    (B := -(J (Fin g) ℝ * Q * J (Fin g) ℝ)) (by rw [neg_mul, mul_assoc, h, neg_neg])))
  obtain ⟨c, d, e, b, rfl⟩ : ∃ c d e b, Q = fromBlocks c d e b :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Q).symm⟩
  have hc : c.PosDef := hp.submatrix Sum.inl_injective
  have hs := hp.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_inj] at hs
  rw [show J (Fin g) ℝ * fromBlocks c d e b = fromBlocks (-e) (-b) c d by
    simp [J, fromBlocks_multiply]] at h ⊢
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj] at h
  obtain ⟨h1, -, h2, -⟩ := h
  have u := (isUnit_iff_isUnit_det _).1 hc.isUnit
  have linear_recurrence_eq_lem_486 := mul_nonsing_inv c u
  have linear_recurrence_eq_lem_500 := nonsing_inv_mul c u
  have s1 : c⁻¹ᵀ = c⁻¹ := by rw [transpose_nonsing_inv, hs.1]
  have s2 : (-(e * c⁻¹))ᵀ = -(e * c⁻¹) := by
    rw [transpose_neg, transpose_mul, s1, hs.2.1]
    linear_combination (norm := noncomm_ring) c⁻¹ * d * linear_recurrence_eq_lem_486 - c⁻¹ * h2 * c⁻¹ - linear_recurrence_eq_lem_500 * (e * c⁻¹)
  refine ⟨of fun i j => ⟨(-(e * c⁻¹)) i j, c⁻¹ i j⟩, ⟨Matrix.ext fun i j => Complex.ext
    (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), hc.inv⟩, ?_⟩
  change fromBlocks (-(e * c⁻¹) * c⁻¹⁻¹) (-(c⁻¹ + -(e * c⁻¹) * c⁻¹⁻¹ * -(e * c⁻¹))) c⁻¹⁻¹
    (-(c⁻¹⁻¹ * -(e * c⁻¹))) = _
  rw [nonsing_inv_nonsing_inv c u, fromBlocks_inj]
  refine ⟨?_, ?_, rfl, ?_⟩
  · linear_combination (norm := noncomm_ring) (-e) * linear_recurrence_eq_lem_500
  · linear_combination (norm := noncomm_ring) (-e) * linear_recurrence_eq_lem_500 * (e * c⁻¹) - h1 * c⁻¹ - b * linear_recurrence_eq_lem_486
  · linear_combination (norm := noncomm_ring) d * linear_recurrence_eq_lem_486 - h2 * c⁻¹

theorem abs_le_lem_1718 {Q : AbelianHeightsNs14 g ℝ} (h : Q.PosSemidef) (i j) : |Q i j| ≤ Q.trace := by
  have k : ∀ i, Q i i ≤ Q.trace := fun i => Finset.single_le_sum (f := fun i => Q i i)
    (fun i _ => h.diag_nonneg) (Finset.mem_univ i)
  have d := (h.submatrix ![i, j]).det_nonneg
  have s : Q j i = Q i j := h.1.apply i j
  rw [det_fin_two] at d
  change 0 ≤ Q i i * Q j j - Q i j * Q j i at d
  have := mul_le_mul (k i) (k j) h.diag_nonneg h.trace_nonneg
  exact abs_le_of_sq_le_sq (by rw [s] at d; linarith) h.trace_nonneg

theorem matrix_linear_eq_zero_lem_1022 {Q Y : AbelianHeightsNs14 g ℝ} (hQ : Q.PosDef) (h : (Yᵀ * Q * Y).trace = 0) : Y = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same Y).trace_eq_zero_iff.1 h
  rw [mul_assoc] at this
  exact Matrix.ext fun i j => by_contra fun h0 => (hQ.dotProduct_mulVec_pos (x := fun i => Y i j)
    fun h => h0 (congrFun h i)).ne' (congrFun (congrFun this j) j)

theorem matrix_linear_exists_lem_560 (h1 : coefficientNorm) (𝔫 : Lie g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    ∃ τ₁ ∈ submoduleAbsDef 𝔫 τ, ∀ τ' ∈ submoduleAbsDef 𝔫 τ, (matrixMatrixDef_250 τ₁).trace ≤ (matrixMatrixDef_250 τ').trace := by
  let K : Set (AbelianHeightsNs14 g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧
    J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ J (Fin g) ℝ * Q - artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔫 ∧ Q.trace ≤ (matrixMatrixDef_250 τ).trace}
  have hK : IsCompact K := (isCompact_Icc (a := -(matrixMatrixDef_250 τ).trace) (b := (matrixMatrixDef_250 τ).trace)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and
        (((matrixLinearDef_666 𝔫).closed_of_finiteDimensional.preimage (f := fun Q => J (Fin g) ℝ * Q - artinGaloisDef_132 τ)
          (by fun_prop)).and (isClosed_le (by fun_prop) continuous_const))))
    fun Q hQ i j => abs_le.1 ((abs_le_lem_1718 (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2.2)
  have hm : ∀ τ' ∈ submoduleAbsDef 𝔫 τ, (matrixMatrixDef_250 τ').trace ≤ (matrixMatrixDef_250 τ).trace → matrixMatrixDef_250 τ' ∈ K := fun τ' h h' =>
    ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ' h.1).2.2.1.posSemidef,
      by rw [matrix_linear_eq_lem_8776, ((h1 g).1 τ' h.1).1], by rw [matrix_linear_eq_lem_8776]; exact h.2, h'⟩
  obtain ⟨Q, hQ, artin_galois_exists_of_submodule_matrix_lem⟩ := hK.exists_isMinOn ⟨_, hm τ ⟨hτ, by simp⟩ le_rfl⟩ (f := trace)
    (continuous_id.matrix_trace).continuousOn
  obtain ⟨τ₁, h, e⟩ := surj_eq_lem (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1
  refine ⟨τ₁, ⟨h, e ▸ hQ.2.2.1⟩, fun τ' h' => ?_⟩
  rw [show matrixMatrixDef_250 τ₁ = Q by simp [matrixMatrixDef_250, e, ← mul_assoc, J_squared]]
  exact (le_total _ _).elim (fun h => artin_galois_exists_of_submodule_matrix_lem (hm τ' h' h)) hQ.2.2.2.trans

theorem matrix_linear_le_lem_170 (h1 : coefficientNorm) (core_arithmetic_eq_lem_23628 : PolynomialRingsNs2206) (h7 : CoreArithmeticNs1968) (h_dvd_hyp_98 : MatrixLinearNs368) {𝔫 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔫 τ)
    (hm : ∀ τ' ∈ submoduleAbsDef 𝔫 τ, (matrixMatrixDef_250 τ).trace ≤ (matrixMatrixDef_250 τ').trace) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔫)
    (ha : artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0) : 0 ≤ (J (Fin g) ℝ * (artinGaloisDef_132 τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, polynomial_rings_le_lem_1128⟩ := core_arithmetic_eq_lem_23628 g τ h.1
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := mvpoly_poly_eq_lem_1986 Y ha (matrix_linear_eq_lem_11096 h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ matrix_linear_eq_lem_10600 τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp polynomial_rings_le_lem_1128 fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have matrix_linear_eq_lem_12938 := ge_of_tendsto (((by fun_prop : Continuous fun A : AbelianHeightsNs14 g ℝ =>
    (J (Fin g) ℝ * (artinGaloisDef_132 τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr abelianHeightsDef_526
    have d1 := hm _ ((h_dvd_hyp_98 g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((polynomial_rings_eq_lem_3516 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (polynomial_rings_eq_lem_4406 _ hr).1
    rw [show matrixLinearDef_416 τ ((r : ℂ) • s) = r • Y by
      rw [← s2, matrixLinearDef_416, matrixLinearDef_416, IsMvpolyPolyMvpolyLePred2, IsMvpolyPolyMvpolyLePred2, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [matrixMatrixDef_250, Function.comp_apply] at d1 ⊢
    generalize artinGaloisDef_132 (matrixLinearDef_1386 τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = artinGaloisDef_132 τ - r • (artinGaloisDef_132 τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) abelianHeightsDef_526)
  rw [mul_add, trace_add] at matrix_linear_eq_lem_12938
  linarith

theorem lin_indep_iff_of_mvpoly_poly_lem (h1 : coefficientNorm) (h3 : ArtinGaloisNs1838) (h5 : MatrixLinearNs992) (core_arithmetic_eq_lem_23628 : PolynomialRingsNs2206) (h7 : CoreArithmeticNs1968) (h_dvd_hyp_98 : MatrixLinearNs368) (h_eq_hyp_32 : MatrixLinearNs2856) : PolynomialRingsNs120 :=
    fun g 𝔫 τ X t h hX ht H => by
  obtain ⟨τ₁, m1, log_sum_prod_exists_lem⟩ := matrix_linear_exists_lem_560 h1 𝔫 h.1
  obtain ⟨n1, e, -⟩ := (h_eq_hyp_32 g 𝔫 τ h).2.1 τ₁ m1
  rw [← e] at log_sum_prod_exists_lem
  obtain ⟨mvpolyPolyDef_950, -, prop_fld_68, -⟩ := (h1 g).1 τ₁ n1.1
  refine ⟨τ₁, m1, ht, fun A hA hc => ?_⟩
  have linear_recurrence_eq_lem_486 : ∀ Z ∈ matrixLinearDef_666 𝔫, (toR (combinatoricsGraphDef_32 t) * Z).trace = X * (J (Fin g) ℝ * Z).trace := fun Z IsConvexMeasureExistsPred82 => by
    have := matrix_linear_eq_zero_lem_1620 (Z := toR _) (fun A hA => by rw [← matrix_eq_lem_766, matrix_linear_mem_lem_1104, H A hA, Rat.cast_zero]) IsConvexMeasureExistsPred82
    rw [matrix_eq_lem_1460, matrix_linear_eq_zero_lem_526, abs_lt_lem_476, matrix_abs_lt_lem_42, sub_mul, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul,
      Rat.cast_natCast] at this
    linarith
  have matrix_linear_eq_lem_6810 : ∀ B, artinGaloisDef_132 τ₁ * (artinGaloisDef_132 τ₁ * B - B * artinGaloisDef_132 τ₁) + (artinGaloisDef_132 τ₁ * B - B * artinGaloisDef_132 τ₁) * artinGaloisDef_132 τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) mvpolyPolyDef_950 * B - B * mvpolyPolyDef_950
  have linear_recurrence_eq_lem_500 : ∀ Y ∈ matrixLinearDef_666 𝔫, artinGaloisDef_132 τ₁ * Y + Y * artinGaloisDef_132 τ₁ = 0 → (J (Fin g) ℝ * Y).trace = 0 := fun Y hY ha => by
    have e : artinGaloisDef_132 τ₁ * (artinGaloisDef_132 τ₁ * Y - Y * artinGaloisDef_132 τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) mvpolyPolyDef_950 * (Y + Y) - artinGaloisDef_132 τ₁ * ha
    have c1 := matrix_linear_le_lem_170 h1 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 n1 log_sum_prod_exists_lem (matrix_linear_mem_lem_1070 n1 hY) (matrix_linear_eq_lem_6810 Y)
    have c2 := matrix_linear_le_lem_170 h1 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 n1 log_sum_prod_exists_lem (neg_mem (matrix_linear_mem_lem_1070 n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, matrix_linear_eq_lem_6810, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith
  have linear_recurrence_eq_lem_320 := (h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (matrix_linear_mem_lem_1070 n1 (matrix_linear_iff_lem_1258 ht)))
    fun Z IsConvexMeasureExistsPred82 => by rw [matrix_linear_eq_lem_5754, linear_recurrence_eq_lem_486 _ (matrix_linear_mem_lem_1070 n1 IsConvexMeasureExistsPred82), linear_recurrence_eq_lem_500 _ (matrix_linear_mem_lem_1070 n1 IsConvexMeasureExistsPred82) (matrix_linear_eq_lem_6810 Z), mul_zero]
  replace hc := congrArg toR hc
  rw [matrix_eq_lem_766, matrix_eq_lem_766] at hc
  have hY := matrix_linear_mem_lem_1070 n1 (matrix_linear_iff_lem_1258 hA)
  have ha := matrix_linear_eq_lem_6810 (toR A)
  have linear_recurrence_eq_lem_844 : toR (combinatoricsGraphDef_32 t) * (artinGaloisDef_132 τ₁ * toR A - toR A * artinGaloisDef_132 τ₁) -
      (artinGaloisDef_132 τ₁ * toR A - toR A * artinGaloisDef_132 τ₁) * toR (combinatoricsGraphDef_32 t) = 0 := by
    linear_combination (norm := noncomm_ring) linear_recurrence_eq_lem_320 * toR A - toR A * linear_recurrence_eq_lem_320 - artinGaloisDef_132 τ₁ * hc + hc * artinGaloisDef_132 τ₁
  rw [← sub_eq_zero]
  generalize artinGaloisDef_132 τ₁ * toR A - toR A * artinGaloisDef_132 τ₁ = Y at hY ha linear_recurrence_eq_lem_844
  have linear_recurrence_eq_lem_372 := linear_recurrence_eq_lem_486 _ (((h3 g).2.2 𝔫).2.2.1 Y hY _ (matrix_linear_mem_lem_1070 n1 hY))
  have s : Yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Y = 0 := matrix_linear_eq_lem_11096 n1.2.1 hY
  rw [← matrix_linear_eq_lem_5754, linear_recurrence_eq_lem_844, zero_mul, trace_zero, show J (Fin g) ℝ * (Y * (artinGaloisDef_132 τ₁ * Y - Y * artinGaloisDef_132 τ₁) -
      (artinGaloisDef_132 τ₁ * Y - Y * artinGaloisDef_132 τ₁) * Y) = 4 • (Yᵀ * matrixMatrixDef_250 τ₁ * Y) by
    rw [matrixMatrixDef_250]
    linear_combination (norm := noncomm_ring) 4 • (s * (artinGaloisDef_132 τ₁ * Y)) - J (Fin g) ℝ * ha * Y -
      J (Fin g) ℝ * Y * ha, trace_smul] at linear_recurrence_eq_lem_372
  exact matrix_linear_eq_zero_lem_1022 prop_fld_68 (by simpa [hX.ne'] using linear_recurrence_eq_lem_372)

theorem matrix_linear_eq_lem_8186 (h1 : coefficientNorm) (h_step_hyp_16030 : ArtinGaloisNs1838) (h4 : ConvexMeasureNs386) (h_step_hyp_56636 : MatrixLinearNs2856) (h_step_hyp_9622 : ArtinGaloisNs2432) : IsArtinGaloisExistsPred344 :=
    fun g 𝔫 t τ₁ τ₂ h hw p1 p2 => by
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (h4 g).2.2.2.1 {combinatoricsGraphDef_32 t}
  obtain ⟨mvpolyPolyDef_950, -, core_arithmetic_eq_lem_9840, -⟩ := (h1 g).1 τ₁ h.1
  obtain ⟨prop_fld_68, -, prop_fld_1064, -⟩ := (h1 g).1 τ₂ hw.1
  have k := matrix_linear_eq_lem_8956 (𝔩 := 𝔫 ⊓ 𝔷) (fun A hA => p1.2 A hA.1 ((matrix_linear_mem_lem_1776 A).1 hA.2 _ rfl)) ((submodule_eq_lem_226 h4 𝔫 𝔷).ge
    ⟨hw.2, (matrix_linear_ne_zero_lem_38 _).2 fun B hB => by rw [hB, sub_mul, mul_sub, p1.2 _ p1.1 rfl, p2.2 _ p1.1 rfl]⟩)
  refine (h1 g).2.1 hw.1 h.1 ((core_arithmetic_eq_lem_9840.add prop_fld_1064).isUnit.mul_left_cancel ?_)
  rw [matrixMatrixDef_250, matrixMatrixDef_250]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (mvpolyPolyDef_950 - prop_fld_68 - k)

theorem matrix_linear_eq_lem_12402 (h1 : coefficientNorm) (h4 : ConvexMeasureNs386) (h_step_hyp_48100 : PolynomialRingsNs1912) : PolynomialRingsNs16 := fun g 𝔫 t τ τ₁ h hm h0 hw p => by
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (h4 g).2.2.2.1 {combinatoricsGraphDef_32 t}
  have k := ((h4 g).2.2.2.2 τ₁ hw.1).2
  refine lt_of_le_of_ne (k _ (sub_add_cancel (artinGaloisDef_132 τ₁) (artinGaloisDef_132 τ) ▸ add_mem (submodule_iff_lem_134 hm hw.2)
    ((h4 g).2.2.2.2 τ h.1.1).1.2.2)) fun e => h0 (le_bot_iff.1
      ((((h_step_hyp_48100 g 𝔫 τ).2 h).1 τ₁ hw).2 ⊥ fun Y hY => ?_))
  have linear_recurrence_eq_lem_486 := (hm.trans e.ge).trans (k 𝔷 ((matrix_linear_ne_zero_lem_38 _).2 fun B hB => hB ▸ p.2 _ p.1 rfl))
  have linear_recurrence_eq_lem_500 := matrix_linear_eq_lem_8956 (fun A hA => p.2 A hA ((matrix_linear_mem_lem_1776 A).1 (linear_recurrence_eq_lem_486 hA) _ rfl)) hY.1
  have linear_recurrence_eq_lem_320 : artinGaloisDef_132 τ₁ * Y + Y * artinGaloisDef_132 τ₁ = 0 := hY.2
  have mvpolyPolyDef_950 := ((h1 g).1 τ₁ hw.1).1
  have : Y + Y = 0 := by
    linear_combination (norm := noncomm_ring) mvpolyPolyDef_950 * (Y + Y) - artinGaloisDef_132 τ₁ * (linear_recurrence_eq_lem_500 + linear_recurrence_eq_lem_320)
  rw [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at this
  exact this ▸ zero_mem _

end MatrixLinearNs2372.MatrixLinearNs1854.T
