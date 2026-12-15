import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixAbs4
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLt158

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ}

theorem matrix_linear_eq_lem_13794 (ξ v : Sym2 (Fin g) ⊕ Fin g → ℂ) (t : ℂ) :
    coreArithmeticDef_1602 M (ξ + t • v) = coreArithmeticDef_1602 M ξ + t • coreArithmeticDef_1602 M v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change matrixSumDef M (ξ ∘ .inl + t • v ∘ .inl) + _ = _
    rw [matrix_lt_lem_158]
    ext i j
    simp only [coreArithmeticDef_1602, Prod.fst_add, Prod.smul_fst, Matrix.add_apply, Matrix.smul_apply, diagonal_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [coreArithmeticDef_1602, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem matrix_linear_eq_lem_6302 (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : (coreArithmeticDef_1602 M ξ).1.IsSymm := by
  exact (matrix_linear_eq_lem_8514 _).add (isSymm_diagonal _)

private noncomputable def matrixLinearDef_1118 (g M : ℕ) : (Sym2 (Fin g) ⊕ Fin g → ℂ) →ₗ[ℂ] MatrixStruct36 g where
  toFun := coreArithmeticDef_1602 M
  map_add' ξ v := by simpa using matrix_linear_eq_lem_13794 ξ v 1
  map_smul' t v := by
    have h0 : coreArithmeticDef_1602 M (0 : Sym2 (Fin g) ⊕ Fin g → ℂ) = 0 := by
      ext <;> simp [coreArithmeticDef_1602, matrixSumDef]
    simpa [h0] using matrix_linear_eq_lem_13794 (M := M) 0 v t

private theorem matrix_linear_ne_zero_lem_698 :
    MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1 ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < matrixMatrixDef_162 (coreArithmeticDef_1602 M ξ).1 x := by
  refine ⟨fun h x hx => by simpa [matrixMatrixDef_162] using h.2.dotProduct_mulVec_pos hx, fun h => ⟨matrix_linear_eq_lem_6302 ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa [matrixMatrixDef_162] using h x hx
  exact isHermitian_iff_isSymm.2 ((matrix_linear_eq_lem_6302 ξ).map _)

private theorem sum_eq_lem_1356 (t : ℂ) (x : Fin g → ℝ) :
    matrixMatrixDef_162 (coreArithmeticDef_1602 M fun j => ξ j + t).1 x = matrixMatrixDef_162 (coreArithmeticDef_1602 M ξ).1 x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x))) := by
  have e : (coreArithmeticDef_1602 M fun j => ξ j + t).1.map Complex.im = (coreArithmeticDef_1602 M ξ).1.map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 3) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [coreArithmeticDef_1602, matrixSumDef, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      diagonal_apply, Function.comp_apply, smul_eq_mul, hM, Complex.add_im, Complex.im_ofReal_mul,
      Finset.sum_add_distrib]
    split_ifs
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [matrixMatrixDef_162, matrixMatrixDef_162, e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

private theorem sum_eq_lem_1306 (t : ℂ) (x : Fin g → ℝ) :
    sumDef_88 (coreArithmeticDef_1602 M fun j => ξ j + t) x = sumDef_88 (coreArithmeticDef_1602 M ξ) x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i)) := by
  have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [sumDef_88, sumDef_88, sum_eq_lem_1356]
  simp only [coreArithmeticDef_1602, hM, Complex.im_ofReal_mul, Complex.add_im, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem matrix_linear_eq_zero_lem_52 (hM : M ≠ 0) (h : coreArithmeticDef_1602 M ξ = 0) : ξ = 0 := by
  have h2 : ∀ i, ξ (.inr i) = 0 := fun i => by simpa [coreArithmeticDef_1602, hM] using congrFun (congrArg Prod.snd h) i
  have h1 : matrixSumDef M (ξ ∘ .inl) = 0 := by simpa [coreArithmeticDef_1602, h2] using congrArg Prod.fst h
  funext j
  rcases j with j | i
  · exact congrFun (matrix_linear_ne_zero_lem_468 hM h1) j
  · exact h2 i

theorem matrix_linear_exists_lem_762 (hM : M ≠ 0) {P : MatrixStruct36 g} (h : P.1.IsSymm) : ∃ ξ, coreArithmeticDef_1602 M ξ = P := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  obtain ⟨η, hη⟩ := matrix_linear_exists_of_matrix_lem_44 hM (h.sub (isSymm_diagonal P.2))
  refine ⟨Sum.elim η fun i => P.2 i / M ^ 2, ?_⟩
  simp only [coreArithmeticDef_1602, Sum.elim_comp_inl, Sum.elim_inr, mul_div_cancel₀ _ hM', hη, sub_add_cancel]

theorem cont_abs_eq_lem_10 : IsOpen {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) => matrixMatrixDef_162 (coreArithmeticDef_1602 M z.1).1 z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) => (coreArithmeticDef_1602 M z.1).1 :=
      ((matrixLinearDef_1118 g M).continuous_of_finiteDimensional.comp continuous_fst).fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < matrixMatrixDef_162 (coreArithmeticDef_1602 M η).1 x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (matrix_linear_ne_zero_lem_698.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine matrix_linear_ne_zero_lem_698.2 fun x hx => ?_
  have abelianHeightsDef_526 : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [matrixMatrixDef_162, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left abelianHeightsDef_526).1 ((mul_pos_iff_of_pos_left abelianHeightsDef_526).1 h3)

theorem convex_abs_eq_lem : IsPreconnected {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => matrix_linear_ne_zero_lem_698.2 fun x hx => ?_
  have e : (coreArithmeticDef_1602 M (a • ξ + b • η)).1.map Complex.im =
      a • (coreArithmeticDef_1602 M ξ).1.map Complex.im + b • (coreArithmeticDef_1602 M η).1.map Complex.im := by
    have e1 : coreArithmeticDef_1602 M (a • ξ + b • η) = (a : ℂ) • coreArithmeticDef_1602 M ξ + (b : ℂ) • coreArithmeticDef_1602 M η := by
      have := (matrixLinearDef_1118 g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [matrixMatrixDef_162, e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (matrix_linear_ne_zero_lem_698.1 hξ x hx) (matrix_linear_ne_zero_lem_698.1 hη x hx) ha hb hab

theorem compact_abs_mem_lem (hM : M ≠ 0) {K : Set (MatrixStruct36 g)} (hK : IsCompact K) :
    IsCompact {ξ | coreArithmeticDef_1602 M ξ ∈ K} := by
  exact ((matrixLinearDef_1118 g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => matrix_linear_eq_zero_lem_52 hM h)).isCompact_preimage hK

theorem matrix_linear_eq_lem_12110 (h : MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1) {t : ℂ} (ht : 0 ≤ t.im) :
    MatrixLinearNs1282 (coreArithmeticDef_1602 M fun j => ξ j + t).1 := by
  refine matrix_linear_ne_zero_lem_698.2 fun x hx => ?_
  rw [sum_eq_lem_1356]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (matrix_linear_ne_zero_lem_698.1 h x hx) (by positivity)

theorem MatrixLinearNs1794.sumDef_8 {R : ℕ} (hR : R ≠ 0) (h : MatrixLinearNs1794 M R (coreArithmeticDef_1602 M ξ)) : MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1 := by
  have hR' : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR))
  refine matrix_linear_ne_zero_lem_698.2 fun x hx => lt_of_lt_of_le (mul_pos hR' ?_) (h.val_fld_1818 x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem MatrixLinearNs1794.convex_measure_eventually_lem_2 {R : ℕ} (hR : R ≠ 0) {P : MatrixStruct36 g} (h : MatrixLinearNs1794 M R P) : MatrixLinearNs1794 M (2 * R) P := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  refine ⟨fun x => le_trans ?_ (h.val_fld_1818 x), fun l => le_trans ?_ (h.le l)⟩
  · have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    push_cast
    gcongr
    linarith
  · push_cast
    gcongr <;> linarith

theorem MatrixLinearNs1794.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (4 * g + 8) * R ≤ B) (h : MatrixLinearNs1794 M R (coreArithmeticDef_1602 M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : MatrixLinearNs1794 M (2 * R) (coreArithmeticDef_1602 M fun j => ξ j + t) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hR)
  have hR' : (0 : ℝ) < R := one_pos.trans_le hR1
  have h3 : (M : ℝ) ^ 2 / B ≤ 1 / ((4 * g + 8) * R) := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp only [Nat.cast_zero, div_zero]
      positivity
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast hB
  have h4 : ∀ {s q c : ℝ}, 0 ≤ s → 0 ≤ c → q ≤ (2 * g + 4) * (s + c) →
      -((s + c) / (2 * R)) ≤ t.im * (M ^ 2 * q) := fun {s q c} hs hc hq => by
    have h5 : (M : ℝ) ^ 2 / B * q ≤ (s + c) / (2 * R) :=
      calc _ ≤ (M : ℝ) ^ 2 / B * ((2 * g + 4) * (s + c)) := by gcongr
        _ ≤ 1 / ((4 * g + 8) * R) * ((2 * g + 4) * (s + c)) := by gcongr
        _ = _ := by
          field_simp
          ring
    rw [ht]
    calc _ ≤ -((M : ℝ) ^ 2 / B * q) := neg_le_neg h5
      _ = _ := by ring
  have h1 : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ x := fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : ∀ x : Fin g → ℝ, (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := fun x => by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h_le_hyp_1738 : ∀ s : ℝ, s / R = s / (2 * R) + s / (2 * R) := fun s => by
    field_simp
    ring
  refine ⟨fun x => ?_, fun l => ?_⟩
  · have core_arithmetic_eq_lem_23628 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x)) (h1 x) le_rfl (by linarith [h1 x, h2 x])
    have h7 : 1 / (R : ℝ) * (x ⬝ᵥ x) ≤ matrixMatrixDef_162 (coreArithmeticDef_1602 M ξ).1 x := h.val_fld_1818 x
    change _ ≤ matrixMatrixDef_162 _ x
    rw [sum_eq_lem_1356]
    rw [one_div_mul_eq_div, h_le_hyp_1738] at h7
    rw [add_zero] at core_arithmetic_eq_lem_23628
    rw [one_div_mul_eq_div]
    push_cast
    linarith
  · have h7 := h.le l
    generalize hx : (fun i => (l i : ℝ) / M) = x at h7 ⊢
    have e : ∑ i, ((l i : ℝ) / M) ^ 2 = x ⬝ᵥ x := by simp [← hx, dotProduct, sq]
    have h_dvd_hyp_98 : 2 * ∑ i, x i ≤ x ⬝ᵥ x + g := by
      have : ∑ i, 2 * x i ≤ ∑ i, (x i * x i + 1) := Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - 1)]
      simpa [← Finset.mul_sum, Finset.sum_add_distrib, dotProduct] using this
    have core_arithmetic_eq_lem_23628 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i) (h1 x) zero_le_one
      (by linarith [h2 x, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have h_eq_hyp_32 : 1 / (2 * (R : ℝ)) ≤ R := (div_le_one (by positivity)).2 (by linarith) |>.trans hR1
    rw [e, h_le_hyp_1738] at h7
    rw [add_div] at core_arithmetic_eq_lem_23628
    rw [e, sum_eq_lem_1306]
    push_cast
    linarith

end CoreArithmeticNs2522
