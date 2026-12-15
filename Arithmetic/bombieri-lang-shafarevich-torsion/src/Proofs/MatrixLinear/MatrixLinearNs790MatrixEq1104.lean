import Proofs.MatrixLinear.MatrixLinearNs790Matrix170

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs790
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_eq_lem_1104 {N : ℤ} {x y : Matrix ι ι ℤ} : TensorLiouvilleNs68 N x y ↔ ∃ m : Matrix ι ι ℤ, x = y + N • m := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ i j => ⟨m i j, by simp [h]⟩⟩
  choose m hm using h
  exact ⟨of m, Matrix.ext fun i j => (sub_eq_iff_eq_add'.1 (hm i j))⟩

theorem matrix_linear_prop_of_matrix_lem_262 {N : ℤ} {u v x y z : Matrix ι ι ℤ} (h : TensorLiouvilleNs68 N (v * x) (y * v)) (h' : TensorLiouvilleNs68 N (u * y) (z * u)) :
    TensorLiouvilleNs68 N (u * v * x) (z * (u * v)) := by
  obtain ⟨m, h⟩ := matrix_eq_lem_1104.1 h
  obtain ⟨m', h'⟩ := matrix_eq_lem_1104.1 h'
  refine matrix_eq_lem_1104.2 ⟨u * m + m' * v, ?_⟩
  rw [mul_assoc, h, mul_add, ← mul_assoc, h', add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

theorem matrix_linear_eq_of_matrix_lem_1272 {S : Set (Matrix ι ι ℤ)} {y : Matrix ι ι ℚ} (h : ∀ a ∈ S, ∃ z : ℤ, (y * matrixMatrixDef_106 a).trace = z) :
    ∀ a ∈ AddSubgroup.closure S, ∃ z : ℤ, (y * matrixMatrixDef_106 a).trace = z := by
  intro a ha
  induction ha using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => exact ⟨0, by simp [matrixMatrixDef_106]⟩
  | add a b _ _ p q =>
    obtain ⟨z, p⟩ := p
    obtain ⟨w, q⟩ := q
    exact ⟨z + w, by rw [matrix_eq_lem_684, mul_add, trace_add, p, q, Int.cast_add]⟩
  | neg a _ p =>
    obtain ⟨z, p⟩ := p
    exact ⟨-z, by rw [matrix_eq_lem_896, mul_neg, trace_neg, p, Int.cast_neg]⟩

omit [Fintype ι] in
theorem submodule_matrix_lt_lem_2 (i j : ι) : matrixMatrixDef_106 (single i j 1) = single i j 1 := by
  ext a b
  simp [matrixMatrixDef_106, single]

theorem matrix_prop_of_submodule_lem_4 {U : Submodule ℚ (Matrix ι ι ℚ)} {q R : ℕ} (h : CoreArithmeticNs3878 (U : Set (Matrix ι ι ℚ)) q) (MatrixLinearNs1918 : 0 < R)
    (H : ∀ x, matrixMatrixDef_106 x ∈ U → (∀ y, matrixMatrixDef_106 y ∈ U → (q : ℤ) ∣ (x * y).trace) → ∀ i j, (q : ℤ) ∣ R * x i j) :
    CoreArithmeticNs3878 (U : Set (Matrix ι ι ℚ)) R := by
  refine ⟨MatrixLinearNs1918, fun A => ?_⟩
  obtain ⟨B, hB, h2⟩ := h.2 A
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  choose m hm using H B hB fun y hy => ⟨(A * y).trace, by
    have := h2 _ hy
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, ← matrix_eq_lem_1324, ← matrix_eq_lem_1324, matrix_eq_lem_2728, matrix_eq_lem_2728, smul_eq_mul,
      sub_eq_zero] at this
    exact_mod_cast this.symm⟩
  have e : matrixMatrixDef_106 (of m) = ((R : ℚ) / q) • matrixMatrixDef_106 B := by
    ext i j
    have : (R : ℚ) * B i j = q * m i j := by exact_mod_cast hm i j
    simp only [matrixMatrixDef_106, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  refine ⟨of m, e ▸ U.smul_mem _ hB, fun Y hY => ?_⟩
  rw [e, show (R : ℚ) • matrixMatrixDef_106 A = ((R : ℚ) / q) • (q : ℚ) • matrixMatrixDef_106 A by rw [smul_smul, div_mul_cancel₀ _ q0], ← smul_sub,
    Matrix.smul_mul, trace_smul, h2 Y hY, smul_zero]

theorem artin_galois_prop_of_matrix_det_lem_2 {C : Submodule ℚ (Matrix ι ι ℚ)} {pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} {δ : ℕ} {Y : ℝ}
    (δ0 : 0 < δ) (m1 : ∀ x, pr x ∈ C) (log_sum_prod_exists_lem : ∀ x ∈ C, pr x = x)
    (val_fld_1812 : ∀ i j a b, δ * |(pr (single i j 1) a b : ℝ)| ≤ Y)
    (H : ∀ i j a b, ∃ z : ℤ, δ * pr (single i j 1) a b = z) : ConvexMeasurePermNs (C : Set (Matrix ι ι ℚ)) Y := by
  intro x hx
  choose z hz using H
  rw [← log_sum_prod_exists_lem x hx, matrix_eq_sum_single x]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (x i j) = (x i j / δ) • (δ : ℚ) • single i j (1 : ℚ) by
    rw [smul_smul, div_mul_cancel₀ _ (by positivity), smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.smul_mem _ (m1 _), of (z i j), Matrix.ext (hz i j),
    fun a b => le_of_eq_of_le ?_ (val_fld_1812 i j a b)⟩)
  rw [of_apply, show (z i j a b : ℝ) = δ * (pr (single i j 1) a b : ℝ) by exact_mod_cast (hz i j a b).symm,
    abs_mul, Nat.abs_cast]

theorem matrix_linear_eq_lem_8308 (c0 : CoreArithmeticNs100) (matrix_linear_mem_lem_1776 : MatrixLinearSysNs) (matrix_linear_ne_zero_lem_38 : ArtinGaloisNs2428) (idealNormIdealDiscrDef_2 : MatrixDetCoprimeStruct) (e2 : EuclideanPlaneR2) (matrix_linear_eq_lem_9940 : PolynomialRingsNs606) (matrix_linear_eq_lem_662 : CoreArithmeticNs2568) : ArtinGaloisNs896 := by
  intro ι _ _
  obtain ⟨a1, matrix_linear_mem_lem_1776⟩ := matrix_linear_mem_lem_1776 ι
  obtain ⟨a2, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_ne_zero_lem_38 ι
  obtain ⟨c, idealNormIdealDiscrDef_2⟩ := idealNormIdealDiscrDef_2 ι
  obtain ⟨a3, matrix_linear_eq_lem_9940⟩ := matrix_linear_eq_lem_9940 ι
  obtain ⟨polynomial_rings_le_lem_1128, matrix_linear_eq_lem_662⟩ := matrix_linear_eq_lem_662 ι
  refine ⟨(a3 + polynomial_rings_le_lem_1128 + 2) * a2 + (c.factorial + (a3 + (a3 + polynomial_rings_le_lem_1128 + 2) * a1)) * c, ?_⟩
  intro E J θ k _ η X 𝔫 q T D hE MatrixLinearNs766 matrix_eq_zero_lem_168 pf mt deriv_norm_integral_le_lem_2 G
  obtain ⟨C, env⟩ := e2 ι E J T.matrix_linear_eq_of_mvpoly_poly_lem_274
  obtain ⟨pr, e, e0, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816⟩ := matrix_linear_eq_lem_662 E J X C T.matrix_linear_eq_of_mvpoly_poly_lem_274 hE MatrixLinearNs766 matrix_eq_zero_lem_168 env
  have q0 := deriv_norm_integral_le_lem_2.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    IsMatrixMatrixExistsPred4 (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ IsMatrixMatrixEqPred6 J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := matrix_linear_eq_lem_9940 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE MatrixLinearNs766 matrix_eq_zero_lem_168 env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N MatrixLinearNs996 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, matrix_linear_eq_lem_2250, u1, core_arithmetic_eq_lem_20322⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.matrix_linear_eq_of_mvpoly_poly_lem_274.threeSiteGhzOrWittVar matrix_linear_eq_lem_2250).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N MatrixLinearNs996).1 _ p matrix_linear_eq_lem_2250, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (core_arithmetic_eq_lem_15176 | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 core_arithmetic_eq_lem_15176
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => matrix_linear_prop_of_matrix_lem_262 (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := core_arithmetic_eq_lem_20322 y hy
        exact ⟨z, hz, matrix_linear_prop_of_matrix_lem_262 h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • matrixMatrixDef_106 l))ᵀ * matrixMatrixDef_106 E * matrixMatrixDef_106 a).trace = z := fun l r coreArithmeticDef_224 hl => matrix_linear_eq_of_matrix_lem_1272 fun a ha => by
    have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos coreArithmeticDef_224 q0).ne'
    have h_dvd_hyp_68 : (r : ℤ) ∣ q := by exact_mod_cast coreArithmeticDef_224
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (matrixMatrixDef_106 a) = matrixMatrixDef_106 b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := val_fld_2816 _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((h_dvd_hyp_68.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := val_fld_5106 m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, matrix_eq_lem_2158, matrix_eq_lem_2158, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact h_dvd_hyp_68.mul_right _
    refine ⟨z, ?_⟩
    rw [abelian_heights_eq_lem_2914, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (matrixMatrixDef_106 l)ᵀ = matrixMatrixDef_106 lᵀ from rfl,
      ← matrix_eq_lem_1324, ← matrix_eq_lem_1324, matrix_eq_lem_2728, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (matrixMatrixDef_106 x * pr (matrixMatrixDef_106 y)).trace = r * z := fun x r coreArithmeticDef_224 hx y => by
    have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos coreArithmeticDef_224 q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r coreArithmeticDef_224 fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [abelian_heights_eq_lem_2914, log_sum_prod_exists_lem _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (matrixMatrixDef_106 (-(x * E))ᵀ)ᵀ = matrixMatrixDef_106 (-(x * E))ᵀᵀ from rfl, ← matrix_eq_lem_1324, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have val_fld_3528 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have mvpolyPolyIdealDef_20 : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 mvpolyPolyIdealDef_20 hδ ⊢
  have IsCoreArithmeticEqPred2394 := artin_galois_prop_of_matrix_det_lem_2 (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + polynomial_rings_le_lem_1128)) δ0 m1 log_sum_prod_exists_lem (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((val_fld_1812 i j a b).trans (pow_le_pow_left₀ (by linarith) mvpolyPolyIdealDef_20 _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [submodule_matrix_lt_lem_2, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have polynomial_rings_eq_lem_6492 : ∀ n, (p ^ (a3 + polynomial_rings_le_lem_1128) + 2) ^ n ≤ p ^ ((a3 + polynomial_rings_le_lem_1128 + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + polynomial_rings_le_lem_1128) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, discrDef_14, hN⟩ := (matrix_linear_mem_lem_1776 _ _ (by positivity) IsCoreArithmeticEqPred2394).2 env.nd
  have MatrixLinearNs996 := discrDef_14.1
  refine ⟨(matrix_linear_ne_zero_lem_38 _ (by positivity)).1 _ _ ((polynomial_rings_eq_lem_6492 a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, matrix_prop_of_submodule_lem_4 (U := 𝔫.toSubmodule) deriv_norm_integral_le_lem_2 (by positivity)
      (idealNormIdealDiscrDef_2 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r coreArithmeticDef_224 x hx h i j => ?_), ?_⟩
  · rw [env.cen]
    exact ((matrix_linear_ne_zero_lem_38 _ (by positivity)).2.2 _ ⊥ IsCoreArithmeticEqPred2394 fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := discrDef_14.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r coreArithmeticDef_224 h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, submodule_matrix_lt_lem_2, trace_single_mul, sub_eq_zero] at this
    rw [log_sum_prod_exists_lem _ hB, trace_mul_comm, ← this] at hz
    simp only [matrixMatrixDef_106, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (matrix_card_abs_le_lem_4 p2 _) (mul_le_mul hδ (hN.trans (polynomial_rings_eq_lem_6492 a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end MatrixLinearNs790
