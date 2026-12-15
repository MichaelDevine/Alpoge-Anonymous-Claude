import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs3030
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixExists6
import Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableEq1202

namespace MatrixLinearNs2430

open RealInnerProductSpace Module Matrix

private theorem matrix_linear_le_lem_1362 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! c
  nlinarith

namespace MatrixLinearNs50

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MatrixLinearNs50 R V} {t : ℕ}
  [FiniteDimensional ℝ V]

theorem AbelianHeightsNs130.sum_exists_of_finrank_lem_2 (h : F.AbelianHeightsNs130 t) (ht : finrank ℝ V ≤ t) {e : R} (he : e * e = e) :
    ∃ (r : ℕ) (x : Fin r → R) (w : R), r ≤ t ∧ (∀ k, x k * e = x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (IsMatrixLinearLePred68 t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) LinearMap.id
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, c, hr, n₀, hc, c1, c2⟩ := h.sum_exists_lem ht M
  choose χ hχ using fun l => h.polynomial_rings_eq_lem_2502 ht
    (((Pi.evalAddMonoidHom _ l).comp c).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = matrixLinearDef_1620 t * c m l := fun l m =>
    (hχ l m).trans (congrArg (fun y => (matrixLinearDef_1620 t : ℝ) * c y l) (hu m))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, c ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => c (χ l • s) := fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ matrixLinearDef_1620 t * (matrixLinearDef_866 t * (t + 2) ^ t) :=
    fun l k => by
      refine matrix_linear_le_lem_1362 (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.prop_fld_1990, mul_assoc (matrixLinearDef_1620 t : ℝ)]
      exact (hχ l (_ • x k)).trans_le (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (c2 _ k l)) (Nat.cast_nonneg _))
  obtain ⟨G, hG⟩ := matrix_exists_of_inj_lem (G := of fun l => c (χ l • s))
    (X := matrixLinearDef_866 t * (t * (matrixLinearDef_1620 t * (matrixLinearDef_866 t * (t + 2) ^ t) * (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m, F.embed (∑ l, z l • χ l)⟫ = matrixLinearDef_1620 t * (z ⬝ᵥ c m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul, mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum, sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.prop_fld_1990 (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.prop_fld_1990, inner_self_eq_zero.1 (p k (Finset.mem_univ k)), inner_zero_right, c1,
        dotProduct_single] at q
      simpa [matrixLinearDef_1620, Nat.factorial_ne_zero, n₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (c2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (c u ᵥ* G) l • χ l, hr, fun k => (x k).2, ?_⟩
  have key : (∑ l, (c u ᵥ* G) l • χ l) • s = (IsMatrixLinearLePred68 t).factorial • u := hc <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, IsMatrixLinearLePred68]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end MatrixLinearNs50

end MatrixLinearNs2430

namespace CoreArithmeticNs2522

open Matrix MatrixLinearNs2430 LinearRecurrenceNs142

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {t k g : ℕ}

private theorem computable_eq_lem_1202 : Computable IsMatrixLinearLePred68 := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := LinearRecurrenceNatNs8.pow (LinearRecurrenceNatNs8.add .id (.const 2)) .id
  have hd : Computable matrixLinearDef_1620 :=
    LinearRecurrenceNatNs8.factorial_2 (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.factorial_2 .id) (LinearRecurrenceNatNs8.pow (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul .id .id) (.const 1)) .id))
  have hi : Computable lin_indep_eq_lem_20 := LinearRecurrenceNatNs8.pow (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable matrixLinearDef_866 := LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul (.const 2) hi) (LinearRecurrenceNatNs8.factorial_2 hi)
  exact LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.factorial_2 .id)
    (LinearRecurrenceNatNs8.pow (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul hc (LinearRecurrenceNatNs8.mul .id (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul hd (LinearRecurrenceNatNs8.mul hc hρ)) hρ))) (.const 1)) .id)

private theorem matrix_card_sum_exists_lem_2 (t : ℕ) : t ≤ (IsMatrixLinearLePred68 t).factorial :=
  ((Nat.self_le_factorial t).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.self_le_factorial _)

theorem MatrixLinearNs54.matrix_sum_exists_of_card_lem (hE : MatrixLinearNs54 j E) (hκ : Fintype.card κ ≤ t) (hS : CoreArithmeticNs2872 j E t)
    (he : e ∈ matrixMatrixDef_220 j) (complexAnalyticDef_42 : e * e = e) : ∃ r ≤ t * t, ∃ (x : Fin r → Matrix κ κ ℤ) (w : Matrix κ κ ℤ),
      (∀ i, x i ∈ matrixMatrixDef_220 j) ∧ (∀ i, x i * e = x i) ∧
        w * ∑ i, (x i)ᵀ * E * x i = (IsMatrixLinearLePred68 (t * t)).factorial • e := by
  obtain ⟨F, adjoint, norm⟩ := hE.euclid_eq_of_matrix_inj_lem
  have abelian_heights_prop_lem_706 : F.AbelianHeightsNs130 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (matrixMatrixDef_220 j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hr, hx, hw⟩ := abelian_heights_prop_lem_706.sum_exists_of_finrank_lem_2
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext complexAnalyticDef_42)
  refine ⟨r, hr, fun i => x i, w * E⁻¹, fun i => (x i).2, fun i => congrArg Subtype.val (hx i), ?_⟩
  rw [mul_assoc, Finset.mul_sum]
  simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
    using congrArg Subtype.val hw

theorem MatrixLinearNs54.sum_prop_of_matrix_lem (hE : MatrixLinearNs54 j E) {r : ℕ} {x : Fin r → Matrix κ κ ℤ}
    (hx : ∀ i, x i ∈ matrixMatrixDef_220 j) : (jᵀ * (∑ i, (x i)ᵀ * E * x i).map ((↑) : ℤ → ℝ)).PosSemidef := by
  change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
  rw [map_sum, Finset.mul_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  have c : j * _ = _ * j := hx i j rfl
  convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x i)) using 1
  rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← transpose_mul, c, transpose_mul]
  rfl

theorem MatrixLinearNs2484.complex_analytic_eq_lem_242 {P : Matrix (Fin g) κ ℂ} (p : MatrixLinearNs2484 P j) (he : e ∈ matrixMatrixDef_220 j) :
    ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P * e.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    have := congrFun (hx a) b
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using this⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key : ∀ Y : Matrix (Fin g) κ ℂ, Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y →
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := fun Y hY => by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, matrix_linear_eq_of_matrix_lem_240, matrix_linear_eq_of_matrix_lem_240, matrix_linear_eq_of_matrix_lem_240,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.witt_subspace_prop_lem_2 (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  have c : j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j := he j rfl
  refine ⟨P * e.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← matrix_eq_lem_2224, Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_240, ← c, matrix_linear_eq_of_matrix_lem_240, ← Matrix.mul_assoc, p.1,
    Matrix.smul_mul]

theorem MatrixLinearNs2484.matrix_det_exists_lem_34 {P : Matrix (Fin g) κ ℂ} (p : MatrixLinearNs2484 P j) (alt : Eᵀ = -E)
    (matrix_linear_eq_lem_1060 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosSemidef) (k₀ : k ≠ 0) {S : Matrix κ κ ℤ} (hS : S * E = k • 1) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω ∧ N.det ≠ 0 ∧ N * (matrixMatrixDef_136 Ω * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = k • 1 := by
  have scale : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ),
      (k • (1 : Matrix ι ι ℤ)).map ((↑) : ℤ → ℝ) *ᵥ x = k • x := fun x => by
    change (Int.castRingHom ℝ).mapMatrix _ *ᵥ x = _
    rw [map_nsmul, map_one, smul_mulVec, one_mulVec]
  obtain ⟨Ω, N, C, h_step_hyp_61992, hN, hP, hE⟩ := matrix_det_exists_lem_32 p alt (matrix_linear_prop_lem_68 p.matrix_linear_eq_of_matrix_lem_8 k₀ matrix_linear_eq_lem_1060 fun x y hy =>
    ⟨S *ᵥ y, by rw [← matrix_linear_eq_of_matrix_lem_1070, ← hy, mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_536, hS, scale]⟩)
  refine ⟨Ω, N, C, S * (Cᵀ * -J (Fin g) ℤ), h_step_hyp_61992, hN, hP, hE, ?_⟩
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  obtain ⟨j', p', -⟩ := matrix_linear_exists_of_matrix_lem_58 h_step_hyp_61992
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (Matrix.ext_iff_mulVec.2 fun m => ?_)
  obtain ⟨x, hx⟩ := p.2.2 (N *ᵥ matrixMatrixDef_136 Ω *ᵥ fun i => (m i : ℂ))
  have hx' : P *ᵥ (fun i => (x i : ℂ)) = N *ᵥ matrixMatrixDef_136 Ω *ᵥ fun i => (m i : ℂ) := hx
  rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_of_matrix_lem_862] at hx'
  obtain rfl : C.map ((↑) : ℤ → ℝ) *ᵥ x = m := p'.2.1 (inj hx')
  change Matrix.map _ _ *ᵥ _ = Matrix.map _ _ *ᵥ _
  rw [scale, mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_536, Matrix.mul_assoc C, Matrix.mul_assoc S, hE, hS, matrix_linear_eq_of_matrix_lem_536,
    ← mulVec_mulVec, scale, mulVec_smul]

theorem matrix_exists_lem_88 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (h_step_hyp_48642 : Q * M = 1)
    (hQ : ∀ z ∈ matrixMatrixDef_12 Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ matrixMatrixDef_12 Ω) {j}
    (p : MatrixLinearNs2484 (matrixMatrixDef_136 Ω) j) : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin h ⊕ Fin h) ℤ)
      (B : Matrix (Fin h ⊕ Fin h) (Fin r) ℤ) (P : Matrix (Fin g) (Fin r) ℂ), B * A ∈ matrixMatrixDef_220 j ∧ A * B = 1 ∧
        MatrixLinearNs2484 P (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) ∧
          M * P = matrixMatrixDef_136 Ω * B.map ((↑) : ℤ → ℂ) ∧ ∀ z, z ∈ Λ ↔ ∃ m : Fin r → ℤ, P *ᵥ ((↑) ∘ m) = z := by
  obtain ⟨e, complexAnalyticDef_42, he⟩ := p.matrix_linear_exists_of_matrix_lem_2 (T := M * Q) fun z hz => by
    rw [← mulVec_mulVec]; exact (hM _).1 (hQ z hz)
  set P := matrixMatrixDef_136 Ω with hP
  have h_step_hyp_60766 : Q * P * e.map ((↑) : ℤ → ℂ) = Q * P := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_hyp_48642, Matrix.one_mul]
  have idem : e * e = e := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.witt_subspace_prop_lem_2 ?_)
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rw [matrix_eq_lem_2224, matrix_eq_lem_2224, matrix_linear_eq_of_matrix_lem_536, ← Matrix.mul_assoc, he, Matrix.mul_assoc M,
      Matrix.mul_assoc M, h_step_hyp_60766]
  obtain ⟨r, A, B, core_arithmetic_mem_lem_582, AB⟩ := matrix_exists_lem_6 idem
  have eB : e * B = B := by rw [← core_arithmetic_mem_lem_582, Matrix.mul_assoc, AB, Matrix.mul_one]
  have h_step_hyp_58288 : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_536, AB, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  have convex_measure_exists_lem_240 : MatrixLinearNs2484 (Q * P * B.map ((↑) : ℤ → ℂ)) (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) := by
    refine ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · rw [matrix_linear_eq_of_matrix_lem_240, matrix_linear_eq_of_matrix_lem_240, matrix_eq_lem_2224, matrix_eq_lem_2224, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Q * P), ← matrix_linear_eq_of_matrix_lem_536, core_arithmetic_mem_lem_582, h_step_hyp_60766, Matrix.mul_assoc Q, p.1,
        Matrix.mul_smul, Matrix.smul_mul]
    · have key : ∀ x : Fin r → ℝ, M *ᵥ (Q * P * B.map ((↑) : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) =
          P *ᵥ fun i => ((B.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := fun x => by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_536, eB,
          ← mulVec_mulVec, matrix_linear_eq_of_matrix_lem_862]
      have := congrArg (M *ᵥ ·) hxy
      simp only [key] at this
      rw [← h_step_hyp_58288 x, ← h_step_hyp_58288 y, p.2.1 this]
    · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
      refine ⟨A.map ((↑) : ℤ → ℝ) *ᵥ y, ?_⟩
      have hy' : P *ᵥ (fun i => (y i : ℂ)) = M *ᵥ z := hy
      change _ *ᵥ (fun i => ((A.map ((↑) : ℤ → ℝ) *ᵥ y) i : ℂ)) = z
      rw [← matrix_linear_eq_of_matrix_lem_862, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← matrix_linear_eq_of_matrix_lem_536, core_arithmetic_mem_lem_582, h_step_hyp_60766,
        ← mulVec_mulVec, hy', mulVec_mulVec, h_step_hyp_48642, one_mulVec]
  refine ⟨r, A, B, _, core_arithmetic_mem_lem_582 ▸ complexAnalyticDef_42, AB, convex_measure_exists_lem_240, ?_, fun z => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_536, eB]
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := matrix_iff_lem_8.1 ((hM z).1 hz)
      refine ⟨A *ᵥ m, ?_⟩
      rw [← matrix_linear_eq_of_matrix_lem_1070, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← matrix_linear_eq_of_matrix_lem_536, core_arithmetic_mem_lem_582, h_step_hyp_60766,
        ← mulVec_mulVec]
      exact (congrArg (Q *ᵥ ·) hm).trans (by simp only [mulVec_mulVec, h_step_hyp_48642, one_mulVec])
    · rintro ⟨m, rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_of_matrix_lem_1070]
      exact hQ _ (matrix_iff_lem_8.2 ⟨_, rfl⟩)

theorem matrix_linear_eq_lem_13298 : IsMatrixDetComputableExistsPred := by
  refine ⟨fun t => IsMatrixLinearLePred68 (t * t), computable_eq_lem_1202.comp (LinearRecurrenceNatNs8.mul .id .id),
    fun g h t Λ W j ht ⟨hW, M, Q, h_step_hyp_48642, hQ, hM⟩ p hS => ?_⟩
  obtain ⟨j', p', hE⟩ := matrix_linear_exists_of_matrix_lem_58 hW
  obtain rfl : j = j' := p.witt_subspace_prop_lem_2 (p.1.trans p'.1.symm)
  obtain ⟨n, A, B, P, complexAnalyticDef_42, AB, convex_measure_exists_lem_240, h_mem_hyp_2892, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ := matrix_exists_lem_88 h_step_hyp_48642 hQ hM p
  obtain ⟨r, hr, x, w, hx, coreArithmeticDef_1180, hw⟩ := hE.matrix_sum_exists_of_card_lem (by simpa [two_mul] using ht) hS complexAnalyticDef_42
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, AB, Matrix.one_mul])
  replace hr := hr.trans (matrix_card_sum_exists_lem_2 _)
  have matrix_linear_eq_lem_1060 := hE.sum_prop_of_matrix_lem hx
  have k₀ := (IsMatrixLinearLePred68 (t * t)).factorial_ne_zero
  generalize (IsMatrixLinearLePred68 (t * t)).factorial = k at hr hw k₀ ⊢
  obtain ⟨G, hG⟩ : ∃ G, ∑ i, (x i)ᵀ * -J (Fin h) ℤ * x i = G := ⟨_, rfl⟩
  have alt : Gᵀ = -G := by simp [← hG, transpose_sum, mul_assoc]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← hG, Finset.mul_sum]
    simp only [← mul_assoc, ← transpose_mul, coreArithmeticDef_1180]
  rw [hG] at hw matrix_linear_eq_lem_1060
  obtain ⟨Ω, N, C, D, h_step_hyp_61992, hN, hP, hC, MatrixLinearNs1104⟩ := convex_measure_exists_lem_240.matrix_det_exists_lem_34 (E := Bᵀ * G * B) (S := A * w * Aᵀ)
    (by rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc])
    (by
      have := matrix_linear_eq_lem_1060.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
      rw [conjTranspose_eq_transpose_of_trivial] at this
      rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A),
        ← matrix_linear_eq_of_matrix_lem_536, AE, matrix_linear_eq_of_matrix_lem_536, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]) k₀
    (by rw [Matrix.mul_assoc, AE, Matrix.mul_assoc, ← Matrix.mul_assoc w, hw, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, AB, Matrix.mul_one, AB])
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  have PD : P * D.map ((↑) : ℤ → ℂ) = k • (N * matrixMatrixDef_136 Ω) := by
    rw [← hP, Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_536, MatrixLinearNs1104]
    change N * (_ * (Int.castRingHom ℂ).mapMatrix _) = _
    rw [map_nsmul, map_one, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  choose T hT using fun i => p.complex_analytic_eq_lem_242 (hx i)
  refine ⟨Ω, N, h_step_hyp_61992, hN, fun z hz => ?_, fun z hz => ?_, r, hr, fun i => k • (T i * M * N), fun i => x i * B * D,
    fun i => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (polynomial_rings_ne_zero_of_matrix_abs_lem _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_of_matrix_lem_1070] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := matrix_iff_lem_8.1 hz
    refine (polynomial_rings_ne_zero_of_matrix_abs_lem _).2 ⟨D *ᵥ m, ?_⟩
    rw [← matrix_linear_eq_of_matrix_lem_1070, mulVec_mulVec, PD, mulVec_mulVec, smul_mulVec]
    rfl
  · rw [matrix_linear_eq_of_matrix_lem_536, matrix_linear_eq_of_matrix_lem_536, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hT, Matrix.mul_assoc (T i) _ (B.map _),
      ← h_mem_hyp_2892, Matrix.mul_assoc (T i) _ (D.map _), Matrix.mul_assoc M, PD]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · have sum : ∑ i, (x i * B * D)ᵀ * -J (Fin h) ℤ * (x i * B * D) = Dᵀ * (Bᵀ * G * B) * D := by
      simp only [← hG, Matrix.mul_sum, Matrix.sum_mul, transpose_mul, Matrix.mul_assoc]
    rw [← hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, MatrixLinearNs1104, transpose_smul,
      transpose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, ← pow_two] at sum
    refine neg_injective ?_
    simpa only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, smul_neg] using sum

end CoreArithmeticNs2522
