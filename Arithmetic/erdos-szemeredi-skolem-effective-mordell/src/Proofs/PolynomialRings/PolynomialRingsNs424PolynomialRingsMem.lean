module
public import Proofs.MatrixLinear.PolynomialRingsNs424Det10
public import Proofs.WittSubspace.PolynomialRingsNs424WittSubspaceEq
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsEqPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs424

open MvPolynomial Arithmetic2.AbelianHeights Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88 Matrix Complex

variable {g M : ℕ}

theorem polynomial_rings_mem_lem_148 (T : PolynomialRingsNs1592 g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r) :
    (T.c : CoreArithmeticStruct348 g)⁻¹ ∈ matrixLinearDef_4 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N o) := by
  obtain ⟨q, hq⟩ := hc
  have polynomial_rings_eq_lem_1442 : (q : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 fun h => by simp [h] at hq; omega
  have h_le_hyp_15204 : (T.c : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 T.artin_galois_lt_lem_414.ne'
  have hch := T.witt_subspace_ne_zero_lem_56 o
  have e : (T.c : CoreArithmeticStruct348 g)⁻¹ = (q : CoreArithmeticStruct348 g) *
      algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch o)) *
        (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N o))⁻¹ := by
    rw [T.witt_subspace_eq_lem_2588, hq]
    push_cast
    field_simp
  rw [e]
  exact mul_mem (mul_mem (Subalgebra.natCast_mem _ q) (Subalgebra.algebraMap_mem _ _))
    (Algebra.subset_adjoin (Set.mem_singleton _))

theorem polynomial_rings_mem_lem_488 (T : PolynomialRingsNs1592 g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r)
    (f : Frame g M) :
    injDef_124 g (combinatoricsGraphDef_520 M f) ∈ (algebraMap (T.WittSubspaceStruct212 N o) (CoreArithmeticStruct348 g)).range := by
  have h_le_hyp_15204 : (T.c : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 T.artin_galois_lt_lem_414.ne'
  refine ⟨⟨(T.c : CoreArithmeticStruct348 g)⁻¹, polynomial_rings_mem_lem_148 T hN hc o⟩ *
    algebraMap T.cone.MvpolyPolyStruct298 (T.WittSubspaceStruct212 N o) (T.cone.zmodDef_152 (T.cone.W (T.val_fld_2292.symm f))), ?_⟩
  rw [map_mul, T.witt_subspace_eq_lem_700]
  show (T.c : CoreArithmeticStruct348 g)⁻¹ * algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.cone.W (T.val_fld_2292.symm f))) = _
  rw [T.witt_subspace_eq_of_mvpoly_poly_lem_474, T.prop_fld_1040, Equiv.apply_symm_apply, matrix_linear_eq_lem_6366, ← mul_assoc,
    inv_mul_cancel₀ h_le_hyp_15204, one_mul]

theorem polynomial_rings_eq_lem_1780 (T : PolynomialRingsNs1592 g M) (a : T.cone.θ) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (X (.inl a))) = injDef_124 g (matrixSumMatrixDef_10 M (T.val_fld_4770 a)) := by
  simpa using PolynomialRingsNs1904.PolynomialRingsNs1592.polynomial_rings_eq_lem_2284 T (T.val_fld_4770 a)

theorem polynomial_rings_eq_lem_1278 (T : PolynomialRingsNs1592 g M) (φ : T.cone.Φ) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.cone.W φ)) =
      T.c * injDef_124 g (combinatoricsGraphDef_520 M (T.val_fld_2292 φ)) := by
  rw [T.witt_subspace_eq_of_mvpoly_poly_lem_474, T.prop_fld_1040, matrix_linear_eq_lem_6366]

theorem sum_eq_lem_2366 {ι : Type} [Fintype ι] (f : Frame g M) (i : matrixDef_596 g) (w : ι → matrixDef_596 g → CoreArithmeticStruct348 g) :
    detSumDef_6 f i (∑ c, w c) = ∑ c, detSumDef_6 f i (w c) := by
  simp only [sum_eq_lem_1346, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem ideal_eq_of_mvpoly_poly_lem_80 (T : PolynomialRingsNs1592 g M) (R : CoreArithmeticNs3768 g M → MatrixStruct28 g M →
    MatrixStruct28 g M → CoreArithmeticNs3768 g M → MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : MatrixStruct28 g M)
    (c : T.cone.θ) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (Ideal.Quotient.mk T.cone.I ((mvpolyPolyDef_358 T R U).R a e e' c)) =
      aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (algebraMap ℂ (CoreArithmeticStruct348 g) (matrixLinearDef_1310 M))
        fun b => injDef_124 g (matrixSumMatrixDef_10 M b)) (R (T.val_fld_4770 a) e e' (T.val_fld_4770 c)) := by
  show ((algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g)).comp (Ideal.Quotient.mk T.cone.I)) (aeval _ _) = _
  erw [witt_subspace_eq_of_mvpoly_poly_lem_184]
  congr 2
  funext o
  cases o with
  | none =>
    show algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 T.root) = _
    rw [T.witt_subspace_eq_of_mvpoly_poly_lem_310, T.prop_fld_2170, witt_subspace_eq_lem_1216]
    rfl
  | some b =>
    show algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (X (.inl (T.val_fld_4770.symm b)))) = _
    rw [polynomial_rings_eq_lem_1780, Equiv.apply_symm_apply]
    rfl

theorem matrix_exists_of_mvpoly_poly_lem (T : PolynomialRingsNs1592 g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} (hN : 0 < N) (hN2 : 2 * T.N₀ ∣ N)
    (hc : T.c ∣ N) {s : ℕ} {R : CoreArithmeticNs3768 g M → MatrixStruct28 g M → MatrixStruct28 g M →
      CoreArithmeticNs3768 g M → MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ} (hR : IsMvpolyPolyPropPred154 s R)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (c₀ : CoreArithmeticNs3768 g M) (φ : T.cone.Φ)
    (i : matrixDef_596 g) :
    ∃ (v : Matrix (Fin g) (Fin g) (CoreArithmeticStruct348 g)) (d : CoreArithmeticNs3768 g M → Derivation ℤ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g)),
      (∀ c j, d c (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (X (.inl (T.val_fld_4770.symm (T.val_fld_2292 φ j)))))) =
        if i = j then algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.cone.W φ)) else 0) ∧
      (∀ o c a, d c (coreArithmeticDef_2682 M a / coreArithmeticDef_2682 M c) ∈
        artin_galois_eq_lem_7100 (matrixLinearDef_4 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N o)) (coreArithmeticDef_2682 M) c) ∧
      (∀ c z, d c z = d c₀ z - ∑ j, ∑ l, v j l *
        (coreArithmeticDef_2636 l (coreArithmeticDef_2682 M c / coreArithmeticDef_2682 M c₀) /
          (coreArithmeticDef_2682 M c / coreArithmeticDef_2682 M c₀) * coreArithmeticDef_2636 j z)) ∧
      (∀ o (e e' : CoreArithmeticNs3768 g M), coreArithmeticDef_194 M e ⬝ᵥ v *ᵥ coreArithmeticDef_194 M e' ∈
        matrixLinearDef_4 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N o)) ∧
      ∀ a (e e' : MatrixStruct28 g M), 2 ^ g * algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g)
          (Ideal.Quotient.mk T.cone.I (X (.inl a))) ^ 2 * (coreArithmeticDef_194 M e.1 ⬝ᵥ v *ᵥ coreArithmeticDef_194 M e'.1) =
        ∑ c, algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (Ideal.Quotient.mk T.cone.I ((mvpolyPolyDef_358 T R U).R a e e' c)) *
          d c₀ (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (Ideal.Quotient.mk T.cone.I (X (.inl c)))) := by
  set f := T.val_fld_2292 φ
  have B := fun o => (T.witt_subspace_eq_lem_3552 (M := M) hN hN2 o).choose
  have hW := fun o => polynomial_rings_mem_lem_488 T hN hc o
  let d : CoreArithmeticNs3768 g M → Derivation ℤ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g) :=
    fun c => (T.c : ℤ) • (matrixLinearDef_584 f i c).restrictScalars ℤ
  have hd : ∀ c z, d c z = (T.c : CoreArithmeticStruct348 g) * matrixLinearDef_584 f i c z := by
    intro c z
    show (T.c : ℤ) • matrixLinearDef_584 f i c z = _
    rw [zsmul_eq_mul, Int.cast_natCast]
  have core_arithmetic_eq_lem_15176 : ∀ e e' : CoreArithmeticNs3768 g M, coreArithmeticDef_194 M e ⬝ᵥ ((T.c : CoreArithmeticStruct348 g) • matrixDetMatrixDef_10 f i) *ᵥ
      coreArithmeticDef_194 M e' = (T.c : CoreArithmeticStruct348 g) * detSumDef_6 f i (matrixLinearDef_1090 g • submoduleDef_224 M e e') := by
    intro e e'
    rw [Matrix.smul_mulVec, dotProduct_smul, matrix_linear_eq_lem_12566, smul_eq_mul]
  refine ⟨(T.c : CoreArithmeticStruct348 g) • matrixDetMatrixDef_10 f i, d, fun c j => ?_, fun o c a => ?_, fun c z => ?_, fun o e e' => ?_,
    fun a e e' => ?_⟩
  · rw [hd, polynomial_rings_eq_lem_1780, Equiv.apply_symm_apply, matrix_linear_eq_lem_4684, polynomial_rings_eq_lem_1278]
    split_ifs
    · rfl
    · simp
  · rw [hd]
    exact mul_mem (Subalgebra.natCast_mem _ _) (matrix_linear_mem_lem_372 hM h2 (B o) (hW o) f i c a)
  · rw [hd, hd, sum_eq_lem_822 f i c c₀ z, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [core_arithmetic_eq_lem_15176]
    obtain ⟨b, hb⟩ := matrix_linear_mem_lem_2636 (hW o) f i ((B o).matrix_linear_mem_lem_914 hM h2 e e')
    rw [← hb]
    exact mul_mem (Subalgebra.natCast_mem _ _) b.2
  · have key := sum_eq_of_mvpoly_poly_lem_100 hR (T.val_fld_4770 a) e e'
    rw [core_arithmetic_eq_lem_15176]
    simp only [ideal_eq_of_mvpoly_poly_lem_80, hd, polynomial_rings_eq_lem_1780, matrix_linear_eq_lem_13420]
    calc (2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M (T.val_fld_4770 a)) ^ 2 *
          ((T.c : CoreArithmeticStruct348 g) * detSumDef_6 f i (matrixLinearDef_1090 g • submoduleDef_224 M e.1 e'.1))
        = (T.c : CoreArithmeticStruct348 g) * detSumDef_6 f i
            (((2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M (T.val_fld_4770 a)) ^ 2) •
              (matrixLinearDef_1090 g • submoduleDef_224 M e.1 e'.1)) := by
          simp only [matrix_linear_eq_lem_9162]
          ring
      _ = ∑ c', aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (algebraMap ℂ (CoreArithmeticStruct348 g) (matrixLinearDef_1310 M))
            fun b => injDef_124 g (matrixSumMatrixDef_10 M b)) (R (T.val_fld_4770 a) e e' c') *
              ((T.c : CoreArithmeticStruct348 g) * detSumDef_6 f i (matrixLinearDef_148 M c')) := by
          rw [key, sum_eq_lem_2366, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [matrix_linear_eq_lem_9162]
          ring
      _ = _ := (Equiv.sum_comp T.val_fld_4770 fun c' => aeval (fun o : Option (CoreArithmeticNs3768 g M) =>
            o.elim (algebraMap ℂ (CoreArithmeticStruct348 g) (matrixLinearDef_1310 M)) fun b => injDef_124 g (matrixSumMatrixDef_10 M b))
              (R (T.val_fld_4770 a) e e' c') * ((T.c : CoreArithmeticStruct348 g) * detSumDef_6 f i (matrixLinearDef_148 M c'))).symm

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs424
