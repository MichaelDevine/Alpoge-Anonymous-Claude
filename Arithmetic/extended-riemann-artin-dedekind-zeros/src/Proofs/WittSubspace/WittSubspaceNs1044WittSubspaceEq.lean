module

public import Proofs.WittSubspace.CoreArithmeticNs1810WittSubspaceLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs1044

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 Matrix
open scoped ENNReal

variable {A : MatrixLinearNs110} {ι J κ : Type} [Fintype ι] [Fintype J] [Fintype κ] [DecidableEq ι] [DecidableEq J]

theorem witt_subspace_eq_lem_1100 (v : J) :
    IsCoreArithmeticExistsPred526 ℤ (fun i : ι => (i, v)) * (IsCoreArithmeticExistsPred526 ℤ (fun i : ι => (i, v)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, v)]
  · by_cases h : i = i' <;> simp [IsCoreArithmeticExistsPred526, Matrix.transpose_apply, h]
  · intro b _ hb
    simp [IsCoreArithmeticExistsPred526, Matrix.transpose_apply, hb]
  · simp

theorem matrix_eq_lem_2046 (c : ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (c • t) = (c : ℚ) • matrixMatrixDef_262 ℚ t := by
  ext i j
  simp [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply]

theorem matrix_lt_lem_90 {μ : Type} (f : μ → ι) : matrixMatrixDef_262 ℚ (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 ℚ f := by
  ext i j
  by_cases h : j = f i <;> simp [matrixMatrixDef_262, IsCoreArithmeticExistsPred526, h]

theorem witt_subspace_eq_of_matrix_lem_134 {μ : Type} (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matrixMatrixDef_262 ℚ (s * t) = matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t := by
  ext i j
  simp [matrixMatrixDef_262, Matrix.mul_apply]

theorem witt_subspace_le_lem_1268 (c : ℤ) (v : J) (T : J → A.M.Sub ι) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 T).map (matrixMatrixDef_262 ℚ (c • IsCoreArithmeticExistsPred526 ℤ (fun i : ι => (i, v)))) ≤ T v := by
  rw [matrix_eq_lem_2046, matrix_lt_lem_90, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [convex_measure_eq_lem_5700, matrix_linear_eq_lem_7196]
  exact (T v).1.smul_mem _ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hx v)

theorem witt_subspace_le_lem_382 (v : J) (T : J → A.M.Sub ι) :
    (T v).map (matrixMatrixDef_262 ℚ (IsCoreArithmeticExistsPred526 ℤ (fun i : ι => (i, v)))ᵀ) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 T := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [matrix_sum_iff_lem_12, Finset.sum_eq_single i]
    · simp [matrixMatrixDef_262, IsCoreArithmeticExistsPred526, Matrix.transpose_apply, Matrix.map_apply]
    · intro b _ hb
      simp [matrixMatrixDef_262, IsCoreArithmeticExistsPred526, Matrix.transpose_apply, Matrix.map_apply, Ne.symm hb]
    · simp
  · have h0 : (fun i => arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (IsCoreArithmeticExistsPred526 ℤ (fun i : ι => (i, v)))ᵀ) x (i, j)) = 0 := by
      funext i
      rw [matrix_sum_iff_lem_12]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [matrixMatrixDef_262, IsCoreArithmeticExistsPred526, Matrix.transpose_apply, Matrix.map_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem witt_subspace_le_of_matrix_lem_14 (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0) (v : J)
    (hQ : Q * P = c • IsCoreArithmeticExistsPred526 ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 T).map (matrixMatrixDef_262 ℚ P) ⊓ (T' v).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ Q) ≤ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 T').map (matrixMatrixDef_262 ℚ P) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf] at hy
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy1
  refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, ?_, rfl⟩
  have h2 := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hy2
  rw [← core_arithmetic_eq_lem_24950, ← witt_subspace_eq_of_matrix_lem_134, hQ, matrix_eq_lem_2046, matrix_lt_lem_90, convex_measure_eq_lem_5700, matrix_linear_eq_lem_7196] at h2
  have h_le_hyp_2628 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h3 : x ∘ (fun i : ι => (i, v)) ∈ (T' v).1 := by
    have h4 := (T' v).1.smul_mem ((c : ℚ)⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ h_le_hyp_2628, one_smul] at h4
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    exact h3
  · rw [hoff j hj]
    exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hx j

theorem witt_subspace_iff_of_submodule_lem {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p q : Submodule R N}
    {x : N} : x ∈ p ⊔ q ↔ ∃ y ∈ p, ∃ z ∈ q, y + z = x :=
  Submodule.mem_sup

theorem witt_subspace_mem_of_submodule_lem_14 {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p : Submodule R N} {x y : N}
    (hx : x ∈ p) (hy : y ∈ p) : x - y ∈ p :=
  p.sub_mem hx hy

theorem convex_measure_le_lem_2076 (T : Closed2) {U U' V : T.Sub ι} (h : U ≤ U') : T.rel U V ≤ T.rel U' V := by
  have h1 := CoreArithmeticNs3730.convex_measure_le_lem_3536 _ U' V U
  rwa [inf_eq_right.2 h, inf_comm, T.prop_fld_2318] at h1

theorem convex_measure_le_lem_3936 (T : Closed2) {U V V' : T.Sub ι} (h : V ≤ V') : T.rel U V' ≤ T.rel U V := by
  calc T.rel U V' ≤ T.rel U V + T.rel V V' := CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
    _ = T.rel U V := by rw [T.convex_measure_eq_zero_lem_766 h, add_zero]

theorem padic_val_le_of_matrix_prime_lem_2 (ℓ : Nat.Primes) (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0)
    (v : J) (hQ : Q * P = c • IsCoreArithmeticExistsPred526 ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.matrixMatrixPrimeDef ℓ P (CoreArithmeticNs170.Sub.coreArithmeticDef_34 T) ≤ A.matrixMatrixPrimeDef ℓ P (CoreArithmeticNs170.Sub.coreArithmeticDef_34 T') +
      ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (ConvexMeasureNs826.matrixLinearDef_900 (T v) - ConvexMeasureNs826.matrixLinearDef_900 (T' v))) := by
  classical
  have h_step_hyp_26376 : CoreArithmeticNs170.Sub.coreArithmeticDef_34 T' ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 T := CoreArithmeticNs170.Sub.matrix_linear_le_lem_38 fun w => by
    by_cases hw : w = v
    · subst hw
      exact hle
    · rw [hoff w hw]
  set sumDef_210 := (A.pl ℓ).T with h_mem_hyp_1064
  set X := A.IsPolynomialRingsExistsPred102 ℓ ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 T).map (matrixMatrixDef_262 ℚ P)) with hX
  set X' := A.IsPolynomialRingsExistsPred102 ℓ ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 T').map (matrixMatrixDef_262 ℚ P)) with hX'
  set WittSubspaceNs1172 := (A.IsPolynomialRingsExistsPred102 ℓ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 T)).map P with hB1
  set h_step_hyp_36096 := (A.IsPolynomialRingsExistsPred102 ℓ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 T')).map P with h_eq_hyp_8044
  set C := A.IsPolynomialRingsExistsPred102 ℓ (T' v) with hC
  set zmodDef_386 := A.IsPolynomialRingsExistsPred102 ℓ (T v) with h_val_lt_hyp_40
  set D := WittSubspaceNs1172.map Q ⊔ C with hD
  have h_le_hyp_1896 : WittSubspaceNs1172 ≤ X := A.convex_measure_eq_of_matrix_lem_88 ℓ P _
  have h_le_hyp_1796 : h_step_hyp_36096 ≤ WittSubspaceNs1172 := CoreArithmeticNs170.Sub.matrix_le_lem_6 P ((A.IsPolynomialRingsExistsPred102 ℓ).monotone h_step_hyp_26376)
  have h2 : sumDef_210.rel (WittSubspaceNs1172 ⊔ X') WittSubspaceNs1172 ≤ sumDef_210.rel X' h_step_hyp_36096 := by
    have e1 : sumDef_210.rel (WittSubspaceNs1172 ⊔ X') WittSubspaceNs1172 = sumDef_210.rel X' WittSubspaceNs1172 := by
      have h := sumDef_210.rel_map (1 : Matrix κ κ ℤ) X' WittSubspaceNs1172
      rw [CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] at h
      rw [sup_comm]
      exact h
    rw [e1]
    exact convex_measure_le_lem_3936 sumDef_210 h_le_hyp_1796
  have h_eq_hyp_322 : X ⊓ D.tensorLiouvilleDef_10 Q ≤ WittSubspaceNs1172 ⊔ X' := by
    rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22] at hx
    obtain ⟨h_step_hyp_58126, hxD⟩ := hx
    have h_step_hyp_41392 := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hxD
    rw [hD, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200] at h_step_hyp_41392
    obtain ⟨y, hy, z, hz, hyz⟩ := (witt_subspace_iff_of_submodule_lem _).1 h_step_hyp_41392
    obtain ⟨b, hb, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
    have hxb : x - b ∈ (X ⊓ C.tensorLiouvilleDef_10 Q).1 := by
      rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22]
      refine ⟨witt_subspace_mem_of_submodule_lem_14 _ h_step_hyp_58126 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 h_le_hyp_1896 hb), ?_⟩
      refine CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 ?_
      rw [map_sub]
      convert hz using 1
      rw [← hyz]
      abel
    have hXC : X ⊓ C.tensorLiouvilleDef_10 Q ≤ X' := by
      rw [hX, hC, ← A.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ Q]
      exact (A.IsPolynomialRingsExistsPred102 ℓ).monotone (witt_subspace_le_of_matrix_lem_14 P Q hc v hQ T T' hoff)
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200]
    exact (witt_subspace_iff_of_submodule_lem _).2 ⟨b, hb, x - b, CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hXC hxb, by abel⟩
  have h_le_hyp_7076 : C ≤ zmodDef_386 := (A.IsPolynomialRingsExistsPred102 ℓ).monotone hle
  have h_le_hyp_896 : X.map Q ≤ zmodDef_386 := by
    refine (A.convex_measure_eq_of_matrix_lem_88 ℓ Q _).trans ?_
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← witt_subspace_eq_of_matrix_lem_134, hQ]
    exact (A.IsPolynomialRingsExistsPred102 ℓ).monotone (witt_subspace_le_lem_1268 c v T)
  have h_le_hyp_1022 : WittSubspaceNs1172.map Q ≤ zmodDef_386 := by
    rw [hB1, CoreArithmeticNs170.Sub.matrix_eq_lem_46, hQ]
    exact (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone (witt_subspace_le_lem_1268 c v T))
  have h_mem_hyp_3706 : zmodDef_386 ∈ sumDef_210.C ι := (A.prop_fld_224 ℓ (T v)).1.1
  have h_step_hyp_31332 : C ∈ sumDef_210.C ι := (A.prop_fld_224 ℓ (T' v)).1.1
  have hE : sumDef_210.tensorPower (padicValInt ℓ c) zmodDef_386 ≤ WittSubspaceNs1172.map Q := by
    rw [← A.coeffAbsSumDef ℓ zmodDef_386 h_mem_hyp_3706 c hc]
    have hm : c • (1 : Matrix ι ι ℤ) = Q * (P * (IsCoreArithmeticExistsPred526 ℤ (fun i : ι => (i, v)))ᵀ) := by
      rw [← Matrix.mul_assoc, hQ, Matrix.smul_mul, witt_subspace_eq_lem_1100]
    rw [hm, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    refine CoreArithmeticNs170.Sub.matrix_le_lem_6 Q (CoreArithmeticNs170.Sub.matrix_le_lem_6 P ?_)
    exact (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone (witt_subspace_le_lem_382 v T))
  have h3 : sumDef_210.rel X (WittSubspaceNs1172 ⊔ X') ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (ConvexMeasureNs826.matrixLinearDef_900 (T v) - ConvexMeasureNs826.matrixLinearDef_900 (T' v))) := by
    calc sumDef_210.rel X (WittSubspaceNs1172 ⊔ X') ≤ sumDef_210.rel X (X ⊓ D.tensorLiouvilleDef_10 Q) := convex_measure_le_lem_3936 sumDef_210 h_eq_hyp_322
      _ = sumDef_210.rel X (D.tensorLiouvilleDef_10 Q) := sumDef_210.prop_fld_2318 X _
      _ = sumDef_210.rel (X.map Q ⊔ D) D := (sumDef_210.rel_map Q X D).symm
      _ ≤ sumDef_210.rel zmodDef_386 D := convex_measure_le_lem_2076 sumDef_210 (sup_le h_le_hyp_896 (sup_le h_le_hyp_1022 h_le_hyp_7076))
      _ ≤ sumDef_210.rel zmodDef_386 (C ⊔ sumDef_210.tensorPower (padicValInt ℓ c) zmodDef_386) :=
          convex_measure_le_lem_3936 sumDef_210 (by rw [sup_comm, hD]; exact sup_le_sup_right hE C)
      _ ≤ (padicValInt ℓ c : ℝ≥0∞) * sumDef_210.rel zmodDef_386 (C ⊔ sumDef_210.tensorPower 1 zmodDef_386) := ArtinDedekindLSeries.CoreArithmeticNs1810.witt_subspace_le_lem_350 sumDef_210 h_step_hyp_31332 h_mem_hyp_3706 h_le_hyp_7076 _
      _ = (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (sumDef_210.artinGaloisDef_56 zmodDef_386 - sumDef_210.artinGaloisDef_56 C) := by
          rw [ArtinDedekindLSeries.CoreArithmeticNs1810.witt_subspace_eq_lem_1700 sumDef_210 (A.prop_fld_224 ℓ (T' v)).1 (A.prop_fld_224 ℓ (T v)).1 h_le_hyp_7076]
      _ = ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (ConvexMeasureNs826.matrixLinearDef_900 (T v) - ConvexMeasureNs826.matrixLinearDef_900 (T' v))) := by
          rw [(A.prop_fld_224 ℓ (T v)).2, (A.prop_fld_224 ℓ (T' v)).2, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  show sumDef_210.rel X WittSubspaceNs1172 ≤ sumDef_210.rel X' h_step_hyp_36096 + _
  calc sumDef_210.rel X WittSubspaceNs1172 ≤ sumDef_210.rel X (WittSubspaceNs1172 ⊔ X') + sumDef_210.rel (WittSubspaceNs1172 ⊔ X') WittSubspaceNs1172 := CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
    _ ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (ConvexMeasureNs826.matrixLinearDef_900 (T v) - ConvexMeasureNs826.matrixLinearDef_900 (T' v))) + sumDef_210.rel X' h_step_hyp_36096 :=
        add_le_add h3 h2
    _ = _ := add_comm _ _

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs1044
