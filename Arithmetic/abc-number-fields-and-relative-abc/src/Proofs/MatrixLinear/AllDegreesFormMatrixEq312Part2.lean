import Proofs.WittSubspace.AllDegreesFormLinIndepEqPart2

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

namespace MatrixLinearNs1866

private theorem matrix_eq_lem_312 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matrixMatrixDef_262 R (s * t) = matrixMatrixDef_262 R s * matrixMatrixDef_262 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem matrix_inj_exists_lem_8 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matrixMatrixDef_262 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem matrix_linear_eq_lem_5248 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matrixMatrixDef_262 R (IsCoreArithmeticExistsPred526 ℤ f) =
    IsCoreArithmeticExistsPred526 R f :=
  submodule_iff_lem_204 (Int.castRingHom R) f

private theorem matrix_eq_lem_1218 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matrixMatrixDef_262 R (Matrix.transpose (IsCoreArithmeticExistsPred526 ℤ f)) = Matrix.transpose (IsCoreArithmeticExistsPred526 R f) := by
  show (Matrix.transpose (IsCoreArithmeticExistsPred526 ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (matrix_linear_eq_lem_5248 R f)

private theorem convex_measure_mem_lem_58 (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) :
    IsCoreArithmeticExistsPred526 R e.symm * IsCoreArithmeticExistsPred526 R e = 1 := by
  rw [matrix_eq_lem_2946, e.self_comp_symm, matrix_eq_lem_1206]

private theorem matrix_linear_eq_lem_7922 (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α]
    (e : α ≃ β) :
    IsCoreArithmeticExistsPred526 R e * IsCoreArithmeticExistsPred526 R e.symm = 1 := by
  rw [matrix_eq_lem_2946, e.symm_comp_self, matrix_eq_lem_1206]

private theorem matrix_linear_eq_of_matrix_prime_lem_10 (A : MatrixLinearNs110) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (primeSpectrumIdealPrimeDef : t * s = 1)
    (X : A.M.Sub ι) :
    A.red P (X.map (matrixMatrixDef_262 ℚ t)) = (A.red P X).map (matrixMatrixDef_262 _ t) := by
  refine le_antisymm ?_ (A.convex_measure_le_of_matrix_lem_34 P t X).1
  have h := (A.convex_measure_le_of_matrix_lem_34 P s (X.map (matrixMatrixDef_262 ℚ t))).1
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_eq_lem_312, hst, matrix_inj_exists_lem_8, CoreArithmeticNs170.Sub.matrix_eq_lem] at h
  calc A.red P (X.map (matrixMatrixDef_262 ℚ t))
      = ((A.red P (X.map (matrixMatrixDef_262 ℚ t))).map (matrixMatrixDef_262 _ s)).map (matrixMatrixDef_262 _ t) := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_eq_lem_312, primeSpectrumIdealPrimeDef, matrix_inj_exists_lem_8, CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ (A.red P X).map (matrixMatrixDef_262 _ t) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h

private theorem matrix_linear_eq_of_prime_lem_106 (A : MatrixLinearNs110) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℚ e)) = (A.red P Z).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 _ e) := by
  classical
  rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (convex_measure_mem_lem_58 ℚ e) (matrix_linear_eq_lem_7922 ℚ e),
    ← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (convex_measure_mem_lem_58 _ e) (matrix_linear_eq_lem_7922 _ e), ← matrix_linear_eq_lem_5248,
    matrix_linear_eq_of_matrix_prime_lem_10 A P (matrix_linear_eq_lem_7922 ℤ e) (convex_measure_mem_lem_58 ℤ e), matrix_linear_eq_lem_5248]

private theorem matrix_linear_eq_lem_3356 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : lin_indep_eq_lem b (IsCoreArithmeticExistsPred526 S f) =
        IsCoreArithmeticExistsPred526 R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526]
    · simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526, h', Ne.symm h']
  · simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526, h]

private theorem sum_eq_of_finrank_lem_16 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (PrimeZmodPrimeStruct π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : arithmeticAction W (matrixZmodDef_6 ω π ι) x i = ∑ j,
        π.tensor_liouville_le_lem_2 (ω j) • x (i, j) := by
  classical
  rw [matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  simp [matrixZmodDef_6, ite_smul]

private theorem sum_eq_of_finrank_lem_8 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : PrimeZmodPrimeStruct π.1) * π.tensor_liouville_le_lem_2 (ω a) = π.tensor_liouville_le_lem_2 y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]

private theorem matrix_linear_eq_of_finrank_matrix_lem {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    matrixZmodDef_6 ω π κ * matrixMatrixDef_262 (PrimeZmodPrimeStruct π.1) (lin_indep_eq_lem ω t) = t.map π.tensor_liouville_le_lem_2 * matrixZmodDef_6 ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [matrixZmodDef_6, lin_indep_eq_lem, matrixMatrixDef_262, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← sum_eq_of_finrank_lem_8 ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem core_arithmetic_eq_of_finrank_matrix_lem {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) {ι κ : Type}
        [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : lin_indep_eq_lem E.b (matrixLinearDef_18 t) = matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [lin_indep_eq_lem, matrixLinearDef_18, matrixMatrixDef_262, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

private theorem matrix_eq_lem_2830 {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    arithmeticAction W (Matrix.transpose (IsCoreArithmeticExistsPred526 R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [matrix_sum_iff_lem_12]
  by_cases h : j' = j
  · subst h; simp [IsCoreArithmeticExistsPred526, Matrix.transpose_apply]
  · simp [IsCoreArithmeticExistsPred526, Matrix.transpose_apply, h]

private theorem matrix_linear_eq_of_prime_lem_100 (A : MatrixLinearNs110) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J]
    (U : A.M.Sub ι) :
    A.red P (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => U) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun j => ?_
    have hU : (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => U).map (IsCoreArithmeticExistsPred526 ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [matrix_linear_eq_lem_7196]
      exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hy j
    have hle : (A.red P (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => U)).map (IsCoreArithmeticExistsPred526 _ fun i : ι => (i, j)) ≤
        A.red P U := by
      rw [← matrix_linear_eq_lem_5248]
      refine le_trans (A.convex_measure_le_of_matrix_lem_34 P _ _).1 ((A.red P).monotone ?_)
      rwa [matrix_linear_eq_lem_5248]
    have := hle ⟨x, hx, rfl⟩
    rwa [matrix_linear_eq_lem_7196] at this
  · intro x hx
    have hx' : x = ∑ j, arithmeticAction (A.res P).M.W (Matrix.transpose (IsCoreArithmeticExistsPred526 (PrimeZmodPrimeStruct P) fun i : ι => (i, j)))
        (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, matrix_eq_lem_2830]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (IsCoreArithmeticExistsPred526 ℚ fun i : ι => (i, j))) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [matrix_eq_lem_2830] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [matrix_eq_lem_2830, h]
    have hle : (A.red P U).map (Matrix.transpose (IsCoreArithmeticExistsPred526 _ fun i : ι => (i, j))) ≤
        A.red P (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => U) := by
      rw [← matrix_eq_lem_1218]
      refine le_trans (A.convex_measure_le_of_matrix_lem_34 P _ _).1 ((A.red P).monotone ?_)
      rwa [matrix_eq_lem_1218]
    exact hle ⟨_, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hx j, rfl⟩

private theorem finrank_eq_lem_114 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : CoreArithmeticNs170.{0} (PrimeZmodPrimeStruct π.1)} (V : M.Sub Unit) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (finrank ℚ 𝔽) => V).map (matrixZmodDef_6 ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : arithmeticAction M.W (matrixZmodDef_6 ω π Unit) x = ∑ j, π.tensor_liouville_le_lem_2 (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [sum_eq_of_finrank_lem_16]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hx j)
  · intro v core_arithmetic_eq_lem_15176
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : PrimeZmodPrimeStruct π.1) • v p.1, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : PrimeZmodPrimeStruct π.1) core_arithmetic_eq_lem_15176
    · funext i
      rw [sum_eq_of_finrank_lem_16]
      calc ∑ j, π.tensor_liouville_le_lem_2 (ω j) • ((ω.repr 1 j : ℤ) : PrimeZmodPrimeStruct π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : PrimeZmodPrimeStruct π.1) * π.tensor_liouville_le_lem_2 (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [sum_eq_of_finrank_lem_8, map_one, one_smul]

private theorem matrix_linear_eq_of_finrank_lem_2 {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) (π : Pair 𝔽)
    {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.zmodZmodDef π (S.convex_measure_eq_lem_4092 S' : E.B.M.Sub (ι ⊕ κ)) = (E.zmodZmodDef π S).convex_measure_eq_lem_4092 (E.zmodZmodDef π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.convex_measure_eq_lem_4092 S') = ((E.st.e ι S).convex_measure_eq_lem_4092 (E.st.e κ S')).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℚ e) := by
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, map_inf, E.st.comap, E.st.comap, matrix_linear_eq_lem_3356, matrix_linear_eq_lem_3356]
    ext x
    simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
    rfl
  simp only [WittSubspaceNs622.zmodZmodDef]
  rw [hY, matrix_linear_eq_of_prime_lem_106, A.matrix_linear_eq_of_finrank_lem_2]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450.1 hx)
    refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [sum_eq_of_finrank_lem_16, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', core_arithmetic_eq_lem_15176, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450.2 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.2 ⟨hu, core_arithmetic_eq_lem_15176⟩)
    · funext s
      rcases s with i | k
      · calc _ = arithmeticAction _ (matrixZmodDef_6 ω π ι) u i := by rw [sum_eq_of_finrank_lem_16, sum_eq_of_finrank_lem_16]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = arithmeticAction _ (matrixZmodDef_6 ω π κ) u' k := by rw [sum_eq_of_finrank_lem_16, sum_eq_of_finrank_lem_16]; rfl
          _ = y (Sum.inr k) := congrFun hv' k

end MatrixLinearNs1866

open MatrixLinearNs1866 in
theorem matrix_linear_eq_lem_14010 : IsWittSubspaceEqPred160 := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => matrix_linear_eq_of_finrank_lem_2 E π S S', fun ι κ _ _ t S => ?_,
      fun U => ?_⟩
  · simp only [WittSubspaceNs622.zmodZmodDef]
    rw [E.act, A.convex_measure_eq_zero_lem_36, ← ((A.res π.1).act.hom g).core_arithmetic_eq_lem_4674]
  · simp only [WittSubspaceNs622.zmodZmodDef]
    rw [E.st.map, core_arithmetic_eq_of_finrank_matrix_lem]
    calc ((A.red π.1 (E.st.e ι S)).map (matrixZmodDef_6 ω π ι)).map (t.map π.tensor_liouville_le_lem_2)
        = ((A.red π.1 (E.st.e ι S)).map (matrixMatrixDef_262 _ (lin_indep_eq_lem ω t))).map (matrixZmodDef_6 ω π κ) := by
          rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_linear_eq_of_finrank_matrix_lem]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω t)))).map (matrixZmodDef_6 ω π κ) :=
          CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (A.convex_measure_le_of_matrix_lem_34 π.1 _ _).1
  · simp only [WittSubspaceNs622.zmodZmodDef]
    rw [E.matrix_linear_eq_lem_2918, matrix_linear_eq_of_prime_lem_100, finrank_eq_lem_114]

end Arithmetic2.AllDegreesForm
