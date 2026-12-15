import Proofs.WittSubspace.AllDegreesFormLinIndepEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

universe u

section h_step_hyp_59396
variable {K G T : Type} [Field K] [CommRing G]

private theorem submodule_eq_lem_394 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 coeff_ne_zero_of_val_lem)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0)) (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def IsMatrixMatrixLePred10 {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : ConvexMeasureNs826.{u} K}

private theorem matrix_linear_eq_of_matrix_lem_338 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ} (IsConvexMeasureExistsPred82 : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (IsMatrixMatrixLePred10 s R) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), arithmeticAction M.W (R τ) x = fun k => arithmeticAction M.W (IsMatrixMatrixLePred10 s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        arithmeticAction M.W (R τ) w = (if τ = σ then (1 : K) else 0) • arithmeticAction M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, arithmeticAction M.W (R τ) w = v τ • arithmeticAction M.W (R τ) (z σ) := by
        intro v core_arithmetic_eq_lem_15176
        induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
        | mem v core_arithmetic_eq_lem_15176 =>
          obtain ⟨a, rfl⟩ := core_arithmetic_eq_lem_15176
          exact ⟨arithmeticAction M.W (ρ a) (z σ), IsConvexMeasureExistsPred82 a ⟨z σ, hz σ, rfl⟩, fun τ => by rw [← core_arithmetic_eq_lem_24950, hR, convex_measure_eq_lem_5700]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ core_arithmetic_eq_lem_15176 hv' =>
          obtain ⟨w, hw, e⟩ := core_arithmetic_eq_lem_15176
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw', fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ core_arithmetic_eq_lem_15176 =>
          obtain ⟨w, hw, e⟩ := core_arithmetic_eq_lem_15176
          exact ⟨c • w, Z.1.smul_mem c hw, fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [submodule_eq_lem_394 s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem sum_le_of_matrix_lem_8 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ} (IsConvexMeasureExistsPred82 : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun τ : s => Z'.map (R τ)) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun τ : s => Z.map (R τ)) :=
        (CoreArithmeticNs3730.sum_eq_lem_2270 _ _ _).symm
    _ = M.rel (Z'.map (IsMatrixMatrixLePred10 s R)) (Z.map (IsMatrixMatrixLePred10 s R)) := by
        rw [matrix_linear_eq_of_matrix_lem_338 s χ hχ R ρ hR hZ', matrix_linear_eq_of_matrix_lem_338 s χ hχ R ρ hR IsConvexMeasureExistsPred82]
    _ ≤ M.rel Z' Z := CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _

end h_step_hyp_59396


section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem matrix_eq_lem_1584 {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    lin_indep_eq_lem b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k = i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [lin_indep_eq_lem]
  · simp [lin_indep_eq_lem, h]

private theorem matrix_linear_eq_of_matrix_lem_346 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matrixMatrixDef_262 L (s * t) = matrixMatrixDef_262 L s * matrixMatrixDef_262 L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem core_arithmetic_eq_of_matrix_lem_664 {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℤ) :
    lin_indep_eq_lem b (matrixMatrixDef_262 𝔽 t) = matrixMatrixDef_262 ℚ (matrixMatrixDef_176 n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [lin_indep_eq_lem, matrixMatrixDef_176, matrixMatrixDef_262, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem matrix_linear_eq_lem_5256 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem matrix_eq_of_finrank_lem {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    lin_indep_eq_lem b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) = matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [matrix_eq_lem_1584, matrixMatrixDef_262, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← matrix_linear_eq_lem_5256 hb]
    push_cast
    rfl
  · simp

private theorem finrank_matrix_eq_lem_6 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    lin_indep_eq_lem ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t =
      matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t * lin_indep_eq_lem ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrix_eq_lem_1584, matrixMatrixDef_176, mul_comm]

private theorem matrix_linear_eq_of_finrank_matrix_lem (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    matrixZmodDef_6 ω π κ * matrixMatrixDef_262 (PrimeZmodPrimeStruct π.1) (lin_indep_eq_lem ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) = π.tensor_liouville_le_lem_2 a • matrixZmodDef_6 ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.tensor_liouville_le_lem_2 (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : PrimeZmodPrimeStruct π.1) = π.tensor_liouville_le_lem_2 a * π.tensor_liouville_le_lem_2 (ω j) := by
    have h1 : ∀ j', π.tensor_liouville_le_lem_2 (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : PrimeZmodPrimeStruct π.1) =
        π.tensor_liouville_le_lem_2 ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixZmodDef_6, matrix_eq_lem_1584, matrixMatrixDef_262, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixZmodDef_6, matrix_eq_lem_1584, matrixMatrixDef_262, h]

private theorem finrank_eq_of_matrix_lem_14 (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    matrixMatrixDef_262 (PrimeZmodPrimeStruct π.1) t * matrixZmodDef_6 ω π ι = matrixZmodDef_6 ω π κ * matrixMatrixDef_262 (PrimeZmodPrimeStruct π.1) (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixZmodDef_6, matrixMatrixDef_176, matrixMatrixDef_262, mul_comm]

end Extension

section Stable
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω)

private theorem matrix_le_lem_116 {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← matrix_eq_of_finrank_lem E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
  exact U.1.smul_mem _ hx

private theorem matrix_le_of_prime_lem_4 (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (lin_indep_eq_lem ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.convex_measure_le_of_matrix_lem_34 P _ _).1.trans ((A.red P).monotone (matrix_le_lem_116 E U a))

end Stable

theorem finrank_eq_lem_282 : IsFinrankEqPred28 := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (matrixMatrixDef_262 𝔽 t)) = (E.st.e ι S).map (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, core_arithmetic_eq_of_matrix_lem_664]
  refine le_trans ?_ (A.convex_measure_le_of_matrix_lem_34 P (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* WittSubspaceNs46 P, E.zmodZmodDef ⟨P, τ⟩ (S.map (matrixMatrixDef_262 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t)))).map (matrixZmodDef_6 ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [WittSubspaceNs622.zmodZmodDef, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* WittSubspaceNs46 P, (E.zmodZmodDef ⟨P, τ⟩ S).map (matrixMatrixDef_262 _ t) =
      ((A.red P (E.st.e ι S)).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t))).map (matrixZmodDef_6 ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [WittSubspaceNs622.zmodZmodDef, CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, finrank_eq_of_matrix_lem_14]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t)))).map
      (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (lin_indep_eq_lem ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact matrix_le_of_prime_lem_4 E P _ a
  have IsConvexMeasureExistsPred82 : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t))).map
      (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (lin_indep_eq_lem ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_linear_eq_of_matrix_lem_346, finrank_matrix_eq_lem_6, matrix_linear_eq_of_matrix_lem_346, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (matrix_le_of_prime_lem_4 E P S a)
  refine sum_le_of_matrix_lem_8 s (fun τ => Pair.tensor_liouville_le_lem_2 ⟨P, τ⟩) ?_ (fun τ => matrixZmodDef_6 ω ⟨P, τ⟩ κ)
    (fun a => matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (lin_indep_eq_lem ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) (fun τ a => matrix_linear_eq_of_finrank_matrix_lem ⟨P, τ⟩ a)
    IsConvexMeasureExistsPred82 hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end Arithmetic2.AllDegreesForm
