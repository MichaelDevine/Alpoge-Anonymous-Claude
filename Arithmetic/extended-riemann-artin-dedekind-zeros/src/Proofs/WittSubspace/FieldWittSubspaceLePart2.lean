module
public import Proofs.CoreArithmetic.FieldMatrixMatrix244
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem witt_subspace_le_of_matrix_lem_20 {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [matrix_sum_iff_lem_12, Finset.sum_apply]

theorem matrix_le_lem_160 (S : T.Sub (κ × D)) : matrixDef_708 T ω 1 S = S := by
  classical
  show CoreArithmeticNs170.Sub.map _ _ = _
  rw [one_smul, polynomial_rings_le_lem_974, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem witt_subspace_le_of_matrix_lem_8 {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [matrix_eq_zero_lem_80]
  exact Submodule.add_mem_sup (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩)

theorem witt_subspace_le_lem_1054 (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_708 T ω (a + b) S ≤ matrixDef_708 T ω a S ⊔ matrixDef_708 T ω b S := by
  classical
  show CoreArithmeticNs170.Sub.map _ _ ≤ CoreArithmeticNs170.Sub.map _ _ ⊔ CoreArithmeticNs170.Sub.map _ _
  rw [add_smul, matrix_linear_prop_lem_726]
  exact witt_subspace_le_of_matrix_lem_8 _ _ S

theorem witt_subspace_eq_lem_1272 (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_708 T ω a (matrixDef_708 T ω b S) = matrixDef_708 T ω (a * b) S := by
  classical
  show CoreArithmeticNs170.Sub.map _ (CoreArithmeticNs170.Sub.map _ _) = CoreArithmeticNs170.Sub.map _ _
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_linear_prop_lem_2382]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem matrix_eq_lem_1728 [DecidableEq D] (q : ℤ) :
    matrixDef_8 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← polynomial_rings_le_lem_974 ω]
  exact map_zsmul (AddMonoidHom.mk' (matrixDef_8 ω (ι := κ) (κ := κ)) (matrix_linear_prop_lem_726 ω)) q 1

theorem witt_subspace_le_lem_282 (a : O) (r : ℝ) :
    matrixDef_708 T ω a (T.tensorPower r (T.o.pow (κ × D))) ≤ T.tensorPower r (T.o.pow (κ × D)) := by
  have h_step_hyp_12022 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.convex_measure_le_lem_3976
  show CoreArithmeticNs170.Sub.map _ _ ≤ _
  rw [← Closed2.convex_measure_eq_of_matrix_lem_154 r _ h_step_hyp_12022]
  exact (Closed2.submodule_abs_le_lem_32 r (T.matrix_mem_fld_2 _ _ h_step_hyp_12022) h_step_hyp_12022).2 (witt_subspace_le_of_matrix_lem_20 T _)

theorem witt_subspace_le_of_ideal_prime_lem_8 {p : ℕ} (hp : p.Prime) (hT : T.MatrixLinearNs p) (N : ℕ) {c : O}
    (hc : c ∈ Ideal.span {((p : ℕ) : O) ^ N}) :
    matrixDef_708 T ω c (T.o.pow (κ × D)) ≤ T.tensorPower (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have h_step_hyp_12022 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.convex_measure_le_lem_3976
  have h_mvpoly_poly_hyp_58 : matrixDef_708 T ω d (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.matrix_mem_fld_2 _ _ h_step_hyp_12022
  have hq : ((p : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key := hT _ h_mvpoly_poly_hyp_58 _ hq
  have core_arithmetic_eq_lem_15176 : padicValInt p ((p : ℤ) ^ N) = N := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 : padicValInt p ((p : ℤ) ^ N) = padicValNat p (p ^ N) := by
      simp [padicValInt, Int.natAbs_pow]
    rw [h2, padicValNat.prime_pow]
  have hP : ((p : ℕ) : O) ^ N = (((p : ℤ) ^ N : ℤ) : O) := by push_cast; rfl
  have e1 : matrixDef_708 T ω (((p : ℤ) ^ N : ℤ) : O) (matrixDef_708 T ω d (T.o.pow (κ × D))) =
      T.tensorPower (N : ℝ) (matrixDef_708 T ω d (T.o.pow (κ × D))) := by
    show CoreArithmeticNs170.Sub.map _ _ = _
    rw [matrix_eq_lem_1728, key, core_arithmetic_eq_lem_15176]
  rw [mul_comm, ← witt_subspace_eq_lem_1272, hP, e1]
  exact (Closed2.submodule_abs_le_lem_32 _ h_mvpoly_poly_hyp_58 h_step_hyp_12022).2 (witt_subspace_le_of_matrix_lem_20 T _)

theorem witt_subspace_le_lem_1228 {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : CoreArithmeticStruct310 T ω ε u) (N : ℕ) :
    u κ ≤ matrixDef_708 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D)) :=
  le_sup_left.trans ((hu κ).2 N).le

theorem witt_subspace_le_lem_1090 {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) :
    u κ ≤ T.o.pow (κ × D) := by
  have h_step_hyp_12022 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.convex_measure_le_lem_3976
  have h_step_hyp_11948 : T.tensorPower ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact Closed2.convex_measure_mem_lem_46 h_step_hyp_12022
  exact (witt_subspace_le_lem_1228 T ω hu 0).trans (sup_le (witt_subspace_le_of_matrix_lem_20 T _) h_step_hyp_11948.le)

theorem witt_subspace_prop_lem_248 {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : CoreArithmeticStruct310 T ω ε u) : IsMatrixLePred38 T ω (u κ) := by
  intro a
  have h_mem_hyp_2970 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine Closed2.convex_measure_le_lem_3230 (T.matrix_mem_fld_2 _ _ h_mem_hyp_2970) h_mem_hyp_2970 fun n => ?_
  show _ ≤ u κ ⊔ T.tensorPower (n : ℝ) (T.o.pow (κ × D))
  rw [(hu κ).2 n]
  have h1 : matrixDef_708 T ω a (u κ) ≤ matrixDef_708 T ω a (matrixDef_708 T ω (ε n) (T.o.pow (κ × D))) ⊔
      matrixDef_708 T ω a (T.tensorPower (n : ℝ) (T.o.pow (κ × D))) :=
    (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (witt_subspace_le_lem_1228 T ω hu n)).trans (CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _).le
  refine h1.trans (sup_le_sup ?_ (witt_subspace_le_lem_282 T ω a _))
  rw [witt_subspace_eq_lem_1272, mul_comm, ← witt_subspace_eq_lem_1272]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (witt_subspace_le_of_matrix_lem_20 T _)

theorem witt_subspace_prop_of_prime_lem_44 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) :
    T.ConvexMeasureNs26 (u κ) ∧ IsMatrixLePred38 T ω (u κ) := by
  have h_step_hyp_12022 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.convex_measure_le_lem_3976
  have h_mem_hyp_2970 : u κ ∈ T.C (κ × D) := (hu κ).1
  have huo : u κ ≤ T.o.pow (κ × D) := witt_subspace_le_lem_1090 T ω hu
  refine ⟨⟨h_mem_hyp_2970, huo, fun t ht => ?_⟩, witt_subspace_prop_lem_248 T ω hu⟩
  have h_step_hyp_48720 : T.tensorPower t (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.submodule_lt_lem_10 t _ h_step_hyp_12022
  have hSC : u κ ⊓ T.tensorPower t (T.o.pow (κ × D)) ∈ T.C (κ × D) := (T.C (κ × D)).infClosed h_mem_hyp_2970 h_step_hyp_48720
  have h_step_hyp_58062 : T.tensorPower t (u κ) ∈ T.C (κ × D) := T.submodule_lt_lem_10 t _ h_mem_hyp_2970
  refine le_antisymm ?_ (le_inf (T.polynomial_rings_le_lem_388 t ht _ h_mem_hyp_2970) ((Closed2.submodule_abs_le_lem_32 t h_mem_hyp_2970 h_step_hyp_12022).2 huo))
  refine Closed2.convex_measure_le_lem_3230 hSC h_step_hyp_58062 fun n => ?_
  show _ ≤ T.tensorPower t (u κ) ⊔ T.tensorPower (n : ℝ) (T.o.pow (κ × D))
  set S := u κ ⊓ T.tensorPower t (T.o.pow (κ × D)) with hS
  have prop_fld_2238 : T.tensorPower (n : ℝ) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.submodule_lt_lem_10 _ _ h_step_hyp_12022
  have h_step_hyp_22614 : matrixDef_708 T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.matrix_mem_fld_2 _ _ h_step_hyp_12022
  have h_step_hyp_10702 : ε n * (1 - ε n) ∈ Ideal.span {((P : ℕ) : O) ^ n} := by
    rw [show ε n * (1 - ε n) = -(ε n * ε n - ε n) by ring]
    exact neg_mem (hε n).1
  have hB : matrixDef_708 T ω (1 - ε n) S ≤ T.tensorPower (n : ℝ) (T.o.pow (κ × D)) := by
    refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (inf_le_left.trans (witt_subspace_le_lem_1228 T ω hu n))).trans ?_
    refine (CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _).le.trans (sup_le ?_ (witt_subspace_le_lem_282 T ω _ _))
    show matrixDef_708 T ω (1 - ε n) (matrixDef_708 T ω (ε n) (T.o.pow (κ × D))) ≤ _
    rw [witt_subspace_eq_lem_1272, mul_comm]
    exact witt_subspace_le_of_ideal_prime_lem_8 T ω P.prop hT n h_step_hyp_10702
  have hA : matrixDef_708 T ω (ε n) S ≤ T.tensorPower t (u κ) ⊔ T.tensorPower (n : ℝ) (T.o.pow (κ × D)) := by
    have h1 : matrixDef_708 T ω (ε n) S ≤ T.tensorPower t (matrixDef_708 T ω (ε n) (T.o.pow (κ × D))) := by
      refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans (le_of_eq ?_)
      exact (Closed2.convex_measure_eq_of_matrix_lem_154 t _ h_step_hyp_12022).symm
    have h2 : T.tensorPower t (matrixDef_708 T ω (ε n) (T.o.pow (κ × D))) ≤
        T.tensorPower t (u κ ⊔ T.tensorPower (n : ℝ) (T.o.pow (κ × D))) :=
      (Closed2.submodule_abs_le_lem_32 t h_step_hyp_22614 ((T.C (κ × D)).supClosed h_mem_hyp_2970 prop_fld_2238)).2
        (le_sup_left.trans ((hu κ).2 n).symm.le)
    have h3 : T.tensorPower t (u κ ⊔ T.tensorPower (n : ℝ) (T.o.pow (κ × D))) ≤
        T.tensorPower t (u κ) ⊔ T.tensorPower (n : ℝ) (T.o.pow (κ × D)) := by
      rw [Closed2.convex_measure_eq_lem_2176 t h_mem_hyp_2970 prop_fld_2238, ← Closed2.core_arithmetic_eq_lem_15122 t _ h_step_hyp_12022]
      exact sup_le_sup_left (Closed2.convex_measure_le_lem_3892 (by linarith) h_step_hyp_12022) _
    exact h1.trans (h2.trans h3)
  have hsplit : S ≤ matrixDef_708 T ω (ε n) S ⊔ matrixDef_708 T ω (1 - ε n) S := by
    have h1 : ε n + (1 - ε n) = 1 := by ring
    calc S = matrixDef_708 T ω (ε n + (1 - ε n)) S := by rw [h1, matrix_le_lem_160]
      _ ≤ _ := witt_subspace_le_lem_1054 T ω _ _ S
  exact hsplit.trans (sup_le hA (hB.trans le_sup_right))

end AnalyticZeroFree.Field
