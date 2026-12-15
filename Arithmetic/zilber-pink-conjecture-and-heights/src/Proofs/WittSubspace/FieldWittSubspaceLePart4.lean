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

theorem witt_subspace_le_of_matrix_lem_28 {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [matrix_sum_iff_lem_12, Finset.sum_apply]

theorem matrix_le_lem_86 (S : T.Sub (κ × D)) : matrixDef_708 T ω 1 S = S := by
  classical
  show CoreArithmeticNs170.Sub.map _ _ = _
  rw [one_smul, polynomial_rings_le_lem_974, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem witt_subspace_le_of_matrix_lem_2 {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [matrix_eq_zero_lem_80]
  exact Submodule.add_mem_sup (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩)

theorem witt_subspace_le_lem_678 (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_708 T ω (a + b) S ≤ matrixDef_708 T ω a S ⊔ matrixDef_708 T ω b S := by
  classical
  show CoreArithmeticNs170.Sub.map _ _ ≤ CoreArithmeticNs170.Sub.map _ _ ⊔ CoreArithmeticNs170.Sub.map _ _
  rw [add_smul, matrix_linear_prop_lem_726]
  exact witt_subspace_le_of_matrix_lem_2 _ _ S

theorem witt_subspace_eq_lem_3368 (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_708 T ω a (matrixDef_708 T ω b S) = matrixDef_708 T ω (a * b) S := by
  classical
  show CoreArithmeticNs170.Sub.map _ (CoreArithmeticNs170.Sub.map _ _) = CoreArithmeticNs170.Sub.map _ _
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_linear_prop_lem_2382]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem matrix_eq_lem_1978 [DecidableEq D] (q : ℤ) :
    matrixDef_8 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← polynomial_rings_le_lem_974 ω]
  exact map_zsmul (AddMonoidHom.mk' (matrixDef_8 ω (ι := κ) (κ := κ)) (matrix_linear_prop_lem_726 ω)) q 1

theorem witt_subspace_le_lem_886 (a : O) (r : ℝ) :
    matrixDef_708 T ω a (T.tensorPower r (T.o.pow (κ × D))) ≤ T.tensorPower r (T.o.pow (κ × D)) := by
  have h_step_hyp_12022 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.convex_measure_le_lem_3976
  show CoreArithmeticNs170.Sub.map _ _ ≤ _
  rw [← Closed2.convex_measure_eq_of_matrix_lem_154 r _ h_step_hyp_12022]
  exact (Closed2.submodule_abs_le_lem_32 r (T.matrix_mem_fld_2 _ _ h_step_hyp_12022) h_step_hyp_12022).2 (witt_subspace_le_of_matrix_lem_28 T _)

theorem witt_subspace_le_of_ideal_prime_lem_12 {p : ℕ} (hp : p.Prime) (hT : T.MatrixLinearNs p) (N : ℕ) {c : O}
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
    rw [matrix_eq_lem_1978, key, core_arithmetic_eq_lem_15176]
  rw [mul_comm, ← witt_subspace_eq_lem_3368, hP, e1]
  exact (Closed2.submodule_abs_le_lem_32 _ h_mvpoly_poly_hyp_58 h_step_hyp_12022).2 (witt_subspace_le_of_matrix_lem_28 T _)

theorem witt_subspace_le_of_ideal_prime_lem {P : Nat.Primes} (hT : T.MatrixLinearNs P) (N : ℕ) {a b : O}
    (hab : a * b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_708 T ω a (matrixDef_708 T ω b (T.o.pow (κ × D)) ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D))) ≤
      T.tensorPower (N : ℝ) (T.o.pow (κ × D)) := by
  have hsup : matrixDef_708 T ω a (matrixDef_708 T ω b (T.o.pow (κ × D)) ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D))) =
      matrixDef_708 T ω a (matrixDef_708 T ω b (T.o.pow (κ × D))) ⊔ matrixDef_708 T ω a (T.tensorPower (N : ℝ) (T.o.pow (κ × D))) :=
    CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _
  rw [hsup, witt_subspace_eq_lem_3368]
  exact sup_le (witt_subspace_le_of_ideal_prime_lem_12 T ω P.prop hT N hab) (witt_subspace_le_lem_886 T ω a _)

theorem witt_subspace_eq_of_prime_lem_146 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u)
    (hu' : CoreArithmeticStruct310 T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ := by
  have h_step_hyp_12022 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.convex_measure_le_lem_3976
  obtain ⟨h_mem_hyp_2970, huw⟩ := hu κ
  obtain ⟨h_step_hyp_42192, h_step_hyp_24158⟩ := hu' κ
  have h_step_hyp_10702 : ∀ N : ℕ, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
    intro N
    have h : ε N * (1 - ε N) = -(ε N * ε N - ε N) := by ring
    rw [h]
    exact neg_mem (hε N).1
  have h_step_hyp_18606 : ∀ N : ℕ, (1 - ε N) * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    rw [mul_comm]; exact h_step_hyp_10702 N
  have hwu : ∀ N : ℕ, u κ ≤ matrixDef_708 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (huw N).le
  have h_step_hyp_1328 : ∀ N : ℕ, u' κ ≤ matrixDef_708 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (h_step_hyp_24158 N).le
  have h_step_hyp_11948 : T.tensorPower ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact Closed2.convex_measure_mem_lem_46 h_step_hyp_12022
  have h_step_hyp_20508 : u κ ≤ T.o.pow (κ × D) :=
    (hwu 0).trans (sup_le (witt_subspace_le_of_matrix_lem_28 T _) h_step_hyp_11948.le)
  have h_le_hyp_6474 : u' κ ≤ T.o.pow (κ × D) :=
    (h_step_hyp_1328 0).trans (sup_le (witt_subspace_le_of_matrix_lem_28 T _) h_step_hyp_11948.le)
  have hsplit : ∀ (N : ℕ) (S : T.Sub (κ × D)),
      S ≤ matrixDef_708 T ω (ε N) S ⊔ matrixDef_708 T ω (1 - ε N) S := by
    intro N S
    have h1 : ε N + (1 - ε N) = 1 := by ring
    calc S = matrixDef_708 T ω (ε N + (1 - ε N)) S := by rw [h1, matrix_le_lem_86]
      _ ≤ _ := witt_subspace_le_lem_678 T ω _ _ S
  refine ⟨le_antisymm (sup_le h_step_hyp_20508 h_le_hyp_6474) ?_, ?_⟩
  · refine Closed2.convex_measure_le_lem_3230 h_step_hyp_12022 ((T.C (κ × D)).supClosed h_mem_hyp_2970 h_step_hyp_42192) fun n => ?_
    show _ ≤ (u κ ⊔ u' κ) ⊔ T.tensorPower (n : ℝ) (T.o.pow (κ × D))
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact le_sup_left.trans ((huw n).symm.le.trans (sup_le_sup_right le_sup_left _))
    · exact le_sup_left.trans ((h_step_hyp_24158 n).symm.le.trans (sup_le_sup_right le_sup_right _))
  · have hXC : u κ ⊓ u' κ ∈ T.C (κ × D) := (T.C (κ × D)).infClosed h_mem_hyp_2970 h_step_hyp_42192
    refine le_antisymm (Closed2.convex_measure_le_lem_3230 hXC (T.bot_mem' (κ × D)) fun n => ?_) bot_le
    show _ ≤ ⊥ ⊔ T.tensorPower (n : ℝ) (T.o.pow (κ × D))
    rw [bot_sup_eq]
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (inf_le_right.trans (h_step_hyp_1328 n))).trans
        (witt_subspace_le_of_ideal_prime_lem T ω hT n (h_step_hyp_10702 n))
    · exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (inf_le_left.trans (hwu n))).trans
        (witt_subspace_le_of_ideal_prime_lem T ω hT n (h_step_hyp_18606 n))

end AnalyticZeroFree.Field
