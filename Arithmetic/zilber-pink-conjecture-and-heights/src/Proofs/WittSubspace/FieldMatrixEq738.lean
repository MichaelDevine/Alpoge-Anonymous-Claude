module
public import Proofs.CoreArithmetic.FieldMatrixMatrix244

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] in
theorem matrix_eq_lem_738 {ι μ : Type} (t s : Matrix μ ι O) : matrixDef_8 ω (t + s) = matrixDef_8 ω t + matrixDef_8 ω s := by
  ext p q
  simp [matrixDef_8, add_mul]

omit [Fintype D] in
theorem witt_subspace_eq_of_matrix_lem_108 {ι μ : Type} (m : ℤ) (t : Matrix μ ι O) :
    matrixDef_8 ω ((m : O) • t) = m • matrixDef_8 ω t := by
  ext p q
  simp only [matrixDef_8, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

theorem witt_subspace_le_of_matrix_lem_30 {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (t s : Matrix μ ι R) (S : M.Sub ι) : S.map (t + s) ≤ S.map t ⊔ S.map s := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200, CoreArithmeticNs170.Sub.matrix_eq_lem_12, CoreArithmeticNs170.Sub.matrix_eq_lem_12, CoreArithmeticNs170.Sub.matrix_eq_lem_12]
  rintro y ⟨x, hx, rfl⟩
  rw [matrix_eq_lem_1630, LinearMap.add_apply]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hx)

theorem witt_subspace_le_of_matrix_lem_22 {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (g : Matrix μ ι R) {U : M.Sub Unit} {S : M.Sub ι} (h : S ≤ U.pow ι) : S.map g ≤ U.pow μ := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem] at h ⊢
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_12]
  rintro y ⟨x, hx, rfl⟩
  have hx' := CoreArithmeticNs170.Sub.submodule_iff_lem_6.1 (h hx)
  refine CoreArithmeticNs170.Sub.submodule_iff_lem_6.2 fun k => ?_
  have hsum : (fun _ : Unit => arithmeticAction M.W g x k) = ∑ i, g k i • (fun _ : Unit => x i) := by
    funext u
    simp [matrix_sum_iff_lem_12, Finset.sum_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx' i)

theorem witt_subspace_le_lem_1332 (a : O) : matrixDef_708 T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) :=
  witt_subspace_le_of_matrix_lem_22 _ le_rfl

theorem prime_le_lem_2 (a : O) : matrixDef_708 T ω a (T.o.pow (κ × D)) ∈ T.C (κ × D) :=
  T.matrix_mem_fld_2 _ _ Closed2.convex_measure_le_lem_3976

theorem witt_subspace_le_of_prime_lem_32 {P : Nat.Primes} (hT : T.MatrixLinearNs P) (N : ℕ) (a c : O) :
    matrixDef_708 T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      matrixDef_708 T ω a (T.o.pow (κ × D)) ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  have hsum : matrixDef_708 T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      matrixDef_708 T ω a (T.o.pow (κ × D)) ⊔ matrixDef_708 T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) := by
    unfold matrixDef_708 matrixMatrixDef_244
    rw [add_smul, matrix_eq_lem_738]
    exact witt_subspace_le_of_matrix_lem_30 _ _ _
  refine hsum.trans (sup_le_sup_left ?_ _)
  have hm : ((P : ℕ) : ℤ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)
  have h_eq_hyp_8270 : matrixDef_708 T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) =
      CoreArithmeticNs170.Sub.map ((((P : ℕ) : ℤ) ^ N) • (1 : Matrix (κ × D) (κ × D) ℤ)) (matrixDef_708 T ω c (T.o.pow (κ × D))) := by
    unfold matrixDef_708 matrixMatrixDef_244
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, mul_smul, witt_subspace_eq_of_matrix_lem_108, Matrix.smul_mul, Matrix.one_mul]
  have zmodDef_48 : padicValInt P (((P : ℕ) : ℤ) ^ N) = N := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    simp [padicValInt, Int.natAbs_pow]
  rw [h_eq_hyp_8270, hT _ (prime_le_lem_2 T ω c) _ hm, zmodDef_48]
  exact (Closed2.submodule_abs_le_lem_32 _ (prime_le_lem_2 T ω c) Closed2.convex_measure_le_lem_3976).2 (witt_subspace_le_lem_1332 T ω c)

theorem witt_subspace_eq_of_prime_lem_22 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) :
    ∃ U ∈ T.C (κ × D), ∀ N : ℕ, U ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D)) =
      matrixDef_708 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.tensorPower (N : ℝ) (T.o.pow (κ × D)) := by
  set o := T.o.pow (κ × D) with ho
  have core_arithmetic_exists_lem_630 : ∀ N : ℕ, matrixDef_708 T ω (ε (N + 1)) o ⊔ T.tensorPower (N : ℝ) o = matrixDef_708 T ω (ε N) o ⊔ T.tensorPower (N : ℝ) o := by
    intro N
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hε N).2
    have h1 : ε (N + 1) = ε N + (((P : ℕ) : ℤ) ^ N : ℤ) * c := by
      push_cast; rw [mul_comm, hc]; ring
    have h2 : ε N = ε (N + 1) + (((P : ℕ) : ℤ) ^ N : ℤ) * (-c) := by
      push_cast; rw [mul_neg, mul_comm, hc]; ring
    apply le_antisymm
    · exact sup_le (h1 ▸ witt_subspace_le_of_prime_lem_32 T ω hT N _ _) le_sup_right
    · refine sup_le ?_ le_sup_right
      rw [h2]
      exact witt_subspace_le_of_prime_lem_32 T ω hT N _ _
  obtain ⟨U, hU, hlim⟩ := T.limit (fun N : ℕ => matrixDef_708 T ω (ε N) o ⊔ T.tensorPower (N : ℝ) o)
    (fun N => T.prop_fld_1992 _ _ (prime_le_lem_2 T ω (ε N)))
    (fun N => by
      have hle : T.tensorPower ((N + 1 : ℕ) : ℝ) o ≤ T.tensorPower (N : ℝ) o :=
        Closed2.convex_measure_le_lem_3892 (by push_cast; linarith) Closed2.convex_measure_le_lem_3976
      show _ = matrixDef_708 T ω (ε (N + 1)) o ⊔ T.tensorPower ((N + 1 : ℕ) : ℝ) o ⊔ T.tensorPower (N : ℝ) o
      rw [sup_assoc, sup_eq_right.2 hle, core_arithmetic_exists_lem_630])
  exact ⟨U, hU, hlim⟩

theorem witt_subspace_exists_of_prime_lem_10 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) :
    ∃ u, CoreArithmeticStruct310 T ω ε u := by
  refine ⟨fun κ _ => Classical.choose
    (@witt_subspace_eq_of_prime_lem_22 O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε), ?_⟩
  intro κ _ inst
  have mvpoly_poly_submodule_exists_lem_6 := Classical.choose_spec (@witt_subspace_eq_of_prime_lem_22 O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε)
  obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
  exact ⟨mvpoly_poly_submodule_exists_lem_6.1, mvpoly_poly_submodule_exists_lem_6.2⟩

end AnalyticZeroFree.Field
