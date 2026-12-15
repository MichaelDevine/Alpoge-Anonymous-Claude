module
public import Proofs.CoreArithmetic.FieldMatrixMatrix244
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace WittSubspaceNs1160

theorem witt_subspace_le_of_matrix_lem (T : Closed2) {ι μ : Type} [Fintype ι] [Fintype μ] (g h : Matrix μ ι ℤ) (S : T.Sub ι) :
    S.map (g + h) ≤ S.map g ⊔ S.map h := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  convert Submodule.add_mem_sup (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩) using 1
  funext k
  simp only [arithmeticAction, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib]

theorem matrix_eq_lem_1086 {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    matrixDef_8 ω ((n : O) • (1 : Matrix κ κ O)) = (n : ℤ) • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  induction n with
  | zero =>
    have h := matrix_linear_prop_lem_726 ω (0 : Matrix κ κ O) 0
    rw [add_zero] at h
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, matrix_linear_prop_lem_726, ih, polynomial_rings_le_lem_974, Nat.cast_succ, add_smul, one_smul]

theorem padic_val_eq_of_prime_lem_2 (P : Nat.Primes) (N : ℕ) :
    padicValInt P (((P : ℕ) ^ N : ℕ) : ℤ) = N := by
  have := Fact.mk P.2
  rw [padicValInt.of_nat, padicValNat.prime_pow]

theorem witt_subspace_le_lem_922 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_708 T ω (a + b) S ≤ matrixDef_708 T ω a S ⊔ matrixDef_708 T ω b S := by
  classical
  simp only [matrixDef_708, matrixMatrixDef_244]
  rw [add_smul, matrix_linear_prop_lem_726]
  exact witt_subspace_le_of_matrix_lem T _ _ S

theorem witt_subspace_eq_lem_2798 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_708 T ω (a * b) S = matrixDef_708 T ω a (matrixDef_708 T ω b S) := by
  classical
  simp only [matrixDef_708, matrixMatrixDef_244]
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_linear_prop_lem_2382, Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem padic_val_eq_of_prime_lem_6 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.MatrixLinearNs P) (n : ℕ) (hn : n ≠ 0)
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    matrixDef_708 T ω (n : O) S = T.tensorPower (padicValInt P n) S := by
  classical
  simp only [matrixDef_708, matrixMatrixDef_244]
  rw [matrix_eq_lem_1086]
  exact hT S hS n (by exact_mod_cast hn)

theorem witt_subspace_mem_lem_270 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    matrixDef_708 T ω a S ∈ T.C (κ × D) := T.matrix_mem_fld_2 _ S hS

theorem witt_subspace_le_lem_352 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') :
    matrixDef_708 T ω a S ≤ matrixDef_708 T ω a S' := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h

theorem witt_subspace_eq_lem_2700 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (S S' : T.Sub (κ × D)) :
    matrixDef_708 T ω a (S ⊔ S') = matrixDef_708 T ω a S ⊔ matrixDef_708 T ω a S' := CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _

theorem witt_subspace_eq_lem_876 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (r : ℝ) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    matrixDef_708 T ω a (T.tensorPower r S) = T.tensorPower r (matrixDef_708 T ω a S) :=
  (Closed2.convex_measure_eq_of_matrix_lem_154 r _ hS).symm

theorem witt_subspace_le_lem_826 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (h : S ≤ T.o.pow (κ × D)) :
    matrixDef_708 T ω a S ≤ T.o.pow (κ × D) := ConvexMeasureNs56.core_arithmetic_le_of_matrix_lem_12 _ h

theorem witt_subspace_le_of_ideal_prime_lem_6 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.MatrixLinearNs P)
    {N : ℕ} {c : O} (hc : c ∈ Ideal.span {((P : ℕ) : O) ^ N}) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D))
    (ho : S ≤ T.o.pow (κ × D)) :
    matrixDef_708 T ω c S ≤ T.tensorPower N (T.o.pow (κ × D)) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hy := witt_subspace_mem_lem_270 T ω y hS
  rw [mul_comm, ← Nat.cast_pow, witt_subspace_eq_lem_2798, padic_val_eq_of_prime_lem_6 T ω hT _ (pow_ne_zero _ P.2.ne_zero) hy,
    padic_val_eq_of_prime_lem_2]
  exact (Closed2.submodule_abs_le_lem_32 _ hy Closed2.convex_measure_le_lem_3976).2 (witt_subspace_le_lem_826 T ω y ho)

theorem witt_subspace_le_of_ideal_prime_lem_2 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.MatrixLinearNs P)
    {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) {N : ℕ} {c : O}
    (hc : c * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_708 T ω c (u κ) ≤ T.tensorPower N (T.o.pow (κ × D)) := by
  have h_step_hyp_12022 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.convex_measure_le_lem_3976
  calc matrixDef_708 T ω c (u κ)
      ≤ matrixDef_708 T ω c (matrixDef_708 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.tensorPower N (T.o.pow (κ × D))) :=
        witt_subspace_le_lem_352 T ω c (le_sup_left.trans ((hu κ).2 N).le)
    _ = matrixDef_708 T ω (c * ε N) (T.o.pow (κ × D)) ⊔ T.tensorPower N (matrixDef_708 T ω c (T.o.pow (κ × D))) := by
        rw [witt_subspace_eq_lem_2700, witt_subspace_eq_lem_2798, witt_subspace_eq_lem_876 T ω c _ h_step_hyp_12022]
    _ ≤ T.tensorPower N (T.o.pow (κ × D)) :=
        sup_le (witt_subspace_le_of_ideal_prime_lem_6 T ω hT hc h_step_hyp_12022 le_rfl)
          ((Closed2.submodule_abs_le_lem_32 _ (witt_subspace_mem_lem_270 T ω c h_step_hyp_12022) h_step_hyp_12022).2 (witt_subspace_le_lem_826 T ω c le_rfl))

end WittSubspaceNs1160

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

open WittSubspaceNs1160 in
theorem witt_subspace_le_of_ideal_prime_lem_4 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : IsMatrixLePred38 T ω S) (φ : ℝ) (hle : S ≤ T.tensorPower (-φ) (u κ)) (a b : O)
    (h : ∀ N : ℕ, ∃ c x : O, a = b * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_708 T ω a S ≤ matrixDef_708 T ω b S := by
  have h_step_hyp_12022 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.convex_measure_le_lem_3976
  have h_mem_hyp_2970 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine Closed2.convex_measure_le_lem_3230 (witt_subspace_mem_lem_270 T ω a hS) (witt_subspace_mem_lem_270 T ω b hS) fun n => ?_
  obtain ⟨c, x, rfl, hx⟩ := h (n + ⌈φ⌉₊)
  have hxS : matrixDef_708 T ω x S ≤ T.tensorPower n (T.o.pow (κ × D)) :=
    calc matrixDef_708 T ω x S ≤ matrixDef_708 T ω x (T.tensorPower (-φ) (u κ)) := witt_subspace_le_lem_352 T ω x hle
      _ = T.tensorPower (-φ) (matrixDef_708 T ω x (u κ)) := witt_subspace_eq_lem_876 T ω x _ h_mem_hyp_2970
      _ ≤ T.tensorPower (-φ) (T.tensorPower ((n + ⌈φ⌉₊ : ℕ) : ℝ) (T.o.pow (κ × D))) :=
          (Closed2.submodule_abs_le_lem_32 _ (witt_subspace_mem_lem_270 T ω x h_mem_hyp_2970) (T.submodule_lt_lem_10 _ _ h_step_hyp_12022)).2 (witt_subspace_le_of_ideal_prime_lem_2 T ω hT hu hx)
      _ = T.tensorPower (-φ + ((n + ⌈φ⌉₊ : ℕ) : ℝ)) (T.o.pow (κ × D)) := (Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_12022).symm
      _ ≤ T.tensorPower n (T.o.pow (κ × D)) :=
          Closed2.convex_measure_le_lem_3892 (by push_cast; linarith [Nat.le_ceil φ]) h_step_hyp_12022
  simp only [Closed2.coreArithmeticDef_804]
  calc matrixDef_708 T ω (b * c + x) S ≤ matrixDef_708 T ω (b * c) S ⊔ matrixDef_708 T ω x S := witt_subspace_le_lem_922 T ω _ _ S
    _ ≤ matrixDef_708 T ω b S ⊔ T.tensorPower n (T.o.pow (κ × D)) := by
        rw [witt_subspace_eq_lem_2798]
        exact sup_le_sup (witt_subspace_le_lem_352 T ω b (hst c)) hxS

end AnalyticZeroFree.Field
