module
public import Proofs.Matrix.MatrixIdealEnnreal2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Convex.ConvexMatrixTendstoMem2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace AuxNs6625

theorem le_of_matrix_lem_16 (T : aux_sym_223) {ι μ : Type} [Fintype ι] [Fintype μ] (g h : Matrix μ ι ℤ) (S : T.Sub ι) :
    S.map (g + h) ≤ S.map g ⊔ S.map h := by
  rw [AuxStruct26.Sub.aux_iff_lem_16, AuxStruct26.Sub.aux_eq_lem_241]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  convert Submodule.add_mem_sup (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩) (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩) using 1
  funext k
  simp only [aux_sym_47, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib]

theorem matrix_eq_lem_121 {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    aux_decl_305 ω ((n : O) • (1 : Matrix κ κ O)) = (n : ℤ) • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  induction n with
  | zero =>
    have h := aux_lem_9901 ω (0 : Matrix κ κ O) 0
    rw [add_zero] at h
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, aux_lem_9901, ih, aux_lem_16731, Nat.cast_succ, add_smul, one_smul]

theorem aux_eq_lem_1457 (P : Nat.Primes) (N : ℕ) :
    padicValInt P (((P : ℕ) ^ N : ℕ) : ℤ) = N := by
  have := Fact.mk P.2
  rw [padicValInt.of_nat, padicValNat.prime_pow]

theorem aux_le_lem_7182 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_268 T ω (a + b) S ≤ matrixDef_268 T ω a S ⊔ matrixDef_268 T ω b S := by
  classical
  simp only [matrixDef_268, matrixDef_296]
  rw [add_smul, aux_lem_9901]
  exact le_of_matrix_lem_16 T _ _ S

theorem aux_eq_lem_13097 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_268 T ω (a * b) S = matrixDef_268 T ω a (matrixDef_268 T ω b S) := by
  classical
  simp only [matrixDef_268, matrixDef_296]
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← aux_lem_30819, Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem aux_eq_lem_5653 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.AuxNs4 P) (n : ℕ) (hn : n ≠ 0)
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    matrixDef_268 T ω (n : O) S = T.aux_sym_9569 (padicValInt P n) S := by
  classical
  simp only [matrixDef_268, matrixDef_296]
  rw [matrix_eq_lem_121]
  exact hT S hS n (by exact_mod_cast hn)

theorem aux_mem_lem_1198 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    matrixDef_268 T ω a S ∈ T.C (κ × D) := T.matrix_fld_28 _ S hS

theorem aux_le_lem_2931 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') :
    matrixDef_268 T ω a S ≤ matrixDef_268 T ω a S' := AuxStruct26.Sub.aux_lem_91 _ h

theorem aux_eq_lem_12532 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (S S' : T.Sub (κ × D)) :
    matrixDef_268 T ω a (S ⊔ S') = matrixDef_268 T ω a S ⊔ matrixDef_268 T ω a S' := AuxStruct26.Sub.of_matrix_lem_4 _ _ _

theorem aux_eq_lem_4129 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (r : ℝ) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    matrixDef_268 T ω a (T.aux_sym_9569 r S) = T.aux_sym_9569 r (matrixDef_268 T ω a S) :=
  (aux_sym_223.aux_sym_10593 r _ hS).symm

theorem aux_le_lem_6473 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (h : S ≤ T.o.pow (κ × D)) :
    matrixDef_268 T ω a S ≤ T.o.pow (κ × D) := AuxNs227.le_of_matrix_lem_27 _ h

theorem le_of_ideal_lem_39 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.AuxNs4 P)
    {N : ℕ} {c : O} (hc : c ∈ Ideal.span {((P : ℕ) : O) ^ N}) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D))
    (ho : S ≤ T.o.pow (κ × D)) :
    matrixDef_268 T ω c S ≤ T.aux_sym_9569 N (T.o.pow (κ × D)) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hy := aux_mem_lem_1198 T ω y hS
  rw [mul_comm, ← Nat.cast_pow, aux_eq_lem_13097, aux_eq_lem_5653 T ω hT _ (pow_ne_zero _ P.2.ne_zero) hy,
    aux_eq_lem_1457]
  exact (aux_sym_223.aux_sym_4375 _ hy aux_sym_223.aux_mem_lem_2553).2 (aux_le_lem_6473 T ω y ho)

theorem le_of_ideal_lem_31 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.AuxNs4 P)
    {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) {N : ℕ} {c : O}
    (hc : c * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_268 T ω c (u κ) ≤ T.aux_sym_9569 N (T.o.pow (κ × D)) := by
  have h_step_10594 : T.o.pow (κ × D) ∈ T.C (κ × D) := aux_sym_223.aux_mem_lem_2553
  calc matrixDef_268 T ω c (u κ)
      ≤ matrixDef_268 T ω c (matrixDef_268 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 N (T.o.pow (κ × D))) :=
        aux_le_lem_2931 T ω c (le_sup_left.trans ((hu κ).2 N).le)
    _ = matrixDef_268 T ω (c * ε N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 N (matrixDef_268 T ω c (T.o.pow (κ × D))) := by
        rw [aux_eq_lem_12532, aux_eq_lem_13097, aux_eq_lem_4129 T ω c _ h_step_10594]
    _ ≤ T.aux_sym_9569 N (T.o.pow (κ × D)) :=
        sup_le (le_of_ideal_lem_39 T ω hT hc h_step_10594 le_rfl)
          ((aux_sym_223.aux_sym_4375 _ (aux_mem_lem_1198 T ω c h_step_10594) h_step_10594).2 (aux_le_lem_6473 T ω c le_rfl))

end AuxNs6625

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

open AuxNs6625 in
theorem le_of_ideal_lem_34 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : auxDef_13445 T ω S) (φ : ℝ) (hle : S ≤ T.aux_sym_9569 (-φ) (u κ)) (a b : O)
    (h : ∀ N : ℕ, ∃ c x : O, a = b * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_268 T ω a S ≤ matrixDef_268 T ω b S := by
  have h_step_10594 : T.o.pow (κ × D) ∈ T.C (κ × D) := aux_sym_223.aux_mem_lem_2553
  have h_step_38457 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine aux_sym_223.aux_le_lem_7928 (aux_mem_lem_1198 T ω a hS) (aux_mem_lem_1198 T ω b hS) fun n => ?_
  obtain ⟨c, x, rfl, hx⟩ := h (n + ⌈φ⌉₊)
  have hxS : matrixDef_268 T ω x S ≤ T.aux_sym_9569 n (T.o.pow (κ × D)) :=
    calc matrixDef_268 T ω x S ≤ matrixDef_268 T ω x (T.aux_sym_9569 (-φ) (u κ)) := aux_le_lem_2931 T ω x hle
      _ = T.aux_sym_9569 (-φ) (matrixDef_268 T ω x (u κ)) := aux_eq_lem_4129 T ω x _ h_step_38457
      _ ≤ T.aux_sym_9569 (-φ) (T.aux_sym_9569 ((n + ⌈φ⌉₊ : ℕ) : ℝ) (T.o.pow (κ × D))) :=
          (aux_sym_223.aux_sym_4375 _ (aux_mem_lem_1198 T ω x h_step_38457) (T.aux_sym_7336 _ _ h_step_10594)).2 (le_of_ideal_lem_31 T ω hT hu hx)
      _ = T.aux_sym_9569 (-φ + ((n + ⌈φ⌉₊ : ℕ) : ℝ)) (T.o.pow (κ × D)) := (aux_sym_223.aux_lem_19528 _ _ h_step_10594).symm
      _ ≤ T.aux_sym_9569 n (T.o.pow (κ × D)) :=
          aux_sym_223.aux_sym_9837 (by push_cast; linarith [Nat.le_ceil φ]) h_step_10594
  simp only [aux_sym_223.aux_sym_3054]
  calc matrixDef_268 T ω (b * c + x) S ≤ matrixDef_268 T ω (b * c) S ⊔ matrixDef_268 T ω x S := aux_le_lem_7182 T ω _ _ S
    _ ≤ matrixDef_268 T ω b S ⊔ T.aux_sym_9569 n (T.o.pow (κ × D)) := by
        rw [aux_eq_lem_13097]
        exact sup_le_sup (aux_le_lem_2931 T ω b (hst c)) hxS

end aux_sym_9833.Field
