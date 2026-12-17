module
public import Proofs.Matrix.MatrixIdealEnnreal2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem le_of_matrix_lem_100 {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [AuxStruct26.Sub.aux_lem_614] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [aux_sym_9294, Finset.sum_apply]

theorem aux_eq_lem_10006 (S : T.Sub (κ × D)) : matrixDef_268 T ω 1 S = S := by
  classical
  show AuxStruct26.Sub.map _ _ = _
  rw [one_smul, aux_lem_16731, AuxStruct26.Sub.aux_lem_78]

theorem le_of_matrix_lem_29 {R : Type} [CommRing R] {M : AuxStruct26 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [AuxStruct26.Sub.aux_iff_lem_16, AuxStruct26.Sub.aux_eq_lem_241]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [aux_eq_lem_4112]
  exact Submodule.add_mem_sup (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩) (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩)

theorem aux_le_lem_8437 (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_268 T ω (a + b) S ≤ matrixDef_268 T ω a S ⊔ matrixDef_268 T ω b S := by
  classical
  show AuxStruct26.Sub.map _ _ ≤ AuxStruct26.Sub.map _ _ ⊔ AuxStruct26.Sub.map _ _
  rw [add_smul, aux_lem_9901]
  exact le_of_matrix_lem_29 _ _ S

theorem aux_eq_lem_6092 (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_268 T ω a (matrixDef_268 T ω b S) = matrixDef_268 T ω (a * b) S := by
  classical
  show AuxStruct26.Sub.map _ (AuxStruct26.Sub.map _ _) = AuxStruct26.Sub.map _ _
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← aux_lem_30819]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem matrix_eq_lem_194 [DecidableEq D] (q : ℤ) :
    aux_decl_305 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← aux_lem_16731 ω]
  exact map_zsmul (AddMonoidHom.mk' (aux_decl_305 ω (ι := κ) (κ := κ)) (aux_lem_9901 ω)) q 1

theorem aux_le_lem_2321 (a : O) (r : ℝ) :
    matrixDef_268 T ω a (T.aux_sym_9569 r (T.o.pow (κ × D))) ≤ T.aux_sym_9569 r (T.o.pow (κ × D)) := by
  have h_step_10594 : T.o.pow (κ × D) ∈ T.C (κ × D) := aux_sym_223.aux_mem_lem_2553
  show AuxStruct26.Sub.map _ _ ≤ _
  rw [← aux_sym_223.aux_sym_10593 r _ h_step_10594]
  exact (aux_sym_223.aux_sym_4375 r (T.matrix_fld_28 _ _ h_step_10594) h_step_10594).2 (le_of_matrix_lem_100 T _)

theorem le_of_ideal_prime_lem_3 {p : ℕ} (hp : p.Prime) (hT : T.AuxNs4 p) (N : ℕ) {c : O}
    (hc : c ∈ Ideal.span {((p : ℕ) : O) ^ N}) :
    matrixDef_268 T ω c (T.o.pow (κ × D)) ≤ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have h_step_10594 : T.o.pow (κ × D) ∈ T.C (κ × D) := aux_sym_223.aux_mem_lem_2553
  have h_step_21744 : matrixDef_268 T ω d (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.matrix_fld_28 _ _ h_step_10594
  have hq : ((p : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key := hT _ h_step_21744 _ hq
  have aux_sym_6589 : padicValInt p ((p : ℤ) ^ N) = N := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 : padicValInt p ((p : ℤ) ^ N) = padicValNat p (p ^ N) := by
      simp [padicValInt, Int.natAbs_pow]
    rw [h2, padicValNat.prime_pow]
  have hP : ((p : ℕ) : O) ^ N = (((p : ℤ) ^ N : ℤ) : O) := by push_cast; rfl
  have e1 : matrixDef_268 T ω (((p : ℤ) ^ N : ℤ) : O) (matrixDef_268 T ω d (T.o.pow (κ × D))) =
      T.aux_sym_9569 (N : ℝ) (matrixDef_268 T ω d (T.o.pow (κ × D))) := by
    show AuxStruct26.Sub.map _ _ = _
    rw [matrix_eq_lem_194, key, aux_sym_6589]
  rw [mul_comm, ← aux_eq_lem_6092, hP, e1]
  exact (aux_sym_223.aux_sym_4375 _ h_step_21744 h_step_10594).2 (le_of_matrix_lem_100 T _)

theorem aux_le_lem_9720 {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : auxDef_8472 T ω ε u) (N : ℕ) :
    u κ ≤ matrixDef_268 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D)) :=
  le_sup_left.trans ((hu κ).2 N).le

theorem aux_le_lem_8744 {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) :
    u κ ≤ T.o.pow (κ × D) := by
  have h_step_10594 : T.o.pow (κ × D) ∈ T.C (κ × D) := aux_sym_223.aux_mem_lem_2553
  have h_step_10530 : T.aux_sym_9569 ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact aux_sym_223.aux_eq_lem_845 h_step_10594
  exact (aux_le_lem_9720 T ω hu 0).trans (sup_le (le_of_matrix_lem_100 T _) h_step_10530.le)

theorem aux_lem_8722 {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : auxDef_8472 T ω ε u) : auxDef_13445 T ω (u κ) := by
  intro a
  have h_step_38457 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine aux_sym_223.aux_le_lem_7928 (T.matrix_fld_28 _ _ h_step_38457) h_step_38457 fun n => ?_
  show _ ≤ u κ ⊔ T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D))
  rw [(hu κ).2 n]
  have h1 : matrixDef_268 T ω a (u κ) ≤ matrixDef_268 T ω a (matrixDef_268 T ω (ε n) (T.o.pow (κ × D))) ⊔
      matrixDef_268 T ω a (T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D))) :=
    (AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_9720 T ω hu n)).trans (AuxStruct26.Sub.of_matrix_lem_4 _ _ _).le
  refine h1.trans (sup_le_sup ?_ (aux_le_lem_2321 T ω a _))
  rw [aux_eq_lem_6092, mul_comm, ← aux_eq_lem_6092]
  exact AuxStruct26.Sub.aux_lem_91 _ (le_of_matrix_lem_100 T _)

theorem aux_lem_15940 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) :
    T.AuxNs94 (u κ) ∧ auxDef_13445 T ω (u κ) := by
  have h_step_10594 : T.o.pow (κ × D) ∈ T.C (κ × D) := aux_sym_223.aux_mem_lem_2553
  have h_step_38457 : u κ ∈ T.C (κ × D) := (hu κ).1
  have huo : u κ ≤ T.o.pow (κ × D) := aux_le_lem_8744 T ω hu
  refine ⟨⟨h_step_38457, huo, fun t ht => ?_⟩, aux_lem_8722 T ω hu⟩
  have h_step_43123 : T.aux_sym_9569 t (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.aux_sym_7336 t _ h_step_10594
  have hSC : u κ ⊓ T.aux_sym_9569 t (T.o.pow (κ × D)) ∈ T.C (κ × D) := (T.C (κ × D)).infClosed h_step_38457 h_step_43123
  have h_step_51366 : T.aux_sym_9569 t (u κ) ∈ T.C (κ × D) := T.aux_sym_7336 t _ h_step_38457
  refine le_antisymm ?_ (le_inf (T.aux_sym_2354 t ht _ h_step_38457) ((aux_sym_223.aux_sym_4375 t h_step_38457 h_step_10594).2 huo))
  refine aux_sym_223.aux_le_lem_7928 hSC h_step_51366 fun n => ?_
  show _ ≤ T.aux_sym_9569 t (u κ) ⊔ T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D))
  set S := u κ ⊓ T.aux_sym_9569 t (T.o.pow (κ × D)) with hS
  have aux_sym_10309 : T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.aux_sym_7336 _ _ h_step_10594
  have h_step_20001 : matrixDef_268 T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.matrix_fld_28 _ _ h_step_10594
  have h_step_9400 : ε n * (1 - ε n) ∈ Ideal.span {((P : ℕ) : O) ^ n} := by
    rw [show ε n * (1 - ε n) = -(ε n * ε n - ε n) by ring]
    exact neg_mem (hε n).1
  have hB : matrixDef_268 T ω (1 - ε n) S ≤ T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D)) := by
    refine (AuxStruct26.Sub.aux_lem_91 _ (inf_le_left.trans (aux_le_lem_9720 T ω hu n))).trans ?_
    refine (AuxStruct26.Sub.of_matrix_lem_4 _ _ _).le.trans (sup_le ?_ (aux_le_lem_2321 T ω _ _))
    show matrixDef_268 T ω (1 - ε n) (matrixDef_268 T ω (ε n) (T.o.pow (κ × D))) ≤ _
    rw [aux_eq_lem_6092, mul_comm]
    exact le_of_ideal_prime_lem_3 T ω P.prop hT n h_step_9400
  have hA : matrixDef_268 T ω (ε n) S ≤ T.aux_sym_9569 t (u κ) ⊔ T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D)) := by
    have h1 : matrixDef_268 T ω (ε n) S ≤ T.aux_sym_9569 t (matrixDef_268 T ω (ε n) (T.o.pow (κ × D))) := by
      refine (AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans (le_of_eq ?_)
      exact (aux_sym_223.aux_sym_10593 t _ h_step_10594).symm
    have h2 : T.aux_sym_9569 t (matrixDef_268 T ω (ε n) (T.o.pow (κ × D))) ≤
        T.aux_sym_9569 t (u κ ⊔ T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D))) :=
      (aux_sym_223.aux_sym_4375 t h_step_20001 ((T.C (κ × D)).supClosed h_step_38457 aux_sym_10309)).2
        (le_sup_left.trans ((hu κ).2 n).symm.le)
    have h3 : T.aux_sym_9569 t (u κ ⊔ T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D))) ≤
        T.aux_sym_9569 t (u κ) ⊔ T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D)) := by
      rw [aux_sym_223.aux_eq_lem_4766 t h_step_38457 aux_sym_10309, ← aux_sym_223.aux_lem_19528 t _ h_step_10594]
      exact sup_le_sup_left (aux_sym_223.aux_sym_9837 (by linarith) h_step_10594) _
    exact h1.trans (h2.trans h3)
  have hsplit : S ≤ matrixDef_268 T ω (ε n) S ⊔ matrixDef_268 T ω (1 - ε n) S := by
    have h1 : ε n + (1 - ε n) = 1 := by ring
    calc S = matrixDef_268 T ω (ε n + (1 - ε n)) S := by rw [h1, aux_eq_lem_10006]
      _ ≤ _ := aux_le_lem_8437 T ω _ _ S
  exact hsplit.trans (sup_le hA (hB.trans le_sup_right))

end aux_sym_9833.Field
