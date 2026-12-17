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

theorem le_of_matrix_lem_134 {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [AuxStruct26.Sub.aux_lem_614] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [aux_sym_9294, Finset.sum_apply]

theorem aux_eq_lem_4869 (S : T.Sub (κ × D)) : matrixDef_268 T ω 1 S = S := by
  classical
  show AuxStruct26.Sub.map _ _ = _
  rw [one_smul, aux_lem_16731, AuxStruct26.Sub.aux_lem_78]

theorem le_of_matrix_lem_23 {R : Type} [CommRing R] {M : AuxStruct26 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [AuxStruct26.Sub.aux_iff_lem_16, AuxStruct26.Sub.aux_eq_lem_241]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [aux_eq_lem_4112]
  exact Submodule.add_mem_sup (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩) (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩)

theorem aux_le_lem_5446 (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_268 T ω (a + b) S ≤ matrixDef_268 T ω a S ⊔ matrixDef_268 T ω b S := by
  classical
  show AuxStruct26.Sub.map _ _ ≤ AuxStruct26.Sub.map _ _ ⊔ AuxStruct26.Sub.map _ _
  rw [add_smul, aux_lem_9901]
  exact le_of_matrix_lem_23 _ _ S

theorem aux_eq_lem_15586 (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_268 T ω a (matrixDef_268 T ω b S) = matrixDef_268 T ω (a * b) S := by
  classical
  show AuxStruct26.Sub.map _ (AuxStruct26.Sub.map _ _) = AuxStruct26.Sub.map _ _
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← aux_lem_30819]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem matrix_eq_lem_223 [DecidableEq D] (q : ℤ) :
    aux_decl_305 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← aux_lem_16731 ω]
  exact map_zsmul (AddMonoidHom.mk' (aux_decl_305 ω (ι := κ) (κ := κ)) (aux_lem_9901 ω)) q 1

theorem aux_le_lem_6859 (a : O) (r : ℝ) :
    matrixDef_268 T ω a (T.aux_sym_9569 r (T.o.pow (κ × D))) ≤ T.aux_sym_9569 r (T.o.pow (κ × D)) := by
  have h_step_10594 : T.o.pow (κ × D) ∈ T.C (κ × D) := aux_sym_223.aux_mem_lem_2553
  show AuxStruct26.Sub.map _ _ ≤ _
  rw [← aux_sym_223.aux_sym_10593 r _ h_step_10594]
  exact (aux_sym_223.aux_sym_4375 r (T.matrix_fld_28 _ _ h_step_10594) h_step_10594).2 (le_of_matrix_lem_134 T _)

theorem le_of_ideal_prime_lem_4 {p : ℕ} (hp : p.Prime) (hT : T.AuxNs4 p) (N : ℕ) {c : O}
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
    rw [matrix_eq_lem_223, key, aux_sym_6589]
  rw [mul_comm, ← aux_eq_lem_15586, hP, e1]
  exact (aux_sym_223.aux_sym_4375 _ h_step_21744 h_step_10594).2 (le_of_matrix_lem_134 T _)

theorem le_of_ideal_lem_11 {P : Nat.Primes} (hT : T.AuxNs4 P) (N : ℕ) {a b : O}
    (hab : a * b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_268 T ω a (matrixDef_268 T ω b (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D))) ≤
      T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D)) := by
  have hsup : matrixDef_268 T ω a (matrixDef_268 T ω b (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D))) =
      matrixDef_268 T ω a (matrixDef_268 T ω b (T.o.pow (κ × D))) ⊔ matrixDef_268 T ω a (T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D))) :=
    AuxStruct26.Sub.of_matrix_lem_4 _ _ _
  rw [hsup, aux_eq_lem_15586]
  exact sup_le (le_of_ideal_prime_lem_4 T ω P.prop hT N hab) (aux_le_lem_6859 T ω a _)

theorem aux_eq_lem_16357 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u)
    (hu' : auxDef_8472 T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ := by
  have h_step_10594 : T.o.pow (κ × D) ∈ T.C (κ × D) := aux_sym_223.aux_mem_lem_2553
  obtain ⟨h_step_38457, huw⟩ := hu κ
  obtain ⟨h_step_37213, h_step_21402⟩ := hu' κ
  have h_step_9400 : ∀ N : ℕ, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
    intro N
    have h : ε N * (1 - ε N) = -(ε N * ε N - ε N) := by ring
    rw [h]
    exact neg_mem (hε N).1
  have h_step_16438 : ∀ N : ℕ, (1 - ε N) * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    rw [mul_comm]; exact h_step_9400 N
  have hwu : ∀ N : ℕ, u κ ≤ matrixDef_268 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (huw N).le
  have h_step_1125 : ∀ N : ℕ, u' κ ≤ matrixDef_268 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (h_step_21402 N).le
  have h_step_10530 : T.aux_sym_9569 ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact aux_sym_223.aux_eq_lem_845 h_step_10594
  have h_step_18142 : u κ ≤ T.o.pow (κ × D) :=
    (hwu 0).trans (sup_le (le_of_matrix_lem_134 T _) h_step_10530.le)
  have h_step_23230 : u' κ ≤ T.o.pow (κ × D) :=
    (h_step_1125 0).trans (sup_le (le_of_matrix_lem_134 T _) h_step_10530.le)
  have hsplit : ∀ (N : ℕ) (S : T.Sub (κ × D)),
      S ≤ matrixDef_268 T ω (ε N) S ⊔ matrixDef_268 T ω (1 - ε N) S := by
    intro N S
    have h1 : ε N + (1 - ε N) = 1 := by ring
    calc S = matrixDef_268 T ω (ε N + (1 - ε N)) S := by rw [h1, aux_eq_lem_4869]
      _ ≤ _ := aux_le_lem_5446 T ω _ _ S
  refine ⟨le_antisymm (sup_le h_step_18142 h_step_23230) ?_, ?_⟩
  · refine aux_sym_223.aux_le_lem_7928 h_step_10594 ((T.C (κ × D)).supClosed h_step_38457 h_step_37213) fun n => ?_
    show _ ≤ (u κ ⊔ u' κ) ⊔ T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D))
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact le_sup_left.trans ((huw n).symm.le.trans (sup_le_sup_right le_sup_left _))
    · exact le_sup_left.trans ((h_step_21402 n).symm.le.trans (sup_le_sup_right le_sup_right _))
  · have hXC : u κ ⊓ u' κ ∈ T.C (κ × D) := (T.C (κ × D)).infClosed h_step_38457 h_step_37213
    refine le_antisymm (aux_sym_223.aux_le_lem_7928 hXC (T.bot_mem' (κ × D)) fun n => ?_) bot_le
    show _ ≤ ⊥ ⊔ T.aux_sym_9569 (n : ℝ) (T.o.pow (κ × D))
    rw [bot_sup_eq]
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact (AuxStruct26.Sub.aux_lem_91 _ (inf_le_right.trans (h_step_1125 n))).trans
        (le_of_ideal_lem_11 T ω hT n (h_step_9400 n))
    · exact (AuxStruct26.Sub.aux_lem_91 _ (inf_le_left.trans (hwu n))).trans
        (le_of_ideal_lem_11 T ω hT n (h_step_16438 n))

end aux_sym_9833.Field
