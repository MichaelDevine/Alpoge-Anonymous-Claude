module
public import Proofs.Matrix.MatrixIdealEnnreal2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] in
theorem eq_of_matrix_lem_227 {ι μ : Type} (t s : Matrix μ ι O) : aux_decl_305 ω (t + s) = aux_decl_305 ω t + aux_decl_305 ω s := by
  ext p q
  simp [aux_decl_305, add_mul]

omit [Fintype D] in
theorem eq_of_matrix_lem_704 {ι μ : Type} (m : ℤ) (t : Matrix μ ι O) :
    aux_decl_305 ω ((m : O) • t) = m • aux_decl_305 ω t := by
  ext p q
  simp only [aux_decl_305, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

theorem le_of_matrix_lem_143 {R : Type} [CommRing R] {M : AuxStruct26 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (t s : Matrix μ ι R) (S : M.Sub ι) : S.map (t + s) ≤ S.map t ⊔ S.map s := by
  rw [AuxStruct26.Sub.aux_iff_lem_16, AuxStruct26.Sub.aux_eq_lem_241, AuxStruct26.Sub.eq_of_matrix_lem_4, AuxStruct26.Sub.eq_of_matrix_lem_4, AuxStruct26.Sub.eq_of_matrix_lem_4]
  rintro y ⟨x, hx, rfl⟩
  rw [eq_of_matrix_lem_489, LinearMap.add_apply]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hx)

theorem le_of_matrix_lem_108 {R : Type} [CommRing R] {M : AuxStruct26 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (g : Matrix μ ι R) {U : M.Sub Unit} {S : M.Sub ι} (h : S ≤ U.pow ι) : S.map g ≤ U.pow μ := by
  rw [AuxStruct26.Sub.aux_iff_lem_16] at h ⊢
  rw [AuxStruct26.Sub.eq_of_matrix_lem_4]
  rintro y ⟨x, hx, rfl⟩
  have hx' := AuxStruct26.Sub.aux_lem_614.1 (h hx)
  refine AuxStruct26.Sub.aux_lem_614.2 fun k => ?_
  have hsum : (fun _ : Unit => aux_sym_47 M.W g x k) = ∑ i, g k i • (fun _ : Unit => x i) := by
    funext u
    simp [aux_sym_9294, Finset.sum_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx' i)

theorem aux_le_lem_10620 (a : O) : matrixDef_268 T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) :=
  le_of_matrix_lem_108 _ le_rfl

theorem aux_mem_lem_58 (a : O) : matrixDef_268 T ω a (T.o.pow (κ × D)) ∈ T.C (κ × D) :=
  T.matrix_fld_28 _ _ aux_sym_223.aux_mem_lem_2553

theorem aux_le_lem_5615 {P : Nat.Primes} (hT : T.AuxNs4 P) (N : ℕ) (a c : O) :
    matrixDef_268 T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      matrixDef_268 T ω a (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  have hsum : matrixDef_268 T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      matrixDef_268 T ω a (T.o.pow (κ × D)) ⊔ matrixDef_268 T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) := by
    unfold matrixDef_268 matrixDef_296
    rw [add_smul, eq_of_matrix_lem_227]
    exact le_of_matrix_lem_143 _ _ _
  refine hsum.trans (sup_le_sup_left ?_ _)
  have hm : ((P : ℕ) : ℤ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)
  have h_step_47478 : matrixDef_268 T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) =
      AuxStruct26.Sub.map ((((P : ℕ) : ℤ) ^ N) • (1 : Matrix (κ × D) (κ × D) ℤ)) (matrixDef_268 T ω c (T.o.pow (κ × D))) := by
    unfold matrixDef_268 matrixDef_296
    rw [AuxStruct26.Sub.aux_eq_lem_195, mul_smul, eq_of_matrix_lem_704, Matrix.smul_mul, Matrix.one_mul]
  have aux_sym_1515 : padicValInt P (((P : ℕ) : ℤ) ^ N) = N := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    simp [padicValInt, Int.natAbs_pow]
  rw [h_step_47478, hT _ (aux_mem_lem_58 T ω c) _ hm, aux_sym_1515]
  exact (aux_sym_223.aux_sym_4375 _ (aux_mem_lem_58 T ω c) aux_sym_223.aux_mem_lem_2553).2 (aux_le_lem_10620 T ω c)

theorem aux_mem_lem_467 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε) :
    ∃ U ∈ T.C (κ × D), ∀ N : ℕ, U ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D)) =
      matrixDef_268 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 (N : ℝ) (T.o.pow (κ × D)) := by
  set o := T.o.pow (κ × D) with ho
  have aux_sym_5024 : ∀ N : ℕ, matrixDef_268 T ω (ε (N + 1)) o ⊔ T.aux_sym_9569 (N : ℝ) o = matrixDef_268 T ω (ε N) o ⊔ T.aux_sym_9569 (N : ℝ) o := by
    intro N
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hε N).2
    have h1 : ε (N + 1) = ε N + (((P : ℕ) : ℤ) ^ N : ℤ) * c := by
      push_cast; rw [mul_comm, hc]; ring
    have h2 : ε N = ε (N + 1) + (((P : ℕ) : ℤ) ^ N : ℤ) * (-c) := by
      push_cast; rw [mul_neg, mul_comm, hc]; ring
    apply le_antisymm
    · exact sup_le (h1 ▸ aux_le_lem_5615 T ω hT N _ _) le_sup_right
    · refine sup_le ?_ le_sup_right
      rw [h2]
      exact aux_le_lem_5615 T ω hT N _ _
  obtain ⟨U, hU, hlim⟩ := T.limit (fun N : ℕ => matrixDef_268 T ω (ε N) o ⊔ T.aux_sym_9569 (N : ℝ) o)
    (fun N => T.fld_2495 _ _ (aux_mem_lem_58 T ω (ε N)))
    (fun N => by
      have hle : T.aux_sym_9569 ((N + 1 : ℕ) : ℝ) o ≤ T.aux_sym_9569 (N : ℝ) o :=
        aux_sym_223.aux_sym_9837 (by push_cast; linarith) aux_sym_223.aux_mem_lem_2553
      show _ = matrixDef_268 T ω (ε (N + 1)) o ⊔ T.aux_sym_9569 ((N + 1 : ℕ) : ℝ) o ⊔ T.aux_sym_9569 (N : ℝ) o
      rw [sup_assoc, sup_eq_right.2 hle, aux_sym_5024])
  exact ⟨U, hU, hlim⟩

theorem aux_exists_lem_291 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε) :
    ∃ u, auxDef_8472 T ω ε u := by
  refine ⟨fun κ _ => Classical.choose
    (@aux_mem_lem_467 O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε), ?_⟩
  intro κ _ inst
  have aux_sym_2720 := Classical.choose_spec (@aux_mem_lem_467 O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε)
  obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
  exact ⟨aux_sym_2720.1, aux_sym_2720.2⟩

end aux_sym_9833.Field
