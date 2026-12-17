import Proofs.Matrix.MatrixComplexDeriv
import Proofs.Matrix.MatrixComplexFinset3
import Proofs.Matrix.MatrixDetComplex18

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315

variable {g M : ℕ}

theorem exists_of_option_lem_2 (b : aux_sym_6119 (Fin g) M) (t : Option (auxDef_8359 g)) :
    ∃ B, AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} B fun ξ => M ^ 2 * matrixComplexOptionDef_13 (aux_decl_145 M ξ) (aux_sym_283 b) t := by
  have key := sum_of_complex_lem_14 (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => aux_sym_4232 (aux_sym_283 b) l q.1.1 * aux_sym_4232 (aux_sym_283 b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact ⟨_, key.congr fun ξ _ => by simp only [sum_of_option_lem_2, mul_assoc, tsum_mul_left]⟩
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (norm_prod_of_list_lem h.2 (aux_sym_283 b) []).of_norm
    | some q => simpa using (norm_prod_of_list_lem h.2 (aux_sym_283 b) [q.1.1, q.1.2]).of_norm

private theorem aux_lem_15623 (hM : M ≠ 0) (b : aux_sym_6119 (Fin g) M) : IsOfFinOrder (complexDef_561 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, aux_eq_lem_14490 b⟩

private theorem AuxNs312.aux_lem_20321 (hM : M ≠ 0) (s : AuxNs312 g M) (b : aux_sym_6119 (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.aux_sym_757 b⟩

theorem AuxNs312.aux_sym_9383 (hM : M ≠ 0) (s : AuxNs312 g M) (b : aux_sym_6119 (Fin g) M) :
    ∃ B, AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} B fun ξ => s.null (aux_decl_145 M ξ) b := by
  refine ⟨_, (((aux_lem_2177 g M (s.map b) none).aux_lem_195 (aux_lem_15623 hM (s.map b))).aux_lem_195
    (s.aux_lem_20321 hM b)).congr fun ξ hξ => ?_⟩
  rw [AuxNs312.null, aux_eq_lem_6215 hξ.1, aux_eq_lem_12187 hξ.1, Option.elim_none, one_mul]

theorem AuxNs312.aux_sym_4736 (hM : M ≠ 0) (s : AuxNs312 g M) (f : Frame g M) :
    ∃ B, AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} B fun ξ =>
      M ^ (8 * Fintype.card (Option (auxDef_8359 g))) * s.aux_sym_198 (aux_decl_145 M ξ) f := by
  choose B hB using fun q : Option (auxDef_8359 g) × Option (auxDef_8359 g) =>
    exists_of_option_lem_2 (s.map (f q.1)) q.2
  obtain ⟨C, hC⟩ := Finite.exists_le B
  have aux_sym_6395 := AuxNs5558.det (F := fun ξ => of fun i j => M ^ 2 * matrixComplexOptionDef_13 (aux_decl_145 M ξ) (aux_sym_283 (s.map (f i))) j)
    fun i j => (hB (i, j)).mono (hC _)
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => s.aux_lem_20321 hM _
  have h2 : IsOfFinOrder (∏ i, complexDef_561 (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => aux_lem_15623 hM _
  refine ⟨_, (((aux_sym_6395.aux_lem_195 h2).aux_lem_195 h1).pow 4).congr fun ξ hξ => ?_⟩
  have e : (of fun i j => (M : ℂ) ^ 2 * matrixComplexOptionDef_13 (aux_decl_145 M ξ) (aux_sym_283 (s.map (f i))) j) =
      (M : ℂ) ^ 2 • of fun i j => matrixComplexOptionDef_13 (aux_decl_145 M ξ) (aux_sym_283 (s.map (f i))) j := rfl
  rw [e, det_smul, AuxNs312.aux_sym_198, aux_eq_lem_4962 hξ, matrixDetComplexDef_22]
  simp only [Function.comp]
  ring

end AuxNs4304
