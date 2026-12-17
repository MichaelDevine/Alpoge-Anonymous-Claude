module
public import Proofs.Matrix.MatrixSubmoduleLog5
public import Proofs.Polynomial.PolyMatrixDet40

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6798
open aux_sym_279 aux_sym_10033 AuxStruct26.Sub

theorem aux_le_lem_7763 {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    aux_sym_2476 e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  unfold aux_sym_2476 aux_sym_9945
  rw [Real.log_pow]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_47210 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_step_51115 : (R : ℝ) ≤ m := by exact_mod_cast hR
  have aux_sym_7719 : ((e - 1 : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast (show e - 1 ≤ 3 * m by omega)
  set n := e + 2 * (2 * R)
  have hn : (n : ℝ) ≤ 7 * m := by exact_mod_cast (show n ≤ 7 * m by omega)
  set L := Real.log (2 * H * m)
  have h0 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have h_step_1207 : Real.log (2 * (H : ℝ)) ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have h4 : Real.log (2 * n) ≤ 4 * L := by
    rw [show 4 * L = Real.log ((2 * H * m) ^ 4) by rw [Real.log_pow]; norm_num; rfl]
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]; exact Real.log_nonneg
        (one_le_pow₀ (by nlinarith))
    apply Real.log_le_log (by positivity)
    nlinarith [le_self_pow₀ hm' (show 4 ≠ 0 by norm_num),
      pow_le_pow_left₀ (by positivity) (show 2 * (m : ℝ) ≤ 2 * H * m by nlinarith) 4]
  have h1 := mul_le_mul (by linarith : 2 * (R : ℝ) ≤ 2 * m) (mul_le_mul aux_sym_7719 h_step_1207 h0 (by positivity))
    (by positivity) (by positivity)
  have h3 := (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ 4 * L))
  have h5 : (m : ℝ) * L ≤ m ^ 2 * L := mul_le_mul_of_nonneg_right (by nlinarith) (h0.trans h_step_1207)
  push_cast at h1 ⊢
  nlinarith

variable {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k)

abbrev aux_decl_34 (e : ℕ) : A.M.Sub (Fin e ⊕ AuxNs5479 E.R) := aux_decl_764 ⊤ (lam E.z E.R)
abbrev aux_decl_425 (e : ℕ) : Matrix (AuxNs5479 E.R) (Fin e ⊕ AuxNs5479 E.R) ℤ := aux_decl_172 (co E.aux_sym_9587 E.R e)

theorem aux_eq_lem_13129 (e : ℕ) : E.aux_decl_973 e = (lam E.z E.R).aux_sym_254 (aux_sym_9362 ℚ (co E.aux_sym_9587 E.R e)) :=
    aux_eq_lem_5943 E.toAuxStruct29 E.cast E.one e

theorem aux_eq_lem_13005 {P : Nat.Primes} {E' : AuxStruct29 (A.res P).M k} (h : E.AuxNs3959 P E') (e : ℕ) :
    E'.aux_decl_973 e = (A.red P (lam E.z E.R)).aux_sym_254 (aux_sym_9362 _ (co E.aux_sym_9587 E.R e)) := by
  obtain ⟨hg, hz, hR⟩ := h
  rw [aux_eq_lem_5943 E' hg E.one e, aux_eq_lem_3181, show E'.z = _ from funext hz, hR]

theorem aux_le_lem_9334 {P : Nat.Primes} {E' : AuxStruct29 (A.res P).M k} (h : E.AuxNs3959 P E') (e : ℕ) :
    A.red P (E.aux_decl_973 e) ≤ E'.aux_decl_973 e := by
  have key := le_of_matrix_lem_131 P (co E.aux_sym_9587 E.R e) ⊤ (lam E.z E.R)
  rw [top_inf_eq, ← aux_eq_lem_13129] at key
  exact (aux_eq_lem_13005 E h e).symm ▸ key.trans inf_le_right

variable (d : AuxNs273 A)

include d in
theorem aux_le_lem_8828 {P : Nat.Primes} {E' : AuxStruct29 (A.res P).M k} (h : E.AuxNs3959 P E') (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) ≤ A.aux_sym_9836 P (aux_decl_425 E e) (aux_decl_34 E e) := by
  rw [aux_eq_lem_13005 E h, aux_eq_lem_13129]
  exact aux_le_lem_9387 _ d (aux_lem_21197 E) P

theorem log_sum_le_of_finset_lem_40 (ν : AuxNs3 A) {e m : ℕ} (hR : 1 ≤ E.aux_sym_5734) (he : e ≤ 3 * m) (hm : E.aux_sym_5734 ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.aux_sym_7532 ν (E.z v) - d.logSumDef_23 ν (aux_sym_4418 (aux_decl_425 E e) (aux_decl_34 E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ
        (aux_decl_425 E e) (aux_decl_34 E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.logSumDef_23 ν (E.aux_decl_973 e) := by
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast aux_sym_6723 E hR
  have key := log_card_le_of_finset_lem_25 (co E.aux_sym_9587 E.R e) d ν (aux_lem_21197 E)
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * E.H)) (aux_lem_4280 E e) s hs
  rw [sum_eq_lem_392, ← aux_eq_lem_13129, Fintype.card_fin, card_sum_eq_lem_5] at key
  have := aux_le_lem_7763 (R := ∑ v, E.R v) (H := E.H) he hm (hR.trans hm) (by exact_mod_cast hH)
  dsimp only [aux_decl_425, aux_decl_34]
  linarith

theorem log_sum_le_lem_60 (ν : AuxNs3 A) {e : ℕ} (he : 2 * E.aux_sym_5734 ≤ e) :
    ∑ v, -d.aux_sym_7532 ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.logSumDef_23 ν (E.aux_decl_973 e) := by
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | hR
  ·
    have aux_sym_6910 : lam E.z E.R = ⊤ := by
      have : IsEmpty (AuxNs5479 E.R) := ⟨fun ⟨v, j⟩ => by
        have := j.isLt; have := Finset.sum_eq_zero_iff.mp h0 v (Finset.mem_univ v); omega⟩
      exact (congrArg aux_sym_10033.aux_sym_3244 (funext isEmptyElim : _ = fun _ => ⊤)).trans aux_sym_10033.aux_eq_lem_13467
    have hs := sum_eq_lem_392 E d ν
    rw [aux_sym_6910, d.aux_eq_zero_lem_1733] at hs
    rw [aux_eq_lem_13129, aux_sym_6910, AuxStruct26.Sub.eq_of_matrix_lem_10, d.aux_eq_zero_lem_1733, ← hs]
    have := Real.log_natCast_nonneg (2 * E.H * e)
    push_cast at this
    nlinarith [sq_nonneg (e : ℝ)]
  have h_step_5657 : aux_sym_4418 (aux_decl_425 E e) (aux_decl_34 E e) = ⊤ := by
    change AuxStruct26.Sub.map (aux_sym_9362 ℚ (aux_decl_172 _)) _ = ⊤
    rw [eq_of_matrix_lem_439]
    exact aux_eq_lem_809 _ _ (eq_of_det_lem_2 E.toAuxStruct29 E.cast E.one he)
  have key := log_sum_le_of_finset_lem_40 E d ν (e := e) (m := e) hR
      (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
  rw [h_step_5657, d.aux_eq_zero_lem_1733, Finset.sum_empty] at key
  linarith

theorem log_sum_le_of_finset_lem_21 (hR : 1 ≤ E.aux_sym_5734) {e : ℕ} (he : e ≤ 2 * E.aux_sym_5734 + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.aux_sym_9836 P (aux_decl_425 E e) (aux_decl_34 E e) * Real.log P -
      90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ d.deg (E.aux_decl_973 e) := by
  have key := log_sum_le_of_finset_lem_40 E d (AuxNs3.triv A) (e := e) (m := E.aux_sym_5734) hR (by omega) le_rfl s
    (Finset.disjoint_empty_right s)
  simp only [d.aux_eq_lem_12969, d.aux_eq_lem_2290, mul_comm (Real.log _) (A.aux_sym_9836 _ _ _)] at key
  have h_step_5657 : d.deg (aux_sym_4418 (aux_decl_425 E e) (aux_decl_34 E e)) ≤ 0 :=
    d.nonpos _ (of_matrix_lem_316 _ (aux_lem_33532 aux_sym_5968 (aux_lem_21197 E)))
  linarith

end AuxNs6798
end aux_sym_4249
