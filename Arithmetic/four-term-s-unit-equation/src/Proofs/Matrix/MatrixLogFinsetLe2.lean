module

public import Proofs.Matrix.MatrixNormLog2
public import Proofs.Polynomial.PolyMatrixDet7

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6798
open aux_sym_279 aux_sym_10033 AuxStruct26.Sub

theorem aux_le_lem_7763 {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    aux_sym_2476 e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_step_47210 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have aux_sym_7269 : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have h_step_18423 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have h_step_11960 : Real.log (2 * H) ≤ Real.log (2 * H * m) := Real.log_le_log (by positivity) (by nlinarith)
  have h_step_53091 : Real.log (2 * (7 * m : ℕ)) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) aux_sym_7269 4))
    rw [mul_pow]
    push_cast
    linarith [le_self_pow₀ hm' four_ne_zero]
  have count : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * m ^ 2 := by
    have : 2 * R * (e - 1) ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * m * (3 * m)).trans_eq (by ring)
  have first := mul_le_mul count h_step_11960 h_step_18423 (by positivity)
  have second : aux_sym_9945 (e + 2 * (2 * R)) ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
    refine (aux_lem_27594 (show e + 2 * (2 * R) ≤ 7 * m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left h_step_53091 (Nat.cast_nonneg (7 * m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (h_step_18423.trans h_step_11960)
    rw [aux_sym_9945]
    push_cast at h₁ ⊢
    linarith
  rw [aux_sym_2476, Real.log_pow, ← mul_assoc]
  linarith

variable {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k)

abbrev aux_decl_34 (e : ℕ) : A.M.Sub (Fin e ⊕ AuxNs5479 E.R) := aux_decl_764 ⊤ (lam E.z E.R)
abbrev aux_decl_425 (e : ℕ) : Matrix (AuxNs5479 E.R) (Fin e ⊕ AuxNs5479 E.R) ℤ := aux_decl_172 (co E.aux_sym_9587 E.R e)

theorem aux_eq_lem_13129 (e : ℕ) : E.aux_decl_973 e = (lam E.z E.R).aux_sym_254 (aux_sym_9362 ℚ (co E.aux_sym_9587 E.R e)) :=
  aux_eq_lem_5943 E.toAuxStruct29 E.cast E.one e

theorem aux_eq_lem_13005 {P : Nat.Primes} {E' : AuxStruct29 (A.res P).M k} (h : E.AuxNs3959 P E') (e : ℕ) :
    E'.aux_decl_973 e = (A.red P (lam E.z E.R)).aux_sym_254 (aux_sym_9362 _ (co E.aux_sym_9587 E.R e)) := by
  rw [aux_eq_lem_5943 E' h.1 E.one, aux_eq_lem_3181, h.2.2, funext h.2.1]

theorem aux_le_lem_9334 {P : Nat.Primes} {E' : AuxStruct29 (A.res P).M k} (h : E.AuxNs3959 P E') (e : ℕ) :
    A.red P (E.aux_decl_973 e) ≤ E'.aux_decl_973 e := by
  rw [aux_eq_lem_13129, aux_eq_lem_13005 E h, ← top_inf_eq (aux_sym_254 _ (lam E.z E.R))]
  exact (le_of_matrix_lem_131 P _ ⊤ _).trans inf_le_right

variable (d : AuxNs273 A)

include d in
theorem aux_le_lem_8828 {P : Nat.Primes} {E' : AuxStruct29 (A.res P).M k} (h : E.AuxNs3959 P E') (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) ≤ A.aux_sym_9836 P (aux_decl_425 E e) (aux_decl_34 E e) := by
  rw [aux_eq_lem_13129, aux_eq_lem_13005 E h]
  exact aux_le_lem_9387 _ d (aux_lem_21197 E) P

theorem log_sum_le_of_finset_lem_40 (ν : AuxNs3 A) {e m : ℕ} (hR : 1 ≤ E.aux_sym_5734) (he : e ≤ 3 * m) (hm : E.aux_sym_5734 ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.aux_sym_7532 ν (E.z v) - d.logSumDef_23 ν (aux_sym_4418 (aux_decl_425 E e) (aux_decl_34 E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (aux_decl_425 E e) (aux_decl_34 E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.logSumDef_23 ν (E.aux_decl_973 e) := by
  have hH := aux_sym_6723 E hR
  have one : (1 : ℝ) ≤ (2 * E.H) ^ (e - 1) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have law := log_card_le_of_finset_lem_25 (co E.aux_sym_9587 E.R e) d ν (aux_lem_21197 E) one (aux_lem_4280 E e) s hs
  rw [sum_eq_lem_392, Fintype.card_fin, card_sum_eq_lem_5, ← AuxStruct29.aux_sym_5734, ← aux_eq_lem_13129] at law
  linarith [aux_le_lem_7763 he hm (hR.trans hm) hH]

theorem log_sum_le_lem_60 (ν : AuxNs3 A) {e : ℕ} (he : 2 * E.aux_sym_5734 ≤ e) :
    ∑ v, -d.aux_sym_7532 ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.logSumDef_23 ν (E.aux_decl_973 e) := by
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with hR | hR
  · have empty : IsEmpty (AuxNs5479 E.R) := Fintype.card_eq_zero_iff.1 (by rw [card_sum_eq_lem_5, ← AuxStruct29.aux_sym_5734, hR])
    have top : lam E.z E.R = ⊤ := by rw [lam, ← aux_eq_lem_13467, Subsingleton.elim (fun _ : AuxNs5479 E.R => _) _]
    have log : 0 ≤ Real.log (2 * E.H * e) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * e)
    rw [← sum_eq_lem_392, aux_eq_lem_13129, top, eq_of_matrix_lem_10, d.aux_eq_zero_lem_1733, d.aux_eq_zero_lem_1733, zero_sub, neg_nonpos]
    positivity
  · have law := log_sum_le_of_finset_lem_40 E d ν (e := e) (m := e) hR (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
    rwa [aux_sym_4418, eq_of_matrix_lem_439, aux_eq_lem_809 _ _ (eq_of_det_lem_2 E.toAuxStruct29 E.cast E.one he), d.aux_eq_zero_lem_1733, sub_zero,
      Finset.sum_empty, add_zero] at law

theorem log_sum_le_of_finset_lem_21 (hR : 1 ≤ E.aux_sym_5734) {e : ℕ} (he : e ≤ 2 * E.aux_sym_5734 + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.aux_sym_9836 P (aux_decl_425 E e) (aux_decl_34 E e) * Real.log P -
      90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ d.deg (E.aux_decl_973 e) := by
  have law := log_sum_le_of_finset_lem_40 E d (AuxNs3.triv A) (e := e) hR (by omega) le_rfl s (Finset.disjoint_empty_right _)
  simp only [d.aux_eq_lem_12969, d.aux_eq_lem_2290, mul_comm (Real.log _) (A.aux_sym_9836 _ _ _)] at law
  linarith [d.nonpos _ (of_matrix_lem_316 (aux_sym_9362 ℚ (aux_decl_425 E e)) (aux_lem_33532 aux_sym_5968 (aux_lem_21197 E)))]

end AuxNs6798
end aux_sym_4249
