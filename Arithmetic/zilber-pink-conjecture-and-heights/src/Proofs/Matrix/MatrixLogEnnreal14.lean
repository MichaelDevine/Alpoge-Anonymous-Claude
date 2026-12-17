module
public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Polynomial.PolyMatrixSubmoduleEq6
import Proofs.Measure.MeasureIntegralMatrixEq7

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs4651
open AuxStruct26 AuxStruct26.Sub aux_sym_10033 aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k)

abbrev aux_decl_1022 (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := auxDef_4167 1 0 e

theorem aux_eq_lem_15180 (e : ℕ) : aux_sym_9362 ℚ (aux_decl_1022 e) = auxDef_4167 1 0 e := by
  ext
  simp [aux_sym_9362, aux_decl_1022, auxDef_4167, apply_ite]

theorem aux_eq_lem_11742 (e : ℕ) : matrixDef_26 ℤ (Fin.succ : Fin e → Fin (e + 1)) * aux_decl_1022 e = 1 := by
  ext
  simp [eq_of_matrix_lem_103, aux_decl_1022, auxDef_4167, Matrix.one_apply, Fin.ext_iff]

theorem aux_eq_lem_15685 (h₀ : E.aux_sym_10349 (0, 1)) (e : ℕ) :
    aux_decl_255 (ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) = aux_sym_4418 (aux_decl_1022 e) (E.aux_decl_973 e) := by
  have hoff : E.aux_sym_10349 (0, -1) := ⟨by simp, fun v => by simpa [aux_sym_10033.AuxStruct29.aux_sym_378] using h₀.2 v⟩
  have hbot := aux_sym_10033.aux_eq_lem_10214 (M := A.M) (p := ((0 : ℚ), (1 : ℚ))) (by simp) e
  simp only [neg_zero] at hbot
  simp only [aux_decl_255, aux_sym_4418, aux_eq_lem_6986, Int.cast_zero, hbot, aux_eq_lem_15180]
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_15587 (D := E.toAuxStruct29) hoff e, AuxStruct26.Sub.aux_eq_lem_36, inf_comm]

theorem aux_le_lem_1738 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.AuxNs457 S) :
    d.deg (aux_sym_4418 (aux_decl_1022 e) S) ≤ d.deg S + 2 * aux_sym_9945 (2 * e + 1) := by
  set p : Matrix (Fin e) (Fin (e + 1)) ℤ := matrixDef_26 ℤ Fin.succ
  have hT : A.AuxNs457 (aux_sym_4418 (aux_decl_1022 e) S) := of_matrix_lem_316 _ hS
  have h_step_14939 : aux_sym_4418 p (aux_sym_4418 (aux_decl_1022 e) S) = S := by
    rw [aux_sym_4418, aux_sym_4418, AuxStruct26.Sub.aux_eq_lem_195, eq_of_matrix_lem_461 ℚ (aux_eq_lem_11742 e), AuxStruct26.Sub.aux_lem_78]
  have hnorm : matrixDef_16 (aux_sym_9362 ℚ p) 1 := fun i j => by
    simp [aux_sym_9362, p, matrixDef_26]
    split_ifs <;> simp
  have aux_sym_6589 := d.log_card_le_of_matrix_lem_17 hT one_pos hnorm
  rw [d.eq_of_matrix_lem_790 hT] at aux_sym_6589
  simp [AuxNs273.aux_sym_10069, h_step_14939, show e + 1 + e = 2 * e + 1 by ring] at aux_sym_6589
  have h_step_13495 : 0 ≤ A.aux_sym_358 p (aux_sym_4418 (aux_decl_1022 e) S) := by simp [aux_eq_lem_10292 (d.summable _ _ hT)]
  linarith [d.nonpos _ (of_matrix_lem_368 p hT)]

theorem aux_le_lem_1987 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.AuxNs457 S) : d.aux_sym_10069 S (ev 0 e) ≤ 2 * aux_sym_9945 (e + 1) := by
  have hnorm : matrixDef_16 (aux_sym_9362 ℚ (ev 0 e)) 1 := fun k i => by
    simp [aux_sym_9362, aux_eq_lem_10329, abs_pow, pow_le_one₀]
  simpa [d.eq_of_matrix_lem_790 hS] using d.log_card_le_of_matrix_lem_17 hS one_pos hnorm

theorem aux_le_lem_7711 (h₀ : E.aux_sym_10349 (0, 1)) (e : ℕ) : A.aux_sym_358 (ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) ≤
    d.deg (E.aux_decl_973 e) - d.deg (E.aux_decl_973 (e + 1)) + 4 * aux_sym_9945 (2 * e + 2) := by
  have hW := aux_lem_26930 E.toAuxStruct29 E.fin
  have aux_sym_5181 := aux_eq_lem_15685 E h₀ e ▸ aux_le_lem_1738 d (hW e)
  have aux_sym_6589 := aux_le_lem_1987 d (hW (e + 1))
  unfold AuxNs273.aux_sym_10069 at aux_sym_6589
  linarith [d.nonpos _ (of_matrix_lem_316 (aux_sym_9362 ℚ (ev 0 (e + 1))) (hW (e + 1))),
    aux_lem_27594 (show e + 1 + 1 ≤ 2 * e + 2 by omega), aux_lem_27594 (show 2 * e + 1 ≤ 2 * e + 2 by omega)]

theorem aux_sym_6723 (hR : 1 ≤ E.aux_sym_5734) : 1 ≤ E.H := by
  obtain ⟨v⟩ : Nonempty (Fin k) := by
    by_contra hk
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, not_nonempty_iff.1 hk] at hR
  by_contra hH
  have hz : E.aux_sym_9587 v = 0 := by
    ext i j
    have h := Finset.sup_le_iff.1 (E.bound v) (i, j) (Finset.mem_univ _)
    simp only [Matrix.zero_apply] at h ⊢
    omega
  simpa [hz] using E.one v

theorem aux_le_lem_7763 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * aux_sym_9945 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_step_6656 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h_step_32201 : (2 : ℝ) * (4 * R) ≤ (2 * H * R) ^ 3 := by
    have h := one_le_mul_of_one_le_of_one_le h_step_6656 hR1
    nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ R) h_step_6656,
      mul_le_mul h h zero_le_one (by positivity)]
  have aux_sym_5417 := Real.log_le_log (by positivity) h_step_32201
  simp only [aux_sym_9945, Real.log_pow] at aux_sym_5417 ⊢
  push_cast at aux_sym_5417 ⊢
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)]

def aux_decl_515 (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_9836 ℓ (ev 0 (e + 1)) (E.aux_decl_973 (e + 1))

theorem aux_le_lem_4316 (ℓ : Nat.Primes) : 0 ≤ aux_decl_515 E ℓ :=
  Finset.sum_nonneg fun _ _ => by simp [eq_of_matrix_lem_838]

theorem log_sum_le_of_finset_lem (h₀ : E.aux_sym_10349 (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, aux_decl_515 E ℓ * Real.log ℓ ≤ -d.deg (E.aux_decl_973 (2 * E.aux_sym_5734)) + 2 * E.aux_sym_5734 * (4 * aux_sym_9945 (4 * E.aux_sym_5734)) := by
  have hW := aux_lem_26930 E.toAuxStruct29 E.fin
  simp only [aux_decl_515, mul_comm _ (Real.log _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum
    (g := fun e => d.deg (E.aux_decl_973 e) - d.deg (E.aux_decl_973 (e + 1)) + 4 * aux_sym_9945 (4 * E.aux_sym_5734)) fun e he => ?_).trans ?_
  · have h := aux_le_lem_7711 d E h₀ e
    unfold aux_sym_279.aux_sym_358 at h
    linarith [(log_of_matrix_lem (d.summable (ev 0 (e + 1)) _ (hW (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (by simp [eq_of_matrix_lem_838]),
      aux_lem_27594 (show 2 * e + 2 ≤ 4 * E.aux_sym_5734 by simp at he; omega)]
  · rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun e => d.deg (E.aux_decl_973 e)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [d.nonpos _ (hW 0)]

theorem log_sum_le_of_finset_lem_37 {C₀ C : ℝ} (hC₀ : d.logFinsetSumDef_20 C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.aux_sym_10349 (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, aux_decl_515 E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with hR | hR
  · simp [aux_decl_515, hR, Finset.sum_nonneg fun v _ => d.aux_sym_3481 (E.fin v)]
  have hH := aux_sym_6723 E hR
  have hL : 0 ≤ Real.log (2 * E.H * E.aux_sym_5734) := Real.log_nonneg (by norm_cast; nlinarith)
  have aux_sym_8976 := (hC₀ E (2 * E.aux_sym_5734) (by omega) hR).1
  rw [Finset.sum_neg_distrib] at aux_sym_8976
  nlinarith [log_sum_le_of_finset_lem d E h₀ s, aux_le_lem_7763 hR hH,
    mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.aux_sym_5734 : ℝ)) hL)]

end aux_sym_4249.AuxNs4651
