module

public import Proofs.Measure.MeasureEventuallyFilter10
public import Proofs.Polynomial.PolyMatrixSubmoduleEq
import Proofs.Measure.MeasureIntegralMatrixEq4

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs4651
open AuxStruct26 AuxStruct26.Sub aux_sym_10033 aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k)

abbrev aux_decl_1022 (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := auxDef_4167 1 0 e

theorem aux_eq_lem_15180 (e : ℕ) : aux_sym_9362 ℚ (aux_decl_1022 e) = auxDef_4167 1 0 e := by
  ext i j
  simp [auxDef_4167]

theorem aux_eq_lem_11742 (e : ℕ) : matrixDef_26 ℤ (Fin.succ : Fin e → Fin (e + 1)) * aux_decl_1022 e = 1 := by
  rw [eq_of_matrix_lem_103]
  ext i j
  simp [auxDef_4167, Matrix.one_apply, Fin.ext_iff]

theorem aux_eq_lem_15685 (h₀ : E.aux_sym_10349 (0, 1)) (e : ℕ) :
    aux_decl_255 (ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) = aux_sym_4418 (aux_decl_1022 e) (E.aux_decl_973 e) := by
  have off : E.aux_sym_10349 (0, -1) := ⟨by simp, fun v => by simpa [AuxStruct29.aux_sym_378] using h₀.2 v⟩
  rw [aux_decl_255, aux_sym_4418, aux_eq_lem_6986, aux_eq_lem_15180, aux_eq_lem_10214 (by simp), ← E.aux_eq_lem_15587 off e, aux_eq_lem_36, inf_comm]
  simp

theorem aux_le_lem_1738 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.AuxNs457 S) :
    d.deg (aux_sym_4418 (aux_decl_1022 e) S) ≤ d.deg S + 2 * aux_sym_9945 (2 * e + 1) := by
  have div := d.aux_le_lem_62 hS (p := (0, 1)) isCoprime_one_right
  have split := d.eq_of_matrix_lem_818 (AuxNs3.triv A) (aux_eq_lem_11742 e) hS
  rw [d.aux_eq_lem_12969, d.aux_eq_lem_12969, ← d.eq_of_matrix_lem_790 hS, aux_eq_lem_15180] at split
  simp only [ht, Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right, Nat.cast_one, Real.log_one, mul_zero,
    Int.cast_one, Int.cast_zero, neg_zero] at div
  linarith

theorem aux_le_lem_1987 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.AuxNs457 S) : d.aux_sym_10069 S (ev 0 e) ≤ 2 * aux_sym_9945 (e + 1) := by
  have norm : matrixDef_16 (aux_sym_9362 ℚ (ev 0 e)) 1 := fun k i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [aux_eq_lem_10329, h]
    · simp [aux_eq_lem_10329, h.ne']
  simpa [d.eq_of_matrix_lem_790 hS] using d.log_card_le_of_matrix_lem_17 hS one_pos norm

theorem aux_le_lem_7711 (h₀ : E.aux_sym_10349 (0, 1)) (e : ℕ) : A.aux_sym_358 (ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) ≤
    d.deg (E.aux_decl_973 e) - d.deg (E.aux_decl_973 (e + 1)) + 4 * aux_sym_9945 (2 * e + 2) := by
  have word := aux_lem_26930 E.toAuxStruct29 E.fin
  have h₁ := aux_le_lem_1987 d (word (e + 1))
  have h₂ := aux_le_lem_1738 d (word e)
  have h₃ := d.nonpos _ (of_matrix_lem_316 (aux_sym_9362 ℚ (ev 0 (e + 1))) (word (e + 1)))
  have h₄ : aux_sym_9945 (e + 1 + 1) ≤ aux_sym_9945 (2 * e + 2) := aux_lem_27594 (by omega)
  have h₅ : aux_sym_9945 (2 * e + 1) ≤ aux_sym_9945 (2 * e + 2) := aux_lem_27594 (by omega)
  rw [AuxNs273.aux_sym_10069, aux_eq_lem_15685 E h₀] at h₁
  linarith

theorem aux_sym_6723 (hR : 1 ≤ E.aux_sym_5734) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.aux_sym_9587 v = 0 := by
    ext i j
    have : (E.aux_sym_9587 v i j).natAbs ≤ aux_sym_109 (E.aux_sym_9587 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.aux_sym_9587 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem aux_le_lem_7763 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * aux_sym_9945 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_step_47210 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_step_47210
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [aux_sym_9945]
  push_cast at this ⊢
  linarith

def aux_decl_515 (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_9836 ℓ (ev 0 (e + 1)) (E.aux_decl_973 (e + 1))

theorem aux_le_lem_4316 (ℓ : Nat.Primes) : 0 ≤ aux_decl_515 E ℓ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem log_sum_le_of_finset_lem (h₀ : E.aux_sym_10349 (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, aux_decl_515 E ℓ * Real.log ℓ ≤ -d.deg (E.aux_decl_973 (2 * E.aux_sym_5734)) + 2 * E.aux_sym_5734 * (4 * aux_sym_9945 (4 * E.aux_sym_5734)) := by
  have word := aux_lem_26930 E.toAuxStruct29 E.fin
  have one : ∀ e ∈ Finset.range (2 * E.aux_sym_5734), ∑ ℓ ∈ s, A.aux_sym_9836 ℓ (ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) * Real.log ℓ ≤
      d.deg (E.aux_decl_973 e) - d.deg (E.aux_decl_973 (e + 1)) + 4 * aux_sym_9945 (4 * E.aux_sym_5734) := fun e he => by
    have part := (log_of_matrix_lem (d.summable (ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    have aux_sym_2476 : aux_sym_9945 (2 * e + 2) ≤ aux_sym_9945 (4 * E.aux_sym_5734) := aux_lem_27594 (by have := Finset.mem_range.1 he; omega)
    simp only [mul_comm _ (Real.log _)]
    exact part.trans ((aux_le_lem_7711 d E h₀ e).trans (by linarith))
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun e => d.deg (E.aux_decl_973 e), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm] at sum
  simp only [aux_decl_515, Finset.sum_mul]
  push_cast at sum
  linarith [d.nonpos _ (word 0)]

theorem log_sum_le_of_finset_lem_37 {C₀ C : ℝ} (hC₀ : d.logFinsetSumDef_20 C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.aux_sym_10349 (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, aux_decl_515 E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with hR | hR
  · simpa [aux_decl_515, hR] using Finset.sum_nonneg fun v _ => d.aux_sym_3481 (E.fin v)
  have aux_sym_9676 := (hC₀ E (2 * E.aux_sym_5734) (Nat.le_succ _) hR).1
  have log : 0 ≤ Real.log (2 * E.H * E.aux_sym_5734) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.aux_sym_5734)
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.aux_sym_5734 : ℝ)) log)
  rw [Finset.sum_neg_distrib] at aux_sym_9676
  linarith [log_sum_le_of_finset_lem d E h₀ s, aux_le_lem_7763 hR (aux_sym_6723 E hR)]

end aux_sym_4249.AuxNs4651
