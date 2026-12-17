module
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq11
import Proofs.Matrix.MatrixLogFinsetEq2
import Proofs.Matrix.MatrixFinsetEq5

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

theorem aux_le_lem_949 (m : ℕ) : 0 ≤ aux_sym_9945 m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp [aux_sym_9945]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
theorem aux_lem_27594 : Monotone aux_sym_9945 := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [aux_sym_9945] using aux_le_lem_949 b
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul h2 (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
    (by linarith)
theorem lt_of_matrix_lem_8 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < matrixProdDef_7 t := AuxNs5324.lt_of_matrix_lem_8 t
theorem eq_of_matrix_lem_804 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    aux_sym_9362 ℚ (aux_sym_4669 t) = (matrixProdDef_7 t : ℚ) • t := AuxNs5324.eq_of_matrix_lem_804 t

namespace AuxNs273
open aux_sym_279 AuxNs5324
variable {A : aux_sym_279} (d : AuxNs273 A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem aux_lem_32774 : d.deg (⊥ : A.M.Sub ι) = 0 := AuxNs5324.aux_lem_32774 d
theorem aux_eq_zero_lem_858 : d.deg (⊤ : A.M.Sub ι) = 0 := AuxNs5324.aux_eq_zero_lem_858 d
theorem sum_eq_lem_266 {U : ι → A.M.Sub Unit} (h : ∀ j, A.AuxNs457 (U j)) : d.deg (aux_sym_10033.aux_sym_3244 U) = ∑ j, d.deg (U j) :=
  AuxNs5324.sum_eq_lem_266 d h
theorem sum_eq_lem_175 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.AuxNs457 (S j)) :
    d.deg (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := AuxNs5324.sum_eq_lem_175 d J S h

private theorem ne_zero_of_matrix_lem_3 {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (matrixProdDef_7 t : ℚ) ≠ 0 := by
  exact_mod_cast (AuxNs5324.lt_of_matrix_lem_8 t).ne'
private theorem ne_zero_of_matrix_lem_5 {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (matrixProdDef_7 t : ℤ) ≠ 0 := by
  exact_mod_cast (AuxNs5324.lt_of_matrix_lem_8 t).ne'

private theorem eq_of_matrix_lem_191 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) : aux_sym_9362 ℚ (aux_sym_4669 s * aux_sym_4669 t) = ((matrixProdDef_7 s * matrixProdDef_7 t : ℤ) : ℚ) • (s * t) := by
  rw [AuxNs5324.eq_of_matrix_lem_2, AuxNs5324.eq_of_matrix_lem_804, AuxNs5324.eq_of_matrix_lem_804, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  push_cast
  ring_nf

theorem log_eq_of_matrix_lem_3 (hS : A.AuxNs457 S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : aux_sym_9362 ℚ t' = (q : ℚ) • t) :
    d.matrixLogDef_4 S t = d.aux_sym_10069 S t' - aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have key : q • aux_sym_4669 t = (matrixProdDef_7 t : ℤ) • t' := AuxNs5324.matrix_injective_lem <| by
    rw [AuxNs5324.eq_of_matrix_lem_299, AuxNs5324.eq_of_matrix_lem_299, AuxNs5324.eq_of_matrix_lem_804, h, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have v := congrArg (d.aux_sym_10069 S) key
  rw [AuxNs5324.aux_eq_lem_12039 d hS hq, AuxNs5324.aux_eq_lem_12039 d hS (ne_zero_of_matrix_lem_5 t), AuxNs5324.aux_lem_24248 (ne_zero_of_matrix_lem_3 t) (AuxNs5324.eq_of_matrix_lem_804 t),
    AuxNs5324.aux_lem_24248 (by exact_mod_cast hq) h] at v
  rw [show Real.log |((matrixProdDef_7 t : ℤ) : ℝ)| = Real.log (matrixProdDef_7 t) by simp] at v
  unfold matrixLogDef_4
  linarith
theorem eq_of_matrix_lem_790 (hS : A.AuxNs457 S) (t : Matrix κ ι ℤ) : d.matrixLogDef_4 S (aux_sym_9362 ℚ t) = d.aux_sym_10069 S t := by
  rw [d.log_eq_of_matrix_lem_3 hS one_ne_zero (t' := t) (by simp)]
  simp
theorem log_eq_of_matrix_lem_2 (hS : A.AuxNs457 S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.matrixLogDef_4 S (q • t) = d.matrixLogDef_4 S t + aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨r, u, hr, hu⟩ := AuxNs5324.aux_lem_29426 t
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have h1 : aux_sym_9362 ℚ (q.num • u) = ((r * q.den : ℤ) : ℚ) • (q • t) := by
    rw [AuxNs5324.eq_of_matrix_lem_299, hu, smul_smul, smul_smul]
    congr 1
    rw [← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [d.log_eq_of_matrix_lem_3 hS (mul_ne_zero hr (by exact_mod_cast q.den_nz)) h1, d.log_eq_of_matrix_lem_3 hS hr hu, AuxNs5324.aux_eq_lem_12039 d hS hn,
    AuxNs5324.aux_lem_24248 (by exact_mod_cast hr) hu, AuxStruct26.Sub.eq_of_matrix_lem_555 (Ne.isUnit hq)]
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hd' : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast q.den_nz
  rw [hq', abs_div, Real.log_div (abs_ne_zero.2 (by exact_mod_cast hn)) (abs_ne_zero.2 hd')]
  push_cast
  rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hr)) (abs_ne_zero.2 hd')]
  ring
theorem matrix_eq_zero_lem_4 [DecidableEq ι] (hS : A.AuxNs457 S) : d.matrixLogDef_4 S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← AuxNs5324.matrix_eq_lem_6, d.eq_of_matrix_lem_790 hS, AuxNs5324.eq_of_matrix_lem_818 d (s := 1) (Matrix.one_mul _)]
  simp only [aux_sym_279.aux_sym_4418, AuxNs5324.matrix_eq_lem_6, AuxStruct26.Sub.aux_lem_78, sub_self]
theorem eq_zero_of_matrix_lem_27 (hS : A.AuxNs457 S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.matrixLogDef_4 S t = 0 := by
  unfold matrixLogDef_4
  rw [h, aux_sym_3844.aux_eq_zero_lem_1398, AuxNs5324.eq_zero_of_matrix_lem_6 d (by rw [AuxNs5324.aux_lem_24248 (ne_zero_of_matrix_lem_3 t) (AuxNs5324.eq_of_matrix_lem_804 t)]; exact h)]; simp
theorem eq_of_matrix_lem_690 (hS : A.AuxNs457 S) {t t' : Matrix κ ι ℚ} (h : S ≤ AuxStruct26.Sub.aux_sym_254 (t - t') ⊥) :
    d.matrixLogDef_4 S t = d.matrixLogDef_4 S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := AuxNs5324.matrix_ne_zero_lem_2 t t'
  rw [d.log_eq_of_matrix_lem_3 hS hq hu, d.log_eq_of_matrix_lem_3 hS hq hu', AuxNs5324.aux_eq_lem_31 h, AuxNs5324.aux_eq_lem_13753 d (t := u) (t' := u')]
  rwa [hu, hu', ← smul_sub, AuxStruct26.Sub.eq_of_matrix_lem_911 (Ne.isUnit (by exact_mod_cast hq))]
theorem matrix_eq_lem_246 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.matrixLogDef_4 (aux_decl_764 S S') (Matrix.fromBlocks t 0 0 t') = d.matrixLogDef_4 S t + d.matrixLogDef_4 S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := AuxNs5324.matrix_ne_zero_lem_2 t t'
  have hb : aux_sym_9362 ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [AuxNs5324.eq_of_matrix_lem_925, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.log_eq_of_matrix_lem_3 (aux_sym_279.aux_lem_33532 hS hS') hq hb, d.log_eq_of_matrix_lem_3 hS hq hu, d.log_eq_of_matrix_lem_3 hS' hq hu',
    AuxNs5324.eq_of_matrix_lem_28 d hS hS', aux_sym_279.aux_decl_764, AuxStruct26.Sub.matrix_eq_lem_95, aux_sym_3844.aux_eq_lem_431]
  ring
theorem eq_of_matrix_lem_158 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.AuxNs457 S)
    (t : Matrix κ ι ℚ) : d.matrixLogDef_4 (aux_decl_290 e S) (t.submatrix f.symm e.symm) = d.matrixLogDef_4 S t := by
  obtain ⟨q, u, hq, hu⟩ := AuxNs5324.aux_lem_29426 t
  have hp : aux_sym_9362 ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm := by
    ext i j
    simpa using congrFun (congrFun hu (f.symm i)) (e.symm j)
  rw [d.log_eq_of_matrix_lem_3 (aux_sym_279.of_matrix_lem_316 _ hS) hq hp, d.log_eq_of_matrix_lem_3 hS hq hu, AuxNs5324.eq_of_matrix_lem_847 d e f hS, AuxNs5324.eq_of_matrix_lem_389,
    AuxNs5324.aux_eq_lem_8528]
theorem eq_of_matrix_lem_574 (g : aux_sym_4202 aux_sym_247) (hS : A.AuxNs457 S) (t : Matrix κ ι ℚ) :
    d.matrixLogDef_4 ((A.act.hom g).app ι S) t = d.matrixLogDef_4 S t := by
  have h2 := AuxNs5324.eq_of_matrix_lem_618 d g hS ((2 : ℤ) • aux_sym_4669 t)
  rw [AuxNs5324.aux_eq_lem_12039 d (aux_sym_279.aux_lem_15512 g hS) two_ne_zero, AuxNs5324.aux_eq_lem_12039 d hS two_ne_zero, AuxNs5324.eq_of_matrix_lem_618 d g hS,
    AuxNs5324.aux_lem_24248 (ne_zero_of_matrix_lem_3 t) (AuxNs5324.eq_of_matrix_lem_804 t), AuxNs5324.aux_lem_24248 (ne_zero_of_matrix_lem_3 t) (AuxNs5324.eq_of_matrix_lem_804 t)] at h2
  have e := mul_right_cancel₀ (by norm_num : Real.log |((2 : ℤ) : ℝ)| ≠ 0) (add_left_cancel h2)
  unfold matrixLogDef_4
  rw [AuxNs5324.eq_of_matrix_lem_618 d g hS, e]
theorem det_log_eq_of_matrix_lem_3 [DecidableEq κ] (hS : A.AuxNs457 S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.matrixLogDef_4 S (p * t) = d.matrixLogDef_4 S t + Real.log |(p.det : ℝ)| := by
  have hc := eq_of_matrix_lem_191 p t
  have aux_sym_6395 : ((aux_sym_4669 p).det : ℚ) = (matrixProdDef_7 p : ℚ) ^ Fintype.card κ * p.det := by
    rw [Int.cast_det, ← Matrix.det_smul]
    exact congrArg Matrix.det (AuxNs5324.eq_of_matrix_lem_804 p)
  have hP : (aux_sym_4669 p).det ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at aux_sym_6395
    exact (mul_ne_zero (pow_ne_zero _ (ne_zero_of_matrix_lem_3 p)) hp) aux_sym_6395.symm
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← AuxStruct26.Sub.aux_eq_lem_195, ht]
    exact AuxStruct26.Sub.eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv p (Ne.isUnit hp))
  rw [d.log_eq_of_matrix_lem_3 hS (mul_ne_zero (ne_zero_of_matrix_lem_5 p) (ne_zero_of_matrix_lem_5 t)) hc,
    AuxNs5324.det_log_eq_of_matrix_lem_2 d hS (by rw [AuxNs5324.aux_lem_24248 (ne_zero_of_matrix_lem_3 t) (AuxNs5324.eq_of_matrix_lem_804 t)]; exact ht) hP,
    d.log_eq_of_matrix_lem_3 hS (ne_zero_of_matrix_lem_5 t) (AuxNs5324.eq_of_matrix_lem_804 t), htop, ht, aux_sym_3844.aux_eq_lem_930, A.mass, ← Rat.cast_intCast, aux_sym_6395]
  have h_step_42058 : (matrixProdDef_7 p : ℝ) ≠ 0 := by exact_mod_cast ne_zero_of_matrix_lem_3 p
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Int.cast_mul, Int.cast_natCast]
  rw [abs_mul, abs_mul, abs_pow]
  simp only [Nat.abs_cast]
  rw [Real.log_mul h_step_42058 (by exact_mod_cast ne_zero_of_matrix_lem_3 t),
    Real.log_mul (pow_ne_zero _ h_step_42058) (abs_ne_zero.2 (by exact_mod_cast hp)), Real.log_pow]
  ring
theorem eq_of_matrix_lem_872 (hS : A.AuxNs457 S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.matrixLogDef_4 S (s * t) + d.matrixLogDef_4 (S ⊓ AuxStruct26.Sub.aux_sym_254 (s * t) ⊥) t = d.matrixLogDef_4 S t + d.matrixLogDef_4 (S.map t : A.M.Sub κ) s := by
  have hc := eq_of_matrix_lem_191 s t
  have h_step_10826 := mul_ne_zero (ne_zero_of_matrix_lem_5 s) (ne_zero_of_matrix_lem_5 t)
  have v := AuxNs5324.eq_of_matrix_lem_767 d hS (aux_sym_4669 s) (aux_sym_4669 t)
  rw [AuxNs5324.aux_lem_578 (by exact_mod_cast h_step_10826) hc S, AuxNs5324.aux_lem_24248 (ne_zero_of_matrix_lem_3 t) (AuxNs5324.eq_of_matrix_lem_804 t)] at v
  rw [d.log_eq_of_matrix_lem_3 hS h_step_10826 hc, d.log_eq_of_matrix_lem_3 (aux_sym_279.aux_lem_2807 hS (aux_sym_279.of_matrix_lem_107 _ aux_sym_279.aux_sym_9692)) (ne_zero_of_matrix_lem_5 t)
    (AuxNs5324.eq_of_matrix_lem_804 t), d.log_eq_of_matrix_lem_3 hS (ne_zero_of_matrix_lem_5 t) (AuxNs5324.eq_of_matrix_lem_804 t),
    d.log_eq_of_matrix_lem_3 (aux_sym_279.of_matrix_lem_316 _ hS) (ne_zero_of_matrix_lem_5 s) (AuxNs5324.eq_of_matrix_lem_804 s)]
  have hl := aux_sym_3844.eq_of_matrix_lem_354 s (S.map t : A.M.Sub κ)
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← AuxStruct26.Sub.eq_of_matrix_lem_378, AuxStruct26.Sub.aux_eq_lem_255] at hl
  rw [← AuxStruct26.Sub.aux_eq_lem_195]
  rw [← AuxStruct26.Sub.aux_eq_lem_195] at hl
  push_cast
  rw [abs_mul, Nat.abs_cast, Nat.abs_cast,
    Real.log_mul (by exact_mod_cast ne_zero_of_matrix_lem_3 s) (by exact_mod_cast ne_zero_of_matrix_lem_3 t)]
  linear_combination v + Real.log (matrixProdDef_7 t) * hl
theorem matrix_eq_lem_133 [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.matrixLogDef_4 (aux_decl_764 S S') (Matrix.fromCols t t') = d.matrixLogDef_4 S t -
      d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := AuxNs5324.matrix_ne_zero_lem_2 t t'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hc : aux_sym_9362 ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [AuxNs5324.eq_of_matrix_lem_423, hu, hu']
    ext i j
    cases j <;> simp
  have h_step_11963 := aux_sym_279.aux_lem_33532 hS hS'
  have v := AuxNs5324.matrix_eq_lem_243 d hS hS' (t := u) (t' := u')
    (by rw [AuxNs5324.aux_lem_24248 hq' hu, AuxNs5324.aux_lem_24248 hq' hu']; exact h)
  rw [AuxNs5324.aux_lem_578 hq' hc] at v
  rw [show Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ) = aux_sym_9362 ℚ (Matrix.fromCols 0 1) by
      rw [AuxNs5324.eq_of_matrix_lem_423, AuxNs5324.matrix_eq_zero_lem, AuxNs5324.matrix_eq_lem_6],
    d.eq_of_matrix_lem_790 (aux_sym_279.aux_lem_2807 h_step_11963 (aux_sym_279.of_matrix_lem_107 _ aux_sym_279.aux_sym_9692)), d.log_eq_of_matrix_lem_3 h_step_11963 hq hc,
    d.log_eq_of_matrix_lem_3 hS hq hu, v, aux_sym_279.aux_decl_764, AuxStruct26.Sub.matrix_eq_lem_72, sup_eq_left.2 h]
  ring

theorem log_card_le_of_matrix_lem_17 (hS : A.AuxNs457 S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : matrixDef_16 t N) :
    d.matrixLogDef_4 S t ≤ aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t) * Real.log N + 2 * aux_sym_9945 (Fintype.card ι + Fintype.card κ) := by
  by_cases h0 : (S.map t : A.M.Sub κ) = ⊥
  · rw [d.eq_zero_of_matrix_lem_27 hS h0, h0, aux_sym_3844.aux_eq_zero_lem_1398, zero_mul, zero_add]
    exact mul_nonneg zero_le_two (aux_le_lem_949 _)
  have hD : (0 : ℝ) < matrixProdDef_7 t := by exact_mod_cast AuxNs5324.lt_of_matrix_lem_8 t
  have h_step_1308 : ∀ k i, ((aux_sym_4669 t k i).natAbs : ℝ) ≤ matrixProdDef_7 t * N := fun k i => by
    have e : ((aux_sym_4669 t k i : ℚ) : ℝ) = (matrixProdDef_7 t : ℝ) * (t k i : ℝ) := by
      have := congrFun (congrFun (AuxNs5324.eq_of_matrix_lem_804 t) k) i
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      push_cast
      ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, e, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (ht k i) hD.le
  have hq : ⌊(matrixProdDef_7 t : ℝ) * N⌋₊ ≠ 0 := fun aux_sym_2439 => h0 <| by
    have hz : aux_sym_4669 t = 0 := by ext k i; simpa [aux_sym_2439] using Nat.le_floor (h_step_1308 k i)
    have := AuxNs5324.eq_of_matrix_lem_804 t
    rw [hz, AuxNs5324.matrix_eq_zero_lem] at this
    rw [(smul_eq_zero.1 this.symm).resolve_left (ne_zero_of_matrix_lem_3 t)]
    exact AuxStruct26.Sub.matrix_eq_lem_244 S
  have hle := AuxNs5324.aux_le_lem_2273 d hS hq (t := aux_sym_4669 t) fun k i => Nat.le_floor (h_step_1308 k i)
  rw [AuxNs5324.aux_lem_24248 (ne_zero_of_matrix_lem_3 t) (AuxNs5324.eq_of_matrix_lem_804 t)] at hle
  have aux_sym_5417 : Real.log ⌊(matrixProdDef_7 t : ℝ) * N⌋₊ ≤ Real.log (matrixProdDef_7 t) + Real.log N := by
    rw [← Real.log_mul hD.ne' hN.ne']
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq) (Nat.floor_le (by positivity))
  unfold matrixLogDef_4
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_5417 (aux_sym_3844.aux_le_lem_9167 (M := A.M) (S.map t : A.M.Sub κ))]
theorem aux_lem_171 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  have e : A.aux_sym_358 (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 S S') =
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ S S' := by simp only [aux_sym_279.aux_sym_358, aux_sym_279.matrix_eq_lem_88]
  linarith [AuxNs5324.aux_lem_171 d hS hS']

private theorem log_card_le_of_matrix_lem_12 [DecidableEq ι] (hS : A.AuxNs457 S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : matrixDef_16 t (|(c : ℝ)| ^ e)) :
    aux_sym_3844.aux_sym_6360 S * Real.log |(c : ℝ)| - 2 * aux_sym_9945 (Fintype.card κ + Fintype.card ι) ≤ d.matrixLogDef_4 S l := by
  have hce : c ^ (e + 1) ≠ 0 := pow_ne_zero _ hc
  have hm := d.eq_of_matrix_lem_872 hS t l
  rw [h, d.log_eq_of_matrix_lem_2 hS _ hce, d.matrix_eq_zero_lem_4 hS, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.eq_of_matrix_lem_911 (Ne.isUnit hce),
    AuxStruct26.Sub.aux_lem_27450, inf_bot_eq, d.eq_zero_of_matrix_lem_27 aux_sym_279.aux_sym_9692 (AuxStruct26.Sub.eq_of_matrix_lem_14 _), Rat.cast_pow, abs_pow,
    Real.log_pow] at hm
  have hle := d.log_card_le_of_matrix_lem_17 (aux_sym_279.of_matrix_lem_316 l hS) (pow_pos (abs_pos.2 (by exact_mod_cast hc)) e) ht
  rw [AuxStruct26.Sub.aux_eq_lem_195, h, AuxStruct26.Sub.eq_of_matrix_lem_555 (Ne.isUnit hce), AuxStruct26.Sub.aux_lem_78, Real.log_pow] at hle
  push_cast at hm hle
  nlinarith

private theorem aux_le_lem_10558 {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h' a) (by positivity)

private theorem aux_sym_8026 {p : ℤ × ℤ} {a b : ℤ} (hab : |a| ≤ |b|) (h : (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) :
    ht p = Real.log |(b : ℝ)| := by
  have : a.natAbs ≤ b.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hab
    exact_mod_cast hab
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ht, max_eq_right this, Nat.cast_natAbs, Int.cast_abs]
  · rw [ht, max_eq_left this, Nat.cast_natAbs, Int.cast_abs]

theorem aux_le_lem_62 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.AuxNs457 S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    aux_sym_3844.aux_sym_6360 S * ht p - 2 * aux_sym_9945 (2 * e + 1) ≤ d.matrixLogDef_4 S (aux_sym_10033.auxDef_4167 (p.2 : ℚ) (-p.1) e) := by
  have hcard : Fintype.card (Fin (e + 1)) + Fintype.card (Fin e) = 2 * e + 1 := by simp; ring
  rcases le_total |p.1| |p.2| with h | h
  ·
    have hc : p.2 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.1)).1 (by simpa [h0] using h), h0] at hp
    have key := d.log_card_le_of_matrix_lem_12 hS (l := aux_sym_10033.auxDef_4167 (p.2 : ℚ) (-p.1) e)
      (t := (p.2 : ℚ) • aux_sym_10033.matrixDef_155 (p.2 : ℚ) (-p.1) e) (c := p.2) (by exact_mod_cast hc) (e := e)
      (by rw [Matrix.smul_mul, aux_sym_10033.aux_eq_lem_16648, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, aux_sym_10033.matrixDef_155, smul_eq_mul]
        split_ifs with hjm
        · rw [show (p.2 : ℚ) * ((-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j))) =
              (-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j) + 1) by ring]
          exact aux_le_lem_10558 (α := (p.2 : ℚ)) (β := -(p.1 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_intCast, ← aux_sym_8026 h (Or.inl ⟨rfl, rfl⟩)] at key
  ·
    have hc : p.1 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.2)).1 (by simpa [h0] using h), h0] at hp
    have key := d.log_card_le_of_matrix_lem_12 hS (l := aux_sym_10033.auxDef_4167 (p.2 : ℚ) (-p.1) e)
      (t := (-(p.1 : ℚ)) • aux_sym_10033.matrixDef_174 (p.2 : ℚ) (-p.1) e) (c := -(p.1 : ℚ)) (by simpa using hc) (e := e)
      (by rw [Matrix.smul_mul, aux_sym_10033.aux_eq_lem_429, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, aux_sym_10033.matrixDef_174, smul_eq_mul]
        split_ifs with hjm
        · rw [show (-(p.1 : ℚ)) * ((-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m))) =
              (-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m) + 1) by ring]
          exact aux_le_lem_10558 (α := -(p.1 : ℚ)) (β := (p.2 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_neg, Rat.cast_intCast, abs_neg, ← aux_sym_8026 h (Or.inr ⟨rfl, rfl⟩)] at key

end AuxNs273
end aux_sym_4249
