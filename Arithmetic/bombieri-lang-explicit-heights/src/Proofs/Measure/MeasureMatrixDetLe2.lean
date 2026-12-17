module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq3
import Proofs.Matrix.MatrixNormLogEq2
import Proofs.Matrix.MatrixFinsetEq3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

theorem aux_le_lem_949 (m : ℕ) : 0 ≤ aux_sym_9945 m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2 * m))
theorem aux_lem_27594 : Monotone aux_sym_9945 := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [aux_sym_9945] using aux_le_lem_949 n
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2 * m)) n.cast_nonneg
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

theorem log_eq_of_matrix_lem_3 (hS : A.AuxNs457 S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : aux_sym_9362 ℚ t' = (q : ℚ) • t) :
    d.matrixLogDef_4 S t = d.aux_sym_10069 S t' - aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have hd : (matrixProdDef_7 t : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (lt_of_matrix_lem_8 t).ne'
  have common : (matrixProdDef_7 t : ℤ) • t' = q • aux_sym_4669 t := matrix_injective_lem <| by
    rw [eq_of_matrix_lem_299, eq_of_matrix_lem_299, h, eq_of_matrix_lem_804, smul_smul, smul_smul, Int.cast_natCast, mul_comm]
  have h₁ := aux_eq_lem_12039 d hS hd t'
  rw [common, aux_eq_lem_12039 d hS hq, aux_lem_24248 (Int.cast_ne_zero.2 hq) h,
    aux_lem_24248 (Nat.cast_ne_zero.2 (lt_of_matrix_lem_8 t).ne') (eq_of_matrix_lem_804 t), Int.cast_natCast, Nat.abs_cast] at h₁
  rw [matrixLogDef_4]
  linarith
theorem eq_of_matrix_lem_790 (hS : A.AuxNs457 S) (t : Matrix κ ι ℤ) : d.matrixLogDef_4 S (aux_sym_9362 ℚ t) = d.aux_sym_10069 S t := by
  simpa using d.log_eq_of_matrix_lem_3 hS (t := aux_sym_9362 ℚ t) (t' := t) one_ne_zero (by simp)
theorem log_eq_of_matrix_lem_2 (hS : A.AuxNs457 S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.matrixLogDef_4 S (q • t) = d.matrixLogDef_4 S t + aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨a, u, ha, hu⟩ := aux_lem_29426 t
  have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hu' : aux_sym_9362 ℚ (q.num • u) = ((a * q.den : ℤ) : ℚ) • q • t := by
    rw [eq_of_matrix_lem_299, hu, smul_smul, smul_smul, ← q.mul_den_eq_num]
    push_cast
    ring_nf
  have aux_sym_5417 : Real.log |(q : ℝ)| = Real.log |(q.num : ℝ)| - Real.log |((q.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (by simpa using hn) (by simp), Int.cast_natCast]
  rw [d.log_eq_of_matrix_lem_3 hS (mul_ne_zero ha hd) hu', d.log_eq_of_matrix_lem_3 hS ha hu, aux_eq_lem_12039 d hS hn,
    AuxStruct26.Sub.eq_of_matrix_lem_555 hq.isUnit, aux_lem_24248 (Int.cast_ne_zero.2 ha) hu, aux_sym_5417, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using ha) (by simp)]
  ring
theorem matrix_eq_zero_lem_4 [DecidableEq ι] (hS : A.AuxNs457 S) : d.matrixLogDef_4 S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← matrix_eq_lem_6, d.eq_of_matrix_lem_790 hS, eq_of_matrix_lem_818 d (one_mul 1), aux_sym_279.aux_sym_4418, matrix_eq_lem_6, AuxStruct26.Sub.aux_lem_78, sub_self]
theorem eq_zero_of_matrix_lem_27 (hS : A.AuxNs457 S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.matrixLogDef_4 S t = 0 := by
  obtain ⟨q, u, hq, hu⟩ := aux_lem_29426 t
  rw [d.log_eq_of_matrix_lem_3 hS hq hu, eq_zero_of_matrix_lem_6 d ((aux_lem_24248 (Int.cast_ne_zero.2 hq) hu S).trans h), h, aux_sym_3844.aux_eq_zero_lem_1398, zero_mul,
    sub_zero]
theorem eq_of_matrix_lem_690 (hS : A.AuxNs457 S) {t t' : Matrix κ ι ℚ} (h : S ≤ AuxStruct26.Sub.aux_sym_254 (t - t') ⊥) :
    d.matrixLogDef_4 S t = d.matrixLogDef_4 S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := matrix_ne_zero_lem_2 t t'
  have h' : S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ u - aux_sym_9362 ℚ u') ⊥ := by
    rwa [hu, hu', ← smul_sub, AuxStruct26.Sub.eq_of_matrix_lem_911 (Int.cast_ne_zero.2 hq).isUnit]
  rw [d.log_eq_of_matrix_lem_3 hS hq hu, d.log_eq_of_matrix_lem_3 hS hq hu', aux_eq_lem_13753 d h', aux_eq_lem_31 h]
theorem matrix_eq_lem_246 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.matrixLogDef_4 (aux_decl_764 S S') (Matrix.fromBlocks t 0 0 t') = d.matrixLogDef_4 S t + d.matrixLogDef_4 S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := matrix_ne_zero_lem_2 t t'
  have h : aux_sym_9362 ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [eq_of_matrix_lem_925, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.log_eq_of_matrix_lem_3 (aux_lem_33532 hS hS') hq h, d.log_eq_of_matrix_lem_3 hS hq hu, d.log_eq_of_matrix_lem_3 hS' hq hu', eq_of_matrix_lem_28 d hS hS',
    AuxStruct26.Sub.matrix_eq_lem_95, aux_sym_3844.aux_eq_lem_431]
  ring
theorem eq_of_matrix_lem_158 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.AuxNs457 S)
    (t : Matrix κ ι ℚ) : d.matrixLogDef_4 (aux_decl_290 e S) (t.submatrix f.symm e.symm) = d.matrixLogDef_4 S t := by
  obtain ⟨q, u, hq, hu⟩ := aux_lem_29426 t
  have h : aux_sym_9362 ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm :=
    congrArg (Matrix.submatrix · f.symm e.symm) hu
  rw [d.log_eq_of_matrix_lem_3 (of_matrix_lem_316 _ hS) hq h, d.log_eq_of_matrix_lem_3 hS hq hu, eq_of_matrix_lem_847 d e f hS, eq_of_matrix_lem_389, aux_eq_lem_8528]
theorem eq_of_matrix_lem_574 (g : aux_sym_4202 aux_sym_247) (hS : A.AuxNs457 S) (t : Matrix κ ι ℚ) :
    d.matrixLogDef_4 ((A.act.hom g).app ι S) t = d.matrixLogDef_4 S t := by
  rw [matrixLogDef_4, matrixLogDef_4, eq_of_matrix_lem_618 d g hS, ← (A.act.hom g).aux_sym_2216, A.fld_1840]
theorem det_log_eq_of_matrix_lem_3 [DecidableEq κ] (hS : A.AuxNs457 S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.matrixLogDef_4 S (p * t) = d.matrixLogDef_4 S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, aux_sym_6589⟩ := matrix_ne_zero_lem_2 t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : aux_sym_9362 ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [eq_of_matrix_lem_2, hu, aux_sym_6589, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have aux_sym_6395 : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← aux_sym_9362, aux_sym_6589, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (aux_sym_6395 ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) aux_sym_6395
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← AuxStruct26.Sub.aux_eq_lem_195, ht]
    exact AuxStruct26.Sub.eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.log_eq_of_matrix_lem_3 hS (mul_ne_zero hq hq) h, d.log_eq_of_matrix_lem_3 hS hq hu,
    det_log_eq_of_matrix_lem_2 d hS ((aux_lem_24248 (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, aux_sym_3844.aux_eq_lem_930, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
theorem eq_of_matrix_lem_872 (hS : A.AuxNs457 S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.matrixLogDef_4 S (s * t) + d.matrixLogDef_4 (S ⊓ AuxStruct26.Sub.aux_sym_254 (s * t) ⊥) t = d.matrixLogDef_4 S t + d.matrixLogDef_4 (S.map t : A.M.Sub κ) s := by
  obtain ⟨q, u, v, hq, hu, aux_sym_6589⟩ := matrix_ne_zero_lem_2 t s
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : aux_sym_9362 ℚ (v * u) = ((q * q : ℤ) : ℚ) • (s * t) := by
    rw [eq_of_matrix_lem_2, hu, aux_sym_6589, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hmul := eq_of_matrix_lem_767 d hS v u
  rw [aux_lem_578 (Int.cast_ne_zero.2 (mul_ne_zero hq hq)) h, aux_lem_24248 hq' hu] at hmul
  have hlg := aux_sym_3844.eq_of_matrix_lem_354 s (S.map t : A.M.Sub κ)
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_378, AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.aux_eq_lem_195] at hlg
  rw [d.log_eq_of_matrix_lem_3 hS (mul_ne_zero hq hq) h, d.log_eq_of_matrix_lem_3 hS hq hu, d.log_eq_of_matrix_lem_3 (of_matrix_lem_316 t hS) hq aux_sym_6589,
    d.log_eq_of_matrix_lem_3 (aux_lem_2807 hS (of_matrix_lem_107 _ aux_sym_9692)) hq hu, AuxStruct26.Sub.aux_eq_lem_195, hlg, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using hq) (by simpa using hq)]
  linarith
theorem matrix_eq_lem_133 [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.matrixLogDef_4 (aux_decl_764 S S') (Matrix.fromCols t t') = d.matrixLogDef_4 S t -
      d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := matrix_ne_zero_lem_2 t t'
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hX := aux_lem_33532 hS hS'
  have hcols : aux_sym_9362 ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [eq_of_matrix_lem_423, hu, hu']
    ext k (i | i) <;> rfl
  rw [d.log_eq_of_matrix_lem_3 hX hq hcols, d.log_eq_of_matrix_lem_3 hS hq hu, matrix_eq_lem_243 d hS hS' (by rwa [aux_lem_24248 hq' hu, aux_lem_24248 hq' hu']),
    aux_lem_578 hq' hcols, AuxStruct26.Sub.matrix_eq_lem_72, sup_eq_left.2 h, ← matrix_eq_zero_lem, ← matrix_eq_lem_6, ← eq_of_matrix_lem_423,
    d.eq_of_matrix_lem_790 (aux_lem_2807 hX (of_matrix_lem_107 _ aux_sym_9692))]
  ring

theorem log_card_le_of_matrix_lem_17 (hS : A.AuxNs457 S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : matrixDef_16 t N) :
    d.matrixLogDef_4 S t ≤ aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t) * Real.log N + 2 * aux_sym_9945 (Fintype.card ι + Fintype.card κ) := by
  obtain ⟨q, u, hq, hu⟩ := aux_lem_29426 t
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have entry : ∀ k i, (u k i).natAbs ≤ aux_sym_109 u := fun k i =>
    Finset.le_sup (f := fun p : κ × ι => (u p.1 p.2).natAbs) (Finset.mem_univ (k, i))
  by_cases h₀ : aux_sym_109 u = 0
  · have h_step_22970 : u = 0 := by
      ext k i
      exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h₀ ▸ entry k i))
    have hbot : (S.map t : A.M.Sub κ) = ⊥ := by
      rw [← aux_lem_24248 hq' hu, h_step_22970, aux_sym_279.aux_sym_4418, matrix_eq_zero_lem, AuxStruct26.Sub.matrix_eq_lem_244]
    rw [d.eq_zero_of_matrix_lem_27 hS hbot, hbot, aux_sym_3844.aux_eq_zero_lem_1398, zero_mul, zero_add]
    exact mul_nonneg two_pos.le (aux_le_lem_949 _)
  have h_step_27044 : 0 < |(q : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have norm : (aux_sym_109 u : ℝ) ≤ |(q : ℝ)| * N := by
    rw [← Nat.le_floor_iff (by positivity)]
    refine Finset.sup_le fun p _ => Nat.le_floor ?_
    have e : (u p.1 p.2 : ℝ) = q * t p.1 p.2 := by exact_mod_cast congrFun (congrFun hu p.1) p.2
    rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul]
    exact mul_le_mul_of_nonneg_left (ht _ _) h_step_27044.le
  have aux_sym_5417 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) norm
  rw [Real.log_mul h_step_27044.ne' hN.ne'] at aux_sym_5417
  have hK := aux_le_lem_2273 d hS h₀ entry
  rw [aux_lem_24248 hq' hu] at hK
  have := mul_le_mul_of_nonneg_left aux_sym_5417 (aux_sym_3844.aux_le_lem_9167 (M := A.M) (S.map t))
  rw [d.log_eq_of_matrix_lem_3 hS hq hu]
  linarith
theorem aux_lem_171 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  simp only [matrix_eq_lem_88]
  exact AuxNs5324.aux_lem_171 d hS hS'
private theorem log_card_le_of_matrix_lem_12 [DecidableEq ι] (hS : A.AuxNs457 S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : matrixDef_16 t (|(c : ℝ)| ^ e)) :
    aux_sym_3844.aux_sym_6360 S * Real.log |(c : ℝ)| - 2 * aux_sym_9945 (Fintype.card κ + Fintype.card ι) ≤ d.matrixLogDef_4 S l := by
  have hu : IsUnit (c ^ (e + 1)) := (pow_ne_zero _ hc).isUnit
  have hmul := d.eq_of_matrix_lem_872 hS t l
  rw [h, AuxStruct26.Sub.eq_of_matrix_lem_911 hu, AuxStruct26.Sub.aux_lem_27450, inf_bot_eq, d.eq_zero_of_matrix_lem_27 aux_sym_9692 (AuxStruct26.Sub.eq_of_matrix_lem_14 l),
    d.log_eq_of_matrix_lem_2 hS _ (pow_ne_zero _ hc), d.matrix_eq_zero_lem_4 hS, AuxStruct26.Sub.aux_lem_78, Rat.cast_pow, abs_pow, Real.log_pow] at hmul
  have hK := d.log_card_le_of_matrix_lem_17 (of_matrix_lem_316 l hS) (pow_pos (abs_pos.2 (Rat.cast_ne_zero.2 hc)) e) ht
  rw [AuxStruct26.Sub.aux_eq_lem_195, h, AuxStruct26.Sub.eq_of_matrix_lem_555 hu, AuxStruct26.Sub.aux_lem_78, Real.log_pow] at hK
  push_cast at hmul
  linarith
private theorem aux_le_lem_10558 {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  gcongr
theorem aux_le_lem_62 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.AuxNs457 S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    aux_sym_3844.aux_sym_6360 S * ht p - 2 * aux_sym_9945 (2 * e + 1) ≤ d.matrixLogDef_4 S (aux_sym_10033.auxDef_4167 (p.2 : ℚ) (-p.1) e) := by
  rcases e with _ | e
  · rw [AuxStruct26.Sub.aux_eq_lem_13290 S ⊥, d.eq_zero_of_matrix_lem_27 aux_sym_9692 (AuxStruct26.Sub.eq_of_matrix_lem_14 _), aux_sym_3844.aux_eq_zero_lem_1398, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg two_pos.le (aux_le_lem_949 _))
  have card : Fintype.card (Fin (e + 1 + 1)) + Fintype.card (Fin (e + 1)) = 2 * (e + 1) + 1 := by
    simp only [Fintype.card_fin]
    omega
  have abs : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |((n : ℚ) : ℝ)| := fun n => by simp
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have h₂ : p.2 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ (by omega)) fun h₁ => h₁ h₀
    have hle : |(-p.1 : ℚ)| ≤ |(p.2 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_right h, abs, ← card]
    refine log_card_le_of_matrix_lem_12 d hS (Int.cast_ne_zero.2 h₂) (aux_sym_10033.aux_eq_lem_16648 _ _ _) fun j m => ?_
    rw [aux_sym_10033.matrixDef_155]
    split_ifs with hjm
    · exact aux_le_lem_10558 hle (by omega)
    · simp
  · have h₁ : p.1 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ h₀) fun h₂ => h₂ (by omega)
    have hle : |(p.2 : ℚ)| ≤ |(-p.1 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_left h, abs, ← card, ← abs_neg, ← Rat.cast_neg]
    refine log_card_le_of_matrix_lem_12 d hS (neg_ne_zero.2 (Int.cast_ne_zero.2 h₁)) (aux_sym_10033.aux_eq_lem_429 _ _ _) fun j m => ?_
    rw [aux_sym_10033.matrixDef_174]
    split_ifs with hjm
    · exact aux_le_lem_10558 hle (by omega)
    · simp

end AuxNs273
end aux_sym_4249
