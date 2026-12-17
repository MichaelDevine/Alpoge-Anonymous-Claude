module
public import Proofs.Measure.MeasureGaloisNumberField358
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Galois.GaloisNumberFieldMatrixEq16
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Polynomial.PolyMatrixDetEq25
public import Proofs.Polynomial.PolySubmoduleFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161
open aux_sym_4249 aux_sym_10020 AuxNs355

namespace MeasureGaloisNs167

variable {L : Type} [Field L] [NumberField L]

theorem aux_eq_zero_lem_1931 : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem number_field_coeff_le_lem_2 (p : (𝓞 L)[X]) (a b : 𝓞 L) {B H : ℝ}
    (hB : ∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((p * (C a * X + C b)).coeff i : 𝓞 L) : L) ≤ 2 * H * B := by
  have hB0 : 0 ≤ B := le_trans (NumberField.house_nonneg _) (hB 0)
  have h_step_8519 : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have hsplit : p * (C a * X + C b) = C a * (p * X) + C b * p := by ring
  rw [hsplit, coeff_add, coeff_C_mul, coeff_C_mul]
  have aux_sym_6233 : NumberField.house (((b * p.coeff i : 𝓞 L)) : L) ≤ H * B := by
    push_cast
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul hb (hB i) (NumberField.house_nonneg _) h_step_8519)
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, mul_zero, zero_add]
    nlinarith
  | succ n =>
    rw [coeff_mul_X]
    have hap : NumberField.house (((a * p.coeff n : 𝓞 L)) : L) ≤ H * B := by
      push_cast
      exact (NumberField.house_mul_le _ _).trans (mul_le_mul ha (hB n) (NumberField.house_nonneg _) h_step_8519)
    have : NumberField.house (((a * p.coeff n + b * p.coeff (n + 1) : 𝓞 L)) : L) ≤
        NumberField.house (((a * p.coeff n : 𝓞 L)) : L) + NumberField.house (((b * p.coeff (n + 1) : 𝓞 L)) : L) := by
      push_cast
      exact NumberField.house_add_le _ _
    linarith

theorem number_field_coeff_le_lem_3 (a b : 𝓞 L) {H : ℝ} (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (m : ℕ) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * (C a * X + C b) ^ m).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ m * B := by
  induction m with
  | zero => intro p B hB i; simpa using hB i
  | succ m ih =>
    intro p B hB i
    rw [pow_succ, ← mul_assoc]
    have := number_field_coeff_le_lem_2 (p * (C a * X + C b) ^ m) a b (ih p hB) ha hb i
    calc _ ≤ 2 * H * ((2 * H) ^ m * B) := this
      _ = (2 * H) ^ (m + 1) * B := by ring

theorem number_field_coeff_le_of_finset_lem {ι : Type} [DecidableEq ι] (a b : ι → 𝓞 L) (m : ι → ℕ) {H : ℝ}
    (ha : ∀ v, NumberField.house ((a v : 𝓞 L) : L) ≤ H) (hb : ∀ v, NumberField.house ((b v : 𝓞 L) : L) ≤ H)
    (s : Finset ι) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v).coeff i : 𝓞 L) : L) ≤
        (2 * H) ^ (∑ v ∈ s, m v) * B := by
  induction s using Finset.induction_on with
  | empty => intro p B hB i; simpa using hB i
  | insert w s hw ih =>
    intro p B hB i
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    have aux_sym_8919 : p * ((C (a w) * X + C (b w)) ^ m w * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) =
        (p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) * (C (a w) * X + C (b w)) ^ m w := by ring
    rw [aux_sym_8919]
    have := number_field_coeff_le_lem_3 (a w) (b w) (ha w) (hb w) (m w) _ (ih p hB) i
    calc _ ≤ (2 * H) ^ m w * ((2 * H) ^ (∑ v ∈ s, m v) * B) := this
      _ = (2 * H) ^ (m w + ∑ v ∈ s, m v) * B := by ring

def matrixProdDef_2 {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, aux_sym_10033.polyMatrixDef_9 (aux_sym_9587 v) 0 ^ (2 * R v)

theorem number_field_coeff_le_of_matrix_lem {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((matrixProdDef_2 aux_sym_9587 R).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  have h1 : ∀ j, NumberField.house ((((1 : (𝓞 L)[X]).coeff j : 𝓞 L)) : L) ≤ 1 := by
    intro j
    rw [coeff_one]
    split_ifs
    · simpa using (NumberField.house_intCast (K := L) (1 : ℤ)).le
    · simp [aux_eq_zero_lem_1931]
  have := number_field_coeff_le_of_finset_lem (fun v => aux_sym_9587 v 0 0) (fun v => aux_sym_9587 v 0 1) (fun v => 2 * R v)
    (fun v => hg v 0 0) (fun v => hg v 0 1) Finset.univ 1 h1 i
  rw [one_mul, mul_one, ← Finset.mul_sum] at this
  simpa [matrixProdDef_2, aux_sym_10033.polyMatrixDef_9] using this

theorem number_field_sum_le_of_matrix_lem {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hH : 1 ≤ H) (hg : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ H) (e e' : ℕ) (r : Fin e')
    (j : Fin e) :
    NumberField.house (((aux_sym_10033.polyMatrixCoeffDef_3 (matrixProdDef_2 aux_sym_9587 R) e e' r j : 𝓞 L)) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  simp only [aux_sym_10033.polyMatrixCoeffDef_3, coeff_mul_X_pow']
  split_ifs
  · exact number_field_coeff_le_of_matrix_lem aux_sym_9587 R hg _
  · have : (0 : ℝ) ≤ (2 * H) ^ (2 * ∑ v, R v) := by positivity
    simpa [aux_eq_zero_lem_1931] using this

end MeasureGaloisNs167

namespace MeasureGaloisNs167

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_24405 {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ) : h.W.AuxNs457 (E.aux_decl_973 e) := by
  unfold aux_sym_10033.AuxStruct29.aux_decl_973
  exact aux_sym_10033.AuxNs2650.i_inf_lem_4 fun v =>
    AuxStruct26.AuxNs457.map _ (aux_sym_10033.AuxNs4932.aux_lem_25029 fun _ => (E.fin v).2 _)

theorem aux_lem_5826 {k : ℕ} (E : h.AuxNs4061 k) (e e' : ℕ) : h.W.AuxNs457 (E.aux_decl_813 e e') := by
  unfold aux_sym_10033.AuxStruct29.aux_decl_813
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (AuxStruct26.AuxNs457.bot _) (fun _ h1 _ h2 => AuxStruct26.AuxNs457.sup h1 h2) ?_
  intro i _
  exact AuxStruct26.AuxNs457.map _ (aux_lem_24405 h E e)

theorem aux_eq_lem_7995 {k : ℕ} (E : h.AuxNs4061 k) (e e' : ℕ) :
    aux_sym_10033.polyMatrixCoeffDef_3 E.aux_sym_6066 e e' = toF (aux_sym_10033.polyMatrixCoeffDef_3 (matrixProdDef_2 E.aux_sym_9587 E.R) e e') := by
  show _ = (aux_sym_10033.polyMatrixCoeffDef_3 (matrixProdDef_2 E.aux_sym_9587 E.R) e e').map (algebraMap (𝓞 L) L)
  rw [aux_sym_10033.eq_of_poly_ring_hom_lem_10]
  congr 1
  simp only [aux_sym_10033.AuxStruct29.aux_sym_6066, matrixProdDef_2, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v]
  simp [aux_sym_10033.polyMatrixDef_9, toF, Matrix.map_apply]

end MeasureGaloisNs167

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

open MeasureGaloisNs167 in
theorem aux_le_lem_1720 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.aux_sym_5734 →
    -h.auxDef_6549 (E.aux_sym_10797 e e) ≤ -h.auxDef_6549 (E.aux_decl_813 e (e + 2 * E.aux_sym_5734)) + logSumDef_30 h c E 1 := by
  obtain ⟨aux_sym_9065, aux_sym_10160, hreg⟩ := GaloisNumberFieldNs35.number_field_matrix_le_lem_2 h
  have h_step_24416 : 0 ≤ Real.log aux_sym_9065 := Real.log_nonneg aux_sym_10160
  have h_step_54600 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨4 * Real.log aux_sym_9065 + 158 + 30 * Real.log (Fintype.card h.D), by positivity, ?_⟩
  intro k E e he1 aux_sym_5187
  have hF : E.aux_sym_10797 e e =
      (E.aux_decl_813 e (e + 2 * E.aux_sym_5734)).aux_sym_254 (toF (aux_sym_10033.polyMatrixCoeffDef_3 (matrixProdDef_2 E.aux_sym_9587 E.R) e (e + 2 * E.aux_sym_5734))) := by
    rw [← aux_eq_lem_7995 h E]
    simp only [aux_sym_10033.AuxStruct29.aux_sym_10797, min_eq_left (by omega : e ≤ 2 * E.aux_sym_5734 + 1)]
  have h_step_6656 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_step_42841 : E.aux_sym_5734 = ∑ v, E.R v := rfl
  have h_step_6378 : ∀ i j, NumberField.house
      (((aux_sym_10033.polyMatrixCoeffDef_3 (matrixProdDef_2 E.aux_sym_9587 E.R) e (e + 2 * E.aux_sym_5734)) i j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (2 * E.aux_sym_5734) := by
    intro i j
    have := number_field_sum_le_of_matrix_lem E.aux_sym_9587 E.R h_step_6656 (fun v a b => E.bound v a b) e _ i j
    rwa [← h_step_42841] at this
  have h_step_10907 : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.aux_sym_5734) := one_le_pow₀ (by linarith)
  have hN : 1 ≤ aux_sym_9065 * (2 * (E.H : ℝ)) ^ (2 * E.aux_sym_5734) := by nlinarith
  have key := h.toExt.log_card_le_of_matrix_lem_3 (E.aux_decl_813 e (e + 2 * E.aux_sym_5734)) (aux_lem_5826 h E e _)
    (aux_sym_10033.polyMatrixCoeffDef_3 (matrixProdDef_2 E.aux_sym_9587 E.R) e (e + 2 * E.aux_sym_5734)) hN (hreg _ _ h_step_6378)
  rw [← hF] at key
  simp only [Fintype.card_fin] at key
  push_cast at key
  have hM : ((e : ℝ) + 2 * (E.aux_sym_5734 : ℝ)) * Real.log (aux_sym_9065 * (2 * (E.H : ℝ)) ^ (2 * E.aux_sym_5734)) +
      3 * aux_sym_9945 (e + 2 * (e + 2 * E.aux_sym_5734)) +
      3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.aux_sym_5734 : ℝ))) * Real.log (Fintype.card h.D) ≤
      logSumDef_30 h (4 * Real.log aux_sym_9065 + 158 + 30 * Real.log (Fintype.card h.D)) E 1 := by
    have aux_sym_9176 : 0 ≤ 4 * Real.log aux_sym_9065 + 158 + 30 * Real.log (Fintype.card h.D) := by positivity
    have hR1 : (1 : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast (by omega : 1 ≤ E.aux_sym_5734)
    have h_step_38886 : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have h_step_48250 : (e : ℝ) ≤ 2 * E.aux_sym_5734 := by exact_mod_cast aux_sym_5187
    set x : ℝ := (E.aux_sym_5734 : ℝ) + 1 with hx
    set ℓ := Real.log (2 * (E.H : ℝ) * x) with hℓ
    have hx2 : 2 ≤ x := by linarith
    have h_step_55880 : 4 ≤ 2 * (E.H : ℝ) * x := by nlinarith
    have h_step_47870 : 1 ≤ ℓ := by
      have h4 : Real.log 4 ≤ ℓ := Real.log_le_log (by norm_num) h_step_55880
      have h42 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    have h_step_38482 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have h_step_32162 : Real.log (2 * (E.H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
    have h_step_33088 : Real.log (aux_sym_9065 * (2 * (E.H : ℝ)) ^ (2 * E.aux_sym_5734)) =
        Real.log aux_sym_9065 + 2 * (E.aux_sym_5734 : ℝ) * Real.log (2 * (E.H : ℝ)) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    have hn1 : (1 : ℝ) ≤ (e : ℝ) + 2 * ((e : ℝ) + 2 * E.aux_sym_5734) := by linarith
    have hn2 : (e : ℝ) + 2 * ((e : ℝ) + 2 * E.aux_sym_5734) ≤ 10 * x := by linarith
    have aux_sym_6613 : aux_sym_9945 (e + 2 * (e + 2 * E.aux_sym_5734)) ≤ 10 * x * (5 * ℓ) := by
      unfold aux_sym_9945
      push_cast
      have aux_sym_5417 : Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.aux_sym_5734))) ≤ 5 * ℓ := by
        have h_step_50816 : 5 * ℓ = Real.log ((2 * (E.H : ℝ) * x) ^ 5) := by
          rw [Real.log_pow]; push_cast; ring
        rw [h_step_50816]
        apply Real.log_le_log (by linarith)
        have h_step_20334 : (4 : ℝ) ^ 4 ≤ (2 * (E.H : ℝ) * x) ^ 4 := pow_le_pow_left₀ (by norm_num) h_step_55880 4
        have h5 : (4 : ℝ) ^ 4 * (2 * (E.H : ℝ) * x) ≤ (2 * (E.H : ℝ) * x) ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right h_step_20334 (by linarith)
        nlinarith
      have h_step_46413 : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.aux_sym_5734))) := Real.log_nonneg (by linarith)
      exact mul_le_mul hn2 aux_sym_5417 h_step_46413 (by linarith)
    have h_step_30580 : 1 ≤ x ^ 2 * ℓ := by nlinarith
    have hP1 : x ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_left h_step_30580 (by linarith : (0 : ℝ) ≤ x)
      nlinarith
    have hP2 : x ^ 2 * ℓ ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ x) (by positivity : (0 : ℝ) ≤ x ^ 2 * ℓ)
      nlinarith
    have h_step_9506 : x * ℓ ≤ x ^ 3 * ℓ := by
      have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hx1 (by positivity : (0 : ℝ) ≤ x * ℓ)
      nlinarith
    have hA : (e : ℝ) + 2 * (E.aux_sym_5734 : ℝ) ≤ 4 * x := by linarith
    have h_step_37854 : 0 ≤ (e : ℝ) + 2 * (E.aux_sym_5734 : ℝ) := by linarith
    have h_step_52454 : ((e : ℝ) + 2 * (E.aux_sym_5734 : ℝ)) * Real.log aux_sym_9065 ≤ 4 * Real.log aux_sym_9065 * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hA h_step_24416
      have := mul_le_mul_of_nonneg_left hP1 h_step_24416
      linarith
    have h_step_50598 : ((e : ℝ) + 2 * (E.aux_sym_5734 : ℝ)) * (2 * (E.aux_sym_5734 : ℝ) * Real.log (2 * (E.H : ℝ))) ≤ 8 * (x ^ 3 * ℓ) := by
      have hb : 2 * (E.aux_sym_5734 : ℝ) * Real.log (2 * (E.H : ℝ)) ≤ 2 * x * ℓ :=
        mul_le_mul (by linarith) h_step_32162 h_step_38482 (by linarith)
      have := mul_le_mul hA hb (mul_nonneg (by linarith) h_step_38482) (by linarith)
      linarith
    have aux_sym_9222 : 3 * aux_sym_9945 (e + 2 * (e + 2 * E.aux_sym_5734)) ≤ 150 * (x ^ 3 * ℓ) := by linarith
    have aux_sym_8421 : 3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.aux_sym_5734 : ℝ))) * Real.log (Fintype.card h.D) ≤
        30 * Real.log (Fintype.card h.D) * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hn2 h_step_54600
      have := mul_le_mul_of_nonneg_left hP1 h_step_54600
      linarith
    have hS := sum_le_lem_132 h E
    have h_step_27145 : logSumDef_30 h (4 * Real.log aux_sym_9065 + 158 + 30 * Real.log (Fintype.card h.D)) E 1 =
        (4 * Real.log aux_sym_9065 + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.aux_decl_136 (E.z v)) +
          (4 * Real.log aux_sym_9065 + 158 + 30 * Real.log (Fintype.card h.D)) * (x ^ 3 * ℓ) := by
      simp only [logSumDef_30, hx, hℓ, Nat.cast_one, Real.log_one]; ring
    have hCS : 0 ≤ (4 * Real.log aux_sym_9065 + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.aux_decl_136 (E.z v)) := by
      have : 0 ≤ x := by linarith
      positivity
    rw [h_step_33088, mul_add, h_step_27145]
    linarith
  linarith

end aux_sym_9833.Field.AuxNs4978.AuxNs1161
