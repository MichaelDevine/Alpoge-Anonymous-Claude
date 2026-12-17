module
public import Proofs.Measure.MeasureGaloisNumberField358
public import Proofs.Galois.GaloisNumberFieldEnnrealEq2
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Polynomial.PolyMatrixDetEq25
public import Proofs.Polynomial.PolySubmoduleFinsetLe2
public import Proofs.Measure.MeasureIntegralMatrix9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

namespace MeasureGaloisNs2

theorem aux_lem_26930 {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ) : h.W.AuxNs457 (E.aux_decl_973 e) := by
  unfold aux_sym_10033.AuxStruct29.aux_decl_973
  exact aux_sym_10033.AuxNs2650.i_inf_lem_4 fun v =>
    AuxStruct26.AuxNs457.map _ (aux_sym_10033.AuxNs4932.aux_lem_25029 fun _ => (E.fin v).2 _)

theorem aux_le_lem_8962 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : h.A.M.Sub κ) :
    0 ≤ h.A.aux_sym_358 t S := by
  unfold aux_sym_279.aux_sym_358 aux_sym_279.aux_sym_9836
  exact tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

omit [NumberField L] [IsGalois ℚ L] in
theorem poly_matrix_lem_5 (i e e' : ℕ) :
    (toF (aux_sym_10033.polyMatrixCoeffDef_3 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L) =
      aux_sym_10033.polyMatrixCoeffDef_3 ((Polynomial.X : Polynomial L) ^ i) e e' := by
  rw [toF, aux_sym_10033.eq_of_poly_ring_hom_lem_10]
  simp

theorem poly_matrix_lem_4 (i e e' : ℕ) :
    matrixDef_16 (aux_decl_305 h.b (toF (aux_sym_10033.polyMatrixCoeffDef_3 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L)) 1 := by
  rw [poly_matrix_lem_5]
  intro p q
  simp only [aux_decl_305, aux_sym_10033.polyMatrixCoeffDef_3, ← pow_add, Polynomial.coeff_X_pow]
  split_ifs
  · rw [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp

theorem aux_le_lem_5607 {k : ℕ} (E : h.AuxNs4061 k) (e e' i : ℕ) :
    h.W.AuxNs457 ((E.aux_decl_973 e).map (aux_sym_10033.polyMatrixCoeffDef_3 ((Polynomial.X : Polynomial L) ^ i) e e')) ∧
      -h.auxDef_6549 ((E.aux_decl_973 e).map (aux_sym_10033.polyMatrixCoeffDef_3 ((Polynomial.X : Polynomial L) ^ i) e e')) ≤
        -h.auxDef_6549 (E.aux_decl_973 e) + (2 * aux_sym_9945 (e + e') + 2 * ((e : ℝ) + e') * Real.log (Fintype.card h.D)) := by
  have hG := aux_lem_26930 h E e
  refine ⟨AuxStruct26.AuxNs457.map _ hG, ?_⟩
  have aux_sym_6589 := h.toExt.log_card_le_of_matrix_lem_2 (E.aux_decl_973 e) hG (aux_sym_10033.polyMatrixCoeffDef_3 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') one_pos
    (poly_matrix_lem_4 h i e e')
  rw [poly_matrix_lem_5] at aux_sym_6589
  have hk := h.toExt.aux_le_lem_6387
    (E.aux_decl_973 e ⊓ (⊥ : h.W.M.Sub (Fin e')).aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 ((Polynomial.X : Polynomial L) ^ i) e e'))
    (AuxStruct26.AuxNs457.inf hG (AuxStruct26.AuxNs457.comap _ (AuxStruct26.AuxNs457.bot _)))
  have ht : 0 ≤ h.A.aux_sym_358 (aux_decl_305 h.ω (aux_sym_10033.polyMatrixCoeffDef_3 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e'))
      (h.e (Fin e) (E.aux_decl_973 e)) / Fintype.card h.D :=
    div_nonneg (aux_le_lem_8962 h _ _) (Nat.cast_nonneg _)
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_fin] at aux_sym_6589
  linarith

theorem aux_lem_171 {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] (T : ι → h.W.M.Sub κ)
    (hT : ∀ i, h.W.AuxNs457 (T i)) {B : ℝ} (hB : ∀ i, -h.auxDef_6549 (T i) ≤ B) (s : Finset ι) :
    h.W.AuxNs457 (s.sup T) ∧ -h.auxDef_6549 (s.sup T) ≤ s.card * (B + 4 * Fintype.card κ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨AuxStruct26.AuxNs457.bot _, by rw [h.toExt.aux_eq_zero_lem_1971]; simp⟩
  | insert a s ha ih =>
    obtain ⟨hw, hd⟩ := ih
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    refine ⟨AuxStruct26.AuxNs457.sup (hT a) hw, ?_⟩
    have h1 := h.card_sum_le_of_finset_lem (T a) (s.sup T) (hT a) hw ∅
    have h2 := h.toExt.aux_le_lem_6387 _ (AuxStruct26.AuxNs457.inf (hT a) hw)
    have h3 := hB a
    simp only [Finset.sum_empty, add_zero] at h1
    push_cast
    linarith

theorem aux_le_lem_5963 (m : ℕ) : aux_sym_9945 m ≤ 2 * (m : ℝ) ^ 2 := by
  unfold aux_sym_9945
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hl : Real.log (2 * m) ≤ 2 * m := Real.log_le_self (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hl hm]

theorem aux_le_lem_7763 {x e ld S aux_sym_5128 G J h_step_30384 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (aux_sym_5187 : e ≤ 2 * x) (h_step_42921 : 0 ≤ ld)
    (hS : 0 ≤ S) (h_step_48459 : 1 / 2 ≤ aux_sym_5128) (aux_sym_6613 : h_step_30384 ≤ 2 * (e + (e + 2 * x)) ^ 2)
    (key : J ≤ (2 * x + 1) * (G + (2 * h_step_30384 + 2 * (e + (e + 2 * x)) * ld) + 4 * (e + 2 * x))) :
    J ≤ (2 * x + 1) * G + (640 + 48 * ld) * (x + 1) * (S + (x + 1) ^ 2 * aux_sym_5128) := by
  set n := x + 1 with hn
  set m := e + (e + 2 * x) with hm
  have hn1 : 1 ≤ n := by linarith
  have hm0 : 0 ≤ m := by linarith
  have h_step_46769 : m ≤ 6 * n := by linarith
  have h_step_54542 : m ^ 2 ≤ 36 * n ^ 2 := by nlinarith
  have h_step_310 : m * ld ≤ 6 * n * ld := mul_le_mul_of_nonneg_right h_step_46769 h_step_42921
  have hA : 2 * h_step_30384 + 2 * m * ld + 4 * (e + 2 * x) ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by nlinarith
  have h_step_6070 : 0 ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by positivity
  have h_step_53569 : 0 ≤ 2 * x + 1 := by linarith
  have hB1 : (2 * x + 1) * (2 * h_step_30384 + 2 * m * ld + 4 * (e + 2 * x)) ≤
      (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_left hA h_step_53569
  have aux_sym_4104 : (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤
      (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_right (by linarith) h_step_6070
  have h_step_15836 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h_step_49674 : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right h_step_15836 h_step_42921
  have aux_sym_8842 : (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤ (320 + 24 * ld) * n ^ 3 := by nlinarith
  have hc0 : 0 ≤ (640 + 48 * ld) * n := by positivity
  have hR1 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) ≤ (640 + 48 * ld) * n * (S + n ^ 2 * aux_sym_5128) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have : n ^ 2 * (1 / 2) ≤ n ^ 2 * aux_sym_5128 := mul_le_mul_of_nonneg_left h_step_48459 (by positivity)
    linarith
  have h_step_2433 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) = (320 + 24 * ld) * n ^ 3 := by ring
  have aux_sym_4200 : (2 * x + 1) * (G + (2 * h_step_30384 + 2 * m * ld) + 4 * (e + 2 * x)) =
      (2 * x + 1) * G + (2 * x + 1) * (2 * h_step_30384 + 2 * m * ld + 4 * (e + 2 * x)) := by ring
  linarith

end MeasureGaloisNs2

open MeasureGaloisNs2 in
theorem aux_le_lem_3322 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.aux_sym_5734 →
    -h.auxDef_6549 (E.aux_decl_813 e (e + 2 * E.aux_sym_5734)) ≤ (2 * (E.aux_sym_5734 : ℝ) + 1) * -h.auxDef_6549 (E.aux_decl_973 e) + logSumDef_30 h c E 1 := by
  have h_step_42921 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨640 + 48 * Real.log (Fintype.card h.D), by positivity, fun {k} E e he1 aux_sym_5187 => ?_⟩
  have aux_sym_5952 : E.aux_decl_813 e (e + 2 * E.aux_sym_5734) = Finset.univ.sup (fun i : Fin (e + 2 * E.aux_sym_5734 - e + 1) =>
      (E.aux_decl_973 e).map (aux_sym_10033.polyMatrixCoeffDef_3 ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.aux_sym_5734))) := by
    rw [Finset.sup_univ_eq_iSup]; rfl
  have key := (aux_lem_171 h (fun i : Fin (e + 2 * E.aux_sym_5734 - e + 1) =>
      (E.aux_decl_973 e).map (aux_sym_10033.polyMatrixCoeffDef_3 ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.aux_sym_5734)))
    (fun i => (aux_le_lem_5607 h E e _ i).1) (fun i => (aux_le_lem_5607 h E e _ i).2) Finset.univ).2
  rw [← aux_sym_5952] at key
  have hc : e + 2 * E.aux_sym_5734 - e + 1 = 2 * E.aux_sym_5734 + 1 := by omega
  simp only [Finset.card_univ, Fintype.card_fin, hc] at key
  push_cast at key
  have hR : 1 ≤ E.aux_sym_5734 := by omega
  have hx : (1 : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast hR
  have h_step_38886 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have h_step_48250 : (e : ℝ) ≤ 2 * E.aux_sym_5734 := by exact_mod_cast aux_sym_5187
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.aux_sym_5734 : ℝ) + 1) := by nlinarith
  have h_step_48459 : 1 / 2 ≤ Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have aux_sym_6613 := aux_le_lem_5963 (e + (e + 2 * E.aux_sym_5734))
  push_cast at aux_sym_6613
  unfold logSumDef_30
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  exact aux_le_lem_7763 hx h_step_38886 h_step_48250 h_step_42921 (sum_le_lem_132 h E) h_step_48459 aux_sym_6613 key

end aux_sym_9833.Field.AuxNs4978.AuxNs1161
