module
public import Proofs.Measure.MeasureGaloisNumberField358
public import Proofs.Measure.MeasureGaloisNumberFieldLe370
public import Proofs.Galois.GaloisNumberFieldMatrix30
public import Proofs.Galois.GaloisNumberFieldEnnrealEq2
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Polynomial.PolyMatrixFinset17
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Polynomial.PolyMatrixDetEq25
public import Proofs.Polynomial.PolySubmoduleFinsetLe2
public import Proofs.Measure.MeasureIntegralMatrix9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161.AuxNs3653.AuxNs3297
open aux_sym_4249

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

namespace GaloisNumberFieldNs51

theorem aux_lem_24405 {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ) : h.W.AuxNs457 (E.aux_decl_973 e) := by
  unfold aux_sym_10033.AuxStruct29.aux_decl_973
  exact aux_sym_10033.AuxNs2650.i_inf_lem_4 fun v =>
    AuxStruct26.AuxNs457.map _ (aux_sym_10033.AuxNs4932.aux_lem_25029 fun _ => (E.fin v).2 _)

theorem matrix_lem_61 {ι κ : Type} (t : Matrix κ ι ℤ) {N : ℝ} (hN : 0 ≤ N) (ht : matrixDef_16 (aux_sym_9362 ℚ t) N) :
    matrixDef_16 (aux_decl_305 h.b (toF (toAuxStruct4 t : Matrix κ ι (𝓞 L)) : Matrix κ ι L)) N := by
  intro p q
  have e1 : (toF (toAuxStruct4 t : Matrix κ ι (𝓞 L)) : Matrix κ ι L) p.1 q.1 = ((t p.1 q.1 : ℤ) : L) := by
    simp [toF, toAuxStruct4]
  simp only [aux_decl_305, e1]
  rw [← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs
  · simpa using ht p.1 q.1
  · simpa using hN

theorem matrix_log_le_lem_3 {k : ℕ} (E : h.AuxNs4061 k) (e e' : ℕ) :
    h.A.aux_sym_358 (aux_decl_305 h.ω (toAuxStruct4 (AuxNs2280.aux_sym_595 e e') : Matrix _ _ (𝓞 L)))
        (h.e _ (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e' - e + 1) => E.aux_decl_973 e)) / Fintype.card h.D ≤
      ((e' - e + 1 : ℕ) : ℝ) * -h.auxDef_6549 (E.aux_decl_973 e) +
        (2 * aux_sym_9945 (e * (e' - e + 1) + e') +
          2 * (((e * (e' - e + 1) : ℕ) : ℝ) + (e' : ℝ)) * Real.log (Fintype.card h.D)) := by
  have hG := aux_lem_24405 h E e
  have hS : h.W.AuxNs457 (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e' - e + 1) => E.aux_decl_973 e) := aux_lem_31152 h _ fun _ => hG
  have hN := matrix_lem_61 h (AuxNs2280.aux_sym_595 e e') zero_le_one (AuxNs2280.aux_lem_20370 e e')
  have aux_sym_6589 := h.toExt.log_card_le_of_matrix_lem_2 _ hS (toAuxStruct4 (AuxNs2280.aux_sym_595 e e') : Matrix _ _ (𝓞 L)) one_pos hN
  have hk := h.toExt.aux_le_lem_6387 _ (AuxStruct26.AuxNs457.inf hS (AuxStruct26.AuxNs457.comap
    (toF (toAuxStruct4 (AuxNs2280.aux_sym_595 e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) (AuxStruct26.AuxNs457.bot _)))
  have hi := h.toExt.aux_le_lem_6387 _ (AuxStruct26.AuxNs457.map
    (toF (toAuxStruct4 (AuxNs2280.aux_sym_595 e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) hS)
  have hpi := sum_eq_lem_673 h (fun _ : Fin (e' - e + 1) => E.aux_decl_973 e) fun _ => hG
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_prod, Fintype.card_fin] at aux_sym_6589
  rw [hpi] at aux_sym_6589
  linarith

theorem log_le_lem_637 {m : ℕ} {n H : ℝ} (hm1 : 1 ≤ (m : ℝ)) (hm : (m : ℝ) ≤ 4 * n ^ 2) (hn : 1 ≤ n) (hH : 1 ≤ H) :
    aux_sym_9945 m ≤ 3 * (m : ℝ) * Real.log (2 * H * n) := by
  unfold aux_sym_9945
  have h_step_15217 : 0 < 2 * (m : ℝ) := by linarith
  have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h_step_38948 : n ≤ H * n := by nlinarith
  have h_step_48061 : n ^ 3 ≤ (H * n) ^ 3 := pow_le_pow_left₀ (by linarith) h_step_38948 3
  have hb : 2 * (m : ℝ) ≤ (2 * H * n) ^ 3 := by
    have : (2 * H * n) ^ 3 = 8 * (H * n) ^ 3 := by ring
    rw [this]; nlinarith
  have hl := Real.log_le_log h_step_15217 hb
  rw [Real.log_pow] at hl
  push_cast at hl
  have hm0 : (0 : ℝ) ≤ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hm0]

theorem aux_le_lem_4106 {x e ld S aux_sym_5128 m h_step_30384 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (aux_sym_5187 : e ≤ 2 * x) (h_step_42921 : 0 ≤ ld)
    (hS : 0 ≤ S) (h_step_48459 : 1 / 2 ≤ aux_sym_5128) (hm : m = e * (2 * x + 1) + (e + 2 * x)) (aux_sym_6613 : h_step_30384 ≤ 3 * m * aux_sym_5128) :
    2 * h_step_30384 + 2 * m * ld ≤ (24 + 16 * ld) * (x + 1) * (S + (x + 1) ^ 2 * aux_sym_5128) := by
  set n := x + 1 with hn
  have hn1 : 1 ≤ n := by linarith
  have h_step_12318 : m ≤ 4 * n ^ 2 := by rw [hm]; nlinarith
  have hm0 : 0 ≤ m := by rw [hm]; nlinarith
  have h_step_425 : 0 ≤ aux_sym_5128 := by linarith
  have h1 : 2 * h_step_30384 ≤ 24 * n ^ 2 * aux_sym_5128 := by nlinarith [mul_le_mul_of_nonneg_right h_step_12318 h_step_425]
  have h2 : 2 * m * ld ≤ 8 * n ^ 2 * ld := by nlinarith [mul_le_mul_of_nonneg_right h_step_12318 h_step_42921]
  have h_step_15836 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : 24 * n ^ 2 * aux_sym_5128 ≤ 24 * n ^ 3 * aux_sym_5128 := by nlinarith [mul_le_mul_of_nonneg_right h_step_15836 h_step_425]
  have h4 : 8 * n ^ 2 * ld ≤ 16 * ld * n ^ 3 * aux_sym_5128 := by
    have a : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right h_step_15836 h_step_42921
    have b : 0 ≤ n ^ 3 * ld := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_step_48459 b]
  have h5 : (24 + 16 * ld) * n ^ 3 * aux_sym_5128 ≤ (24 + 16 * ld) * n * (S + n ^ 2 * aux_sym_5128) := by
    have c0 : 0 ≤ (24 + 16 * ld) * n := by positivity
    have : (24 + 16 * ld) * n * (S + n ^ 2 * aux_sym_5128) = (24 + 16 * ld) * n * S + (24 + 16 * ld) * n ^ 3 * aux_sym_5128 := by
      ring
    rw [this]
    nlinarith [mul_nonneg c0 hS]
  nlinarith

end GaloisNumberFieldNs51

open GaloisNumberFieldNs51 in
theorem matrix_card_le_lem_5 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.aux_sym_5734 →
    h.A.aux_sym_358 (aux_decl_305 h.ω (toAuxStruct4 (AuxNs2280.aux_sym_595 e (e + 2 * E.aux_sym_5734)) : Matrix _ _ (𝓞 L)))
        (h.e _ (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e + 2 * E.aux_sym_5734 - e + 1) => E.aux_decl_973 e)) / Fintype.card h.D ≤
      logSumDef_30 h c E 1 := by
  obtain ⟨c0, hc0, hg⟩ := aux_le_lem_8396 h
  have h_step_42921 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨2 * max 1 c0 + (24 + 16 * Real.log (Fintype.card h.D)), by positivity,
    fun {k} E e he1 aux_sym_5187 => ?_⟩
  have h_step_20283 := matrix_log_le_lem_3 h E e (e + 2 * E.aux_sym_5734)
  have hc : e + 2 * E.aux_sym_5734 - e + 1 = 2 * E.aux_sym_5734 + 1 := by omega
  have aux_sym_5952 : ((e + 2 * E.aux_sym_5734 - e + 1 : ℕ) : ℝ) = 2 * (E.aux_sym_5734 : ℝ) + 1 := by rw [hc]; push_cast; ring
  have hK : (((e * (e + 2 * E.aux_sym_5734 - e + 1) : ℕ) : ℝ) + ((e + 2 * E.aux_sym_5734 : ℕ) : ℝ)) =
      (e : ℝ) * (2 * E.aux_sym_5734 + 1) + ((e : ℝ) + 2 * E.aux_sym_5734) := by rw [hc]; push_cast; ring
  have hM : ((e * (e + 2 * E.aux_sym_5734 - e + 1) + (e + 2 * E.aux_sym_5734) : ℕ) : ℝ) =
      (e : ℝ) * (2 * E.aux_sym_5734 + 1) + ((e : ℝ) + 2 * E.aux_sym_5734) := by rw [← hK]; push_cast; ring
  rw [aux_sym_5952, hK] at h_step_20283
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
  have hm1 : (1 : ℝ) ≤ ((e * (e + 2 * E.aux_sym_5734 - e + 1) + (e + 2 * E.aux_sym_5734) : ℕ) : ℝ) := by
    rw [hM]; nlinarith
  have h_step_12318 : ((e * (e + 2 * E.aux_sym_5734 - e + 1) + (e + 2 * E.aux_sym_5734) : ℕ) : ℝ) ≤ 4 * ((E.aux_sym_5734 : ℝ) + 1) ^ 2 := by
    rw [hM]; nlinarith
  have aux_sym_6613 := log_le_lem_637 hm1 h_step_12318 (by linarith) hH
  rw [hM] at aux_sym_6613
  have h_step_33369 := aux_le_lem_4106 hx h_step_38886 h_step_48250 h_step_42921 (sum_le_lem_132 h E) h_step_48459 rfl aux_sym_6613
  have aux_sym_2022 := hg E e he1 aux_sym_5187
  have hcop := aux_le_lem_6570 h (c := c0) E (Hp := 1) le_rfl
  have h_step_35628 : (0 : ℝ) ≤ 2 * (E.aux_sym_5734 : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left aux_sym_2022 h_step_35628
  rw [← aux_eq_lem_7990]
  have hb : logSumDef_30 h (24 + 16 * Real.log (Fintype.card h.D)) E 1 =
      (24 + 16 * Real.log (Fintype.card h.D)) * ((E.aux_sym_5734 : ℝ) + 1) *
        (∑ v, h.aux_decl_136 (E.z v) + ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1))) := by
    unfold logSumDef_30; simp
  rw [hb]
  linarith

end aux_sym_9833.Field.AuxNs4978.AuxNs1161.AuxNs3653.AuxNs3297
