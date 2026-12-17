module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Measure.MeasureIntegrableIntegralLe81
public import Proofs.Galois.GaloisNumberFieldMatrixEq16
public import Proofs.Galois.GaloisNumberFieldSubmodule6
public import Proofs.Galois.GaloisNumberFieldMatrixEq17
public import Proofs.Galois.GaloisNumberFieldMatrix47
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Polynomial.PolyMatrixDetEq25
public import Proofs.Polynomial.PolySubmoduleFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249
namespace GaloisNumberFieldNs64
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_26930 {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ) : h.W.AuxNs457 (E.aux_decl_973 e) := by
  unfold aux_sym_10033.AuxStruct29.aux_decl_973
  exact aux_sym_10033.AuxNs2650.i_inf_lem_4 fun v =>
    AuxStruct26.AuxNs457.map _ (aux_sym_10033.AuxNs4932.aux_lem_25029 fun _ => (E.fin v).2 _)

omit [IsGalois ℚ L] in
theorem aux_eq_lem_16241 (Q e : ℕ) :
    toF (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) e) = aux_sym_10033.aux_sym_8762 ((Q : L), (1 : L)) e := by
  ext u i
  simp [toF, aux_sym_10033.aux_sym_8762]

omit [IsGalois ℚ L] in
theorem number_field_le_lem_17 {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (u : Unit) (i : Fin (e + 1)) :
    NumberField.house (((aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (e + 1)) u i : 𝓞 L) : L) ≤ (Q : ℝ) ^ e := by
  have hi : (i : ℕ) ≤ e := Nat.lt_succ_iff.1 i.2
  have h_step_52295 : NumberField.house ((Q : L)) = Q := by
    have := NumberField.house_intCast (K := L) (Q : ℤ)
    simpa using this
  simp only [aux_sym_10033.aux_sym_8762, one_pow, mul_one]
  push_cast
  rw [NumberField.house_pow, h_step_52295]
  exact pow_le_pow_right₀ (by exact_mod_cast hQ) hi

theorem aux_eq_lem_10601 {k : ℕ} (E : h.AuxNs4061 k) {p : L × L} (hp : E.aux_sym_10349 p) (j : ℕ) :
    (E.aux_sym_347 p).step ((E.aux_sym_5734 : ℝ) - j) = (E.aux_decl_973 (j + 1)).map (aux_sym_10033.aux_sym_8762 p (j + 1)) := by
  rw [E.toAuxStruct29.aux_eq_lem_9223 hp, MeasureIntegrableNs47.aux_eq_lem_14208 h E (j := j) (a := (E.aux_sym_5734 : ℝ) - j) ⟨by linarith, le_refl _⟩]

theorem aux_eq_lem_2703 {k : ℕ} (E : h.AuxNs4061 k) {p : L × L} (hp : E.aux_sym_10349 p) (j : ℕ) :
    aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 p).step ((E.aux_sym_5734 : ℝ) - j)) = E.aux_sym_7793 (j + 1) := by
  rw [aux_eq_lem_10601 h E hp j, ← E.toAuxStruct29.aux_eq_lem_3714 (j + 1) hp, (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_5305 hp.1,
    E.toAuxStruct29.aux_eq_lem_9195]

theorem aux_eq_lem_10402 {k : ℕ} (E : h.AuxNs4061 k) (j : ℕ) :
    aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (j + 1)) = aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) + E.aux_sym_7793 (j + 1) := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_7793]

theorem aux_le_lem_6517 {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ) :
    e * E.aux_sym_7793 e - (E.toAuxStruct29.aux_sym_7152 e).aux_sym_92 ≤ aux_sym_3844.aux_sym_6360 (E.toAuxStruct29.aux_sym_10797 e e) := by
  have hm := (E.toAuxStruct29.aux_sym_7152 e).aux_mono_lem_150
  have ht := (E.toAuxStruct29.aux_lem_24474 e).tendsto_nhds_lem_8
  have := hm.ge_of_tendsto ht e
  rw [E.toAuxStruct29.aux_eq_lem_9195] at this
  have hb : (E.toAuxStruct29.aux_sym_7152 e).b e = E.toAuxStruct29.aux_sym_10797 e e := rfl
  rw [hb] at this
  linarith

theorem aux_le_lem_8892 (S : h.W.M.Sub Unit) : aux_sym_3844.aux_sym_6360 S ≤ 1 := by
  calc _ ≤ aux_sym_3844.aux_sym_6360 (⊤ : h.W.M.Sub Unit) := aux_sym_3844.aux_sym_4351.monotone le_top
    _ = 1 := by rw [aux_sym_3844.aux_eq_lem_930, h.W.mass]; simp

theorem log_card_le_lem_53 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k) {Q : ℕ}, 1 ≤ Q →
    (∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) → ∀ {j : ℕ}, j < 2 * E.aux_sym_5734 →
    h.auxDef_6549 (E.aux_decl_973 (j + 1)) - h.auxDef_6549 (E.aux_decl_973 j) - Real.log Q * (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 -
        c * ((E.aux_sym_5734 : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((E.aux_sym_5734 : ℝ) + 1)) ≤
      h.auxDef_6549 ((E.aux_sym_347 ((Q : L), 1)).step ((E.aux_sym_5734 : ℝ) - j)) := by
  obtain ⟨aux_sym_10316, h_step_12026, aux_sym_2075⟩ := GaloisNumberFieldNs23.log_card_le_lem_61 h
  obtain ⟨aux_sym_9065, aux_sym_10160, hnorm⟩ := GaloisNumberFieldNs35.number_field_matrix_le_lem_2 h
  have h_step_24416 : 0 ≤ Real.log aux_sym_9065 := Real.log_nonneg aux_sym_10160
  refine ⟨Real.log aux_sym_9065 + 8 + 4 * aux_sym_10316, by positivity, fun {k} E {Q} hQ hg {j} hj => ?_⟩
  have hp : E.aux_sym_10349 ((Q : L), 1) := MeasureIntegrableNs47.aux_lem_30265 h E hg hQ
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_step_7190 : 0 < aux_sym_9065 * (Q : ℝ) ^ j := mul_pos (by linarith) (pow_pos h_step_18664 j)
  have hN : matrixDef_16 (aux_decl_305 h.b (toF (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (j + 1)))) (aux_sym_9065 * (Q : ℝ) ^ j) :=
    hnorm _ _ (fun u i => number_field_le_lem_17 hQ j u i)
  have hvol := h.toExt.log_card_le_of_matrix_lem_2 (E.aux_decl_973 (j + 1)) (aux_lem_26930 h E (j + 1)) _ h_step_7190 hN
  rw [aux_eq_lem_16241, GaloisNumberFieldNs10.aux_lem_16996 h E hp j, ← aux_eq_lem_10601 h E hp j] at hvol
  have aux_sym_5181 := aux_sym_2075 (E.aux_decl_973 j) (aux_lem_26930 h E j) hQ
  have h_step_13495 := GaloisNumberFieldNs13.log_card_le_lem_95 h E hg hQ (e := j + 1) (by omega) (by omega)
  have hlg := aux_eq_lem_2703 h E hp j
  have h3 := aux_le_lem_6517 h E (j + 1)
  have h4 := aux_eq_lem_10402 h E j
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  have h_step_6129 := congrArg (Real.log Q * ·) h4
  have h_step_33088 : Real.log (aux_sym_9065 * (Q : ℝ) ^ j) = Real.log aux_sym_9065 + j * Real.log Q := by
    rw [Real.log_mul (by linarith) (pow_pos h_step_18664 j).ne', Real.log_pow]
  rw [h_step_33088, hlg] at hvol
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  push_cast at hvol h5 h_step_6129
  have hρ : E.aux_sym_7793 (j + 1) ≤ 1 := by rw [← hlg]; exact aux_le_lem_8892 h _
  have hd : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  have hm1 : (1 : ℝ) ≤ (E.aux_sym_5734 : ℝ) + 1 := by linarith [(Nat.cast_nonneg E.aux_sym_5734 : (0 : ℝ) ≤ E.aux_sym_5734)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjm : (j : ℝ) + 1 + 1 ≤ 2 * ((E.aux_sym_5734 : ℝ) + 1) := by
    have : (j : ℝ) + 1 ≤ 2 * E.aux_sym_5734 := by exact_mod_cast hj
    linarith
  have hdm : 1 ≤ 4 * (Fintype.card h.D : ℝ) * ((E.aux_sym_5734 : ℝ) + 1) := by nlinarith
  have h_step_43020 : Real.log 4 ≤ Real.log (4 * Fintype.card h.D * ((E.aux_sym_5734 : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have h_step_24143 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h_step_47870 : 1 ≤ Real.log (4 * Fintype.card h.D * ((E.aux_sym_5734 : ℝ) + 1)) := le_trans h_step_24143 h_step_43020
  set m : ℝ := (E.aux_sym_5734 : ℝ) + 1 with hm
  set ℓ : ℝ := Real.log (4 * Fintype.card h.D * m) with hℓ
  have h_step_35697 : 1 ≤ m * ℓ := one_le_mul_of_one_le_of_one_le hm1 h_step_47870
  have h_step_4273 : Real.log aux_sym_9065 * E.aux_sym_7793 (j + 1) ≤ Real.log aux_sym_9065 * m * ℓ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) h_step_24416
  have aux_sym_6613 : aux_sym_9945 (j + 1 + 1) ≤ 2 * m * ℓ := by
    unfold aux_sym_9945
    push_cast
    have hl : Real.log (2 * ((j : ℝ) + 1 + 1)) ≤ ℓ := Real.log_le_log (by positivity) (by nlinarith)
    have h_step_17229 : 0 ≤ Real.log (2 * ((j : ℝ) + 1 + 1)) := Real.log_nonneg (by linarith)
    exact mul_le_mul hjm hl h_step_17229 (by positivity)
  have h_step_40286 : Real.log (Fintype.card h.D) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have h_step_47144 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_nonneg hd
  have h_step_42921 : ((j : ℝ) + 1 + 1) * Real.log (Fintype.card h.D) ≤ 2 * m * ℓ :=
    mul_le_mul hjm h_step_40286 h_step_47144 (by linarith)
  have h_step_48177 : aux_sym_10316 * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 4 * aux_sym_10316 * m * ℓ := by
    have hj1 : (j : ℝ) + 1 ≤ 2 * m := by linarith
    have h_step_18728 : (1 : ℝ) * 1 ≤ Fintype.card h.D * m := mul_le_mul hd hm1 zero_le_one (by linarith)
    have h_step_6280 : (0 : ℝ) ≤ 4 * Fintype.card h.D := by linarith
    have h_step_32404 : (1 : ℝ) * 1 ≤ Fintype.card h.D * ((j : ℝ) + 1) := mul_le_mul hd (by linarith) zero_le_one (by linarith)
    have hl : Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 2 * ℓ := by
      rw [show 2 * ℓ = Real.log ((4 * Fintype.card h.D * m) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      refine Real.log_le_log (by linarith) ?_
      calc 4 * (Fintype.card h.D : ℝ) * ((j : ℝ) + 1) ≤ 4 * Fintype.card h.D * (2 * m) :=
            mul_le_mul_of_nonneg_left hj1 h_step_6280
        _ = 2 * (4 * Fintype.card h.D * m) := by ring
        _ ≤ (4 * Fintype.card h.D * m) * (4 * Fintype.card h.D * m) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = (4 * Fintype.card h.D * m) ^ 2 := by ring
    have h_step_17229 : 0 ≤ Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    calc aux_sym_10316 * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1))
        ≤ aux_sym_10316 * (2 * m) * (2 * ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj1 h_step_12026) hl h_step_17229 (by positivity)
      _ = 4 * aux_sym_10316 * m * ℓ := by ring
  linarith

end GaloisNumberFieldNs64
end aux_sym_9833.Field
