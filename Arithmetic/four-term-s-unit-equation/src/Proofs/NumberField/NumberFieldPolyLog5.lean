module
public import Proofs.NumberField.NumberFieldPolyAlgHomLe3
public import Proofs.NumberField.NumberFieldPolyComputable3
public import Proofs.NumberField.NumberFieldValuationPolyLt2
import Proofs.NumberField.NumberFieldPlaceValuationLe8

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def auxDef_2057 (e H : ℕ) : ℕ := auxDef_8158 e (auxDef_6330 e H + 1) * (e + 2) + 1

theorem aux_le_lem_4135 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    auxDef_2057 e H ≤ auxDef_2057 e' H' := by
  unfold auxDef_2057
  gcongr
  exact aux_le_lem_6039 he (Nat.add_le_add_right (aux_le_lem_2359 he hH) 1)

theorem computable_lem_290 : Primrec₂ auxDef_2057 := by
  have hq : Primrec fun p : ℕ × ℕ => auxDef_6330 p.1 p.2 := computable_lem_527
  have hr : Primrec fun p : ℕ × ℕ => auxDef_8158 p.1 (auxDef_6330 p.1 p.2 + 1) :=
    computable_lem_630.comp Primrec.fst (Primrec.nat_add.comp hq (Primrec.const 1))
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp hr (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))) (Primrec.const 1)

private lemma le_of_number_field_poly_lem_5 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ logSumDef_13 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma aux_le_lem_3525 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma aeval_le_of_number_field_poly_lem {F : Type} [Field F] [NumberField F] (g q : ℚ[X]) (x : F)
    (hgx : aeval x g ≠ 0) (h_step_14307 : aeval x q ≠ 0) :
    logSumDef_13 (g * q) x ≤ logSumDef_13 g x + sumDef_48 (aeval x q) := by
  unfold logSumDef_13 sumDef_48
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine ideal_log_le_lem_16
    (P := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x (g * q)) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1)
    (R := fun v => v.valuation F (aeval x q) < 1)
    (((aux_lt_lem_1133 x).union (aux_lt_lem_1294 hgx)).subset fun _ aux_sym_6589 => aux_sym_6589)
    (aux_lt_lem_1294 h_step_14307) ?_
  rintro v (aux_sym_6589 | aux_sym_6589)
  · exact Or.inl (Or.inl aux_sym_6589)
  · by_cases hg : v.valuation F (aeval x g) < 1
    · exact Or.inl (Or.inr hg)
    · refine Or.inr (not_le.1 fun hq => ?_)
      rw [map_mul, map_mul] at aux_sym_6589
      exact (not_lt.2 (one_le_mul (not_lt.1 hg) hq)) aux_sym_6589

private lemma poly_le_lem_55 {P : ℚ[X]} {e H : ℕ} (h : AuxNs2898 P e H) : P.natDegree ≤ e := by
  obtain ⟨m, hm0, -, hd, -⟩ := h
  rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at hd

private lemma aux_lem_23362 {e K : ℕ} (hK : 1 ≤ K) : AuxNs2898 1 e K := by
  refine ⟨1, one_pos, hK, by simp, fun i => ?_⟩
  by_cases hi : i = 0
  · exact ⟨1, by simpa using hK, by simp [hi]⟩
  · exact ⟨0, by simp, by simp [coeff_one, hi]⟩

theorem of_number_field_poly_lem_4 {f g : ℚ[X]} {e H : ℕ} (aux_sym_706 : f ≠ 0) (hgf : g ∣ f) (hf : AuxNs2898 f e H)
    (hg : AuxNs2898 g e H) {ε : ℝ} (hε0 : 0 ≤ ε) (aux_sym_3785 : ε ≤ 1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : -log 2 ≤ B) (h : numberFieldDef_225 F f ε B) : numberFieldDef_225 F g ε (B + auxDef_2057 e H) := by
  obtain ⟨q, rfl⟩ := hgf
  have hg0 : g ≠ 0 := left_ne_zero_of_mul aux_sym_706
  have aux_sym_2439 : q ≠ 0 := right_ne_zero_of_mul aux_sym_706
  have hq : AuxNs2898 q e (auxDef_6330 e H + 1) :=
    (of_poly_lem_170 aux_sym_706 hg hf rfl).mono le_rfl (Nat.le_succ _)
  set R := auxDef_8158 e (auxDef_6330 e H + 1) with hR
  have hC : (auxDef_2057 e H : ℝ) = R * (e + 2) + 1 := by
    simp [auxDef_2057, hR]
  have h_step_12408 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have aux_sym_8921 : (g.natDegree : ℝ) ≤ e := by exact_mod_cast poly_le_lem_55 hg
  have aux_sym_5417 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  intro x hgx
  have hT := le_of_number_field_poly_lem_5 g x
  have h0 := aux_le_lem_3525 x
  rw [hC]
  by_cases h_step_14307 : aeval x q = 0
  · have hx : ht x ≤ R := le_of_number_field_poly_lem_4 aux_sym_2439 hq F x h_step_14307
    have h1 : ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ (e + 2) * R := by
      calc ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ |(g.natDegree : ℝ) - 1 - ε| * ht x :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ (e + 2) * R := by
          refine mul_le_mul ?_ hx h0 (by positivity)
          rw [abs_le]
          constructor <;> nlinarith [(Nat.cast_nonneg g.natDegree : (0 : ℝ) ≤ _)]
    nlinarith
  · have hfx : aeval x (g * q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hgx h_step_14307
    have h1 := h x hfx
    have h2 := aeval_le_of_number_field_poly_lem g q x hgx          h_step_14307
    have h3 := aux_lem_14250 F (aeval           x q) h_step_14307
    have h4 := poly_aeval_le_of_number_field_lem_2 (isCoprime_one_right (x := q)) hq (aux_lem_23362 (Nat.le_add_left _ _)) F x
    simp only [map_one, div_one, natDegree_one, Nat.zero_le, max_eq_left] at h4
    have h5 := (abs_le.1 h4).2
    rw [natDegree_mul hg0 aux_sym_2439, Nat.cast_add] at h1
    nlinarith

end AuxNs3019
