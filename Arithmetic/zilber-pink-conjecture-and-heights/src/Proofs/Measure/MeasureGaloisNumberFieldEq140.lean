module
public import Proofs.Measure.MeasureGaloisNumberField261
public import Proofs.Measure.MeasureGaloisNumberField317
public import Proofs.Measure.MeasureSubgroupZmod6
public import Proofs.Measure.MeasureMatrixAlgHom2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs5018
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}
  (T : w.AuxNs6106 ω Y ζ)


theorem eq_of_alg_hom_lem_19 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.aux_decl_33 β).repr (w.algHomSumDef_3 β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  rw [AuxNs1686.algHomSumDef_3, Module.Basis.repr_sum_self]

theorem number_field_card_le_of_alg_hom_lem (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.aux_sym_9065) :
    NumberField.house ((w.algHomSumDef_3 β j : 𝓞 L) : L) ≤ w.aux_sym_9065 * (Fintype.card w.D * H') := by
  refine (w.fld_2853.house β (w.algHomSumDef_3 β j)).2.trans ?_
  gcongr
  calc ∑ c, (|((w.aux_decl_33 β).repr (w.algHomSumDef_3 β j) c : ℝ)|) ≤ ∑ _c : w.D, (H' : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [eq_of_alg_hom_lem_19]
        have hj : (j c : ℕ) + 1 ≤ H' := (j c).isLt
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hj
    _ = Fintype.card w.D * H' := by simp

theorem number_field_le_of_alg_hom_card_lem_4 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.aux_sym_9065)
    (hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065) :
    NumberField.house ((T.m₀ : L) * (w.algHomSumDef_3 β j : L)) ≤ w.aux_sym_9065 ^ 3 * H' := by
  rw [NumberField.house_nat_mul]
  have hu := number_field_card_le_of_alg_hom_lem (w := w) β j hc
  have hH : (0 : ℝ) ≤ H' := Nat.cast_nonneg _
  calc (T.m₀ : ℝ) * NumberField.house ((w.algHomSumDef_3 β j : 𝓞 L) : L)
        ≤ w.aux_sym_9065 * (w.aux_sym_9065 * (Fintype.card w.D * H')) := mul_le_mul T.fld_110 hu (NumberField.house_nonneg _) hc
    _ ≤ w.aux_sym_9065 * (w.aux_sym_9065 * (w.aux_sym_9065 * H')) := by gcongr
    _ = w.aux_sym_9065 ^ 3 * H' := by ring

theorem number_field_le_lem_11 : NumberField.house ((T.H : 𝓞 L) : L) ≤ w.aux_sym_9065 * w.aux_sym_10653 Y := by
  unfold NumberField.house
  exact (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ => (T.emb φ).2

theorem of_alg_hom_lem_44 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (b : Bool × (w.D → Fin H')) :
    ((T.aux_sym_118 (w.auxDef_10354 β b) : 𝓞 L) : L) =
      (if b.1 then (T.H : L) else 0) + (T.m₀ : L) * (w.algHomSumDef_3 β b.2 : L) := by
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := b
  cases aux_sym_8407 <;> simp [AuxNs1686.AuxNs6106.aux_sym_118, AuxNs1686.auxDef_10354]

theorem number_field_le_of_alg_hom_card_lem_3 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.aux_sym_9065) (hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S ≤ w.aux_sym_10653 Y)
    (h2 : 2 * w.aux_sym_9065 * w.aux_sym_10653 Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.auxDef_7095 Y S))) :
    NumberField.house ((T.aux_sym_118 (w.auxDef_10354 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  have hc : 0 ≤ w.aux_sym_9065 := by linarith
  have hr : 0 ≤ w.aux_sym_10653 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h_step_36781 : 0 ≤ w.aux_sym_9065 * w.aux_sym_10653 Y := mul_nonneg hc hr
  have hm := number_field_le_of_alg_hom_card_lem_4 T β b.2 hc hd
  have h_step_54981 : w.aux_sym_9065 * (3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S) ≤ w.aux_sym_9065 * w.aux_sym_10653 Y := mul_le_mul_of_nonneg_left h3 hc
  have hm' : w.aux_sym_9065 ^ 3 * (w.auxDef_7095 Y S : ℝ) ≤ w.aux_sym_9065 * w.aux_sym_10653 Y / 3 := by nlinarith
  rw [of_alg_hom_lem_44]
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := b
  cases aux_sym_8407
  · simp only [Bool.false_eq_true, if_false, zero_add]
    linarith
  · simp only [if_true]
    have hH := number_field_le_lem_11 T
    have aux_sym_1264 := NumberField.house_add_le ((T.H : 𝓞 L) : L) ((T.m₀ : L) * (w.algHomSumDef_3 β aux_sym_6691 : L))
    linarith

theorem ne_zero_of_alg_hom_card_lem_2 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.aux_sym_9065) (hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065)
    (hS : 100 ≤ S) (hc : w.aux_sym_9065 ^ 10 ≤ S) (h3 : 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S ≤ w.aux_sym_10653 Y)
    (b : Bool × (w.D → Fin (w.auxDef_7095 Y S))) :
    T.aux_sym_118 (w.auxDef_10354 β b) ≠ 0 := by
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := b
  obtain ⟨c0⟩ := (w.aux_decl_33 β).index_nonempty
  have hn : 1 ≤ w.auxDef_7095 Y S := by
    have := (aux_sym_6691 c0).isLt
    omega
  have hu0 : w.algHomSumDef_3 β aux_sym_6691 ≠ 0 := by
    intro h
    have h' := eq_of_alg_hom_lem_19 β aux_sym_6691 c0
    rw [h, map_zero, Finsupp.zero_apply] at h'
    omega
  have hm0 : (T.m₀ : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 T.fld_1166.ne'
  cases aux_sym_8407
  · simpa [AuxNs1686.AuxNs6106.aux_sym_118, AuxNs1686.auxDef_10354] using mul_ne_zero hm0 hu0
  · intro h0
    have hz := congrArg (fun x : 𝓞 L => (x : L)) h0
    rw [of_alg_hom_lem_44] at hz
    have h_step_18726 : (T.H : L) + (T.m₀ : L) * (w.algHomSumDef_3 β aux_sym_6691 : L) = 0 := by simpa using hz
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    have h_step_22721 : (T.H : L) = -((T.m₀ : L) * (w.algHomSumDef_3 β aux_sym_6691 : L)) := by linear_combination h_step_18726
    have h1 := (T.emb φ).1
    have h2 : ‖φ (T.H : L)‖ ≤ w.aux_sym_9065 ^ 3 * w.auxDef_7095 Y S := by
      rw [h_step_22721, map_neg, norm_neg]
      exact (NumberField.norm_embedding_le_house _ φ).trans (number_field_le_of_alg_hom_card_lem_4 T β aux_sym_6691 hc0 hd)
    have hr : 0 ≤ w.aux_sym_10653 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnl : (w.auxDef_7095 Y S : ℝ) ≤ w.aux_sym_10653 Y * S⁻¹ ^ 200 :=
      Nat.floor_le (mul_nonneg hr (pow_nonneg (inv_nonneg.2 (by linarith)) _))
    have hn' : (1 : ℝ) ≤ w.auxDef_7095 Y S := by exact_mod_cast hn
    have h_step_54435 : 0 < w.aux_sym_10653 Y := by nlinarith
    have h_step_49122 : 0 < S := by linarith
    have aux_sym_9449 : 0 ≤ S⁻¹ := inv_nonneg.2 h_step_49122.le
    have ht : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hp : S⁻¹ ^ 200 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one aux_sym_9449 ht (by norm_num)
    have h_step_8279 : w.aux_sym_9065 ^ 4 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hc
    have hSt : S * S⁻¹ ^ 2 = S⁻¹ := by field_simp
    have hinv : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hq : w.aux_sym_9065 ^ 4 * S⁻¹ ^ 200 < 1 := by
      calc w.aux_sym_9065 ^ 4 * S⁻¹ ^ 200 ≤ S * S⁻¹ ^ 2 := by gcongr
        _ = S⁻¹ := hSt
        _ < 1 := hinv
    have e1 : w.aux_sym_9065 * ‖φ (T.H : L)‖ ≤ w.aux_sym_9065 * (w.aux_sym_9065 ^ 3 * w.auxDef_7095 Y S) := mul_le_mul_of_nonneg_left h2 hc0
    have e2 : w.aux_sym_9065 ^ 4 * (w.auxDef_7095 Y S : ℝ) ≤ w.aux_sym_9065 ^ 4 * (w.aux_sym_10653 Y * S⁻¹ ^ 200) :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have aux_sym_7858 : w.aux_sym_9065 ^ 4 * S⁻¹ ^ 200 * w.aux_sym_10653 Y < 1 * w.aux_sym_10653 Y := mul_lt_mul_of_pos_right hq h_step_54435
    have aux_sym_755 : w.aux_sym_9065 * (w.aux_sym_9065 ^ 3 * w.auxDef_7095 Y S) = w.aux_sym_9065 ^ 4 * (w.auxDef_7095 Y S : ℝ) := by ring
    have aux_sym_6595 : w.aux_sym_9065 ^ 4 * (w.aux_sym_10653 Y * S⁻¹ ^ 200) = w.aux_sym_9065 ^ 4 * S⁻¹ ^ 200 * w.aux_sym_10653 Y := by ring
    linarith

end aux_sym_9833.Field.AuxNs305.AuxNs5018
