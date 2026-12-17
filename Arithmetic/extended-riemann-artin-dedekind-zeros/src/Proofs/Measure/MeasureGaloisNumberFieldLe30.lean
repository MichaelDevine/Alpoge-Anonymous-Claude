module

public import Proofs.Measure.MeasureGaloisNumberField199
public import Proofs.Measure.MeasureGaloisIntermediateFieldLe2
public import Proofs.Measure.MeasurableMeasureNumberField4
public import Proofs.Measure.MeasureGaloisNumberFieldMem6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs3052.MeasureGaloisNs197
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs214.AuxNs6437

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5745 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j μ ≤ 1 := by
  unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
  split_ifs <;> simp

theorem aux_le_lem_3340 {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    aux_sym_9270 f h η β j μ ≤ 1 := by
  rcases aux_sym_3905 f h η β j μ with h0 | h1
  · rw [h0]; exact zero_le_one
  · rw [h1]

theorem aux_le_lem_2012 {N k : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    nnrealSumDef_2 (n := k) f h η t j μ ≤ k := by
  unfold nnrealSumDef_2
  simp only [Finset.sum_apply]
  calc ∑ c : Fin k, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun x => f t x - (c : ℕ)) h η j μ
        ≤ ∑ _c : Fin k, (1 : ℝ≥0) := Finset.sum_le_sum fun c _ => aux_le_lem_5745 _ _ _ _ _
    _ = k := by simp

theorem aux_le_lem_4846 {N k M r G : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hM : 1 ≤ M) (hG : 1 ≤ G) :
    r + k ≤ N * (k * M) * (r + 1) * G := by
  have h1 : k ≤ N * (k * M) := by
    calc k = 1 * (k * 1) := by ring
      _ ≤ N * (k * M) := by gcongr
  calc r + k ≤ k * (r + 1) := by nlinarith
    _ ≤ N * (k * M) * (r + 1) := by gcongr
    _ = N * (k * M) * (r + 1) * 1 := by ring
    _ ≤ N * (k * M) * (r + 1) * G := by gcongr

omit [IsGalois ℚ L] in
theorem le_of_alg_hom_card_lem_2 {N k M r : ℕ} {S : ℝ}
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (β : Fin N × Fin k × Fin M) : (r : ℝ) + k ≤ S := by
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨AlgEquiv.refl⟩
  have := aux_le_lem_4846 (r := r) (Fin.pos β.1) (Fin.pos β.2.1) (Fin.pos β.2.2) hG
  calc (r : ℝ) + k = ((r + k : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast this
    _ ≤ S := hcard

theorem aux_le_lem_5039 {r : ℕ} {h μ : ℝ} (hh : 0 < h) (h1 : h ≤ μ) (h2 : μ ≤ 1.4 * h) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * aux_sym_10207.AuxNs829.aux_sym_7793 r i).toNNReal ≤ (r : ℝ≥0) := by
  have hx1 : 2 * μ / (3 * h) ≤ 1 := by
    rw [div_le_one (by positivity)]; norm_num at h2; linarith
  have hx0 : 0 ≤ 2 * μ / (3 * h) := div_nonneg (by linarith) (by positivity)
  have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
  unfold aux_sym_10207.AuxNs829.aux_sym_7793
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) hi, mul_nonneg hx0 hr]

theorem aux_le_lem_4848 (hW : aux_sym_9833.auxDef_5356) {ω : AuxNs26} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : AuxNs6111 ω n k f β₀ h η) {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ)
    (aux_sym_8036 : aux_sym_9270 f h η β j μ ≠ 0) : 0 ≤ μ ∧ μ ≤ 2 * h := by
  obtain ⟨-, h1, h2⟩ := aux_le_lem_8368 hW hw hP β j μ aux_sym_8036
  have hh : 0 < h := hw.1
  norm_num at h2
  constructor <;> linarith

theorem of_alg_hom_log_lem (w : AuxNs1686 L) {ω : AuxNs26} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (h_step_20149 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_step_3053 : AuxNs6111 ω n k f β₀ h η) (h_step_38524 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    AuxNs2219 ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • aux_sym_3673 (n := k) f h η r ν.1 ν.2.1 := by
  have hD : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Module.finrank_eq_card_basis w.b, Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L),
      IsGalois.card_aut_eq_finrank]
  refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP => h_step_38524 P hP⟩
  · exact of_nnreal_lem_302 (of_nnreal_lem_35 (aux_lem_16932 h_step_3053 α.1) (aux_lem_13792 h_step_3053 α.1.1) α.2.1) c₀
  · have aux_sym_6589 : (c₀ • aux_sym_3673 (n := k) f h η r α.1 α.2.1) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le h_step_20149).trans ?_
      simp only [aux_sym_3673, nnrealDef_146]
      have hb := aux_le_lem_3340 f h η α.1 m μ
      have hs : ((r - (α.2.1 : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r _
      exact add_le_add ((mul_le_of_le_one_right zero_le hb).trans hs) (aux_le_lem_2012 f h η α.1.1 m μ)
    calc ((c₀ • aux_sym_3673 (n := k) f h η r α.1 α.2.1) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast aux_sym_6589
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := le_of_alg_hom_card_lem_2 hcard α.1
  · calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) : ℝ)
        = (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) := by
          simp only [Fintype.card_prod, Fintype.card_fin, hD]; push_cast; ring
      _ ≤ S := hcard

theorem alg_hom_of_log_nnreal_lem_2 (hW : aux_sym_9833.auxDef_5356) {ω : AuxNs26} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (h_step_20149 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_step_3053 : AuxNs6111 ω n k f β₀ h η) (h_step_38524 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    AuxNs2219 ω S n fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • auxDef_8707 (n := k) f h η r h ν.1.1 ν.1.2 := by
  have hh : 0 < h := h_step_3053.1
  refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, hcard, fun P hP => h_step_38524 P hP⟩
  · exact of_nnreal_lem_302 (of_nnreal_lem_413 hh (aux_lem_16932 h_step_3053 α.1.1) (aux_lem_13792 h_step_3053 α.1.1.1)
      (fun j μ aux_sym_8036 => aux_le_lem_4848 hW h_step_3053 hP α.1.1 j μ aux_sym_8036) α.1.2) c₀
  · have aux_sym_6589 : (c₀ • auxDef_8707 (n := k) f h η r h α.1.1 α.1.2) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le h_step_20149).trans ?_
      simp only [auxDef_8707, nnrealDef_140]
      rw [add_comm (r : ℝ≥0)]
      refine add_le_add (aux_le_lem_2012 f h η α.1.1.1 m μ) ?_
      rcases aux_sym_3905 f h η α.1.1 m μ with h0 | h1
      · rw [h0, mul_zero]; exact zero_le
      · obtain ⟨-, hμ1, h_step_55639⟩ := aux_le_lem_8368 hW h_step_3053 hP α.1.1 m μ (by rw [h1]; exact one_ne_zero)
        rw [h1, mul_one]; exact aux_le_lem_5039 hh hμ1 h_step_55639 α.1.2
    calc ((c₀ • auxDef_8707 (n := k) f h η r h α.1.1 α.1.2) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast aux_sym_6589
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := le_of_alg_hom_card_lem_2 hcard α.1.1

end aux_sym_10207.AuxNs214.AuxNs3052.MeasureGaloisNs197
