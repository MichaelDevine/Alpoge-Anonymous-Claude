module
public import Proofs.Measure.MeasurableMeasureLogEq2
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasureGaloisNumberField320
public import Proofs.Measure.MeasureGaloisNumberField313
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.Measure.MeasureGaloisNumberFieldLe373
public import Proofs.Measure.MeasureGaloisNumberFieldLe390

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs1686.AuxNs346.of_measurable_log_lem {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) (hS : 40000 ≤ S)
    {g : ℝ → ℝ≥0} (hgm : Measurable g) (h_step_28395 : ∀ μ, (g μ : ℝ) ≤ 1 / 4)
    (hP : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L} {Q q : ℕ} [NeZero Q] [NeZero q]
    (h_step_32581 : w.AuxNs2627 ω S 13 (fun _ : Unit => Q)) (h_step_8187 : w.AuxNs2627 ω S 1 (fun _ : Unit => Q))
    (hq : w.AuxNs2627 ω S 1 (fun _ : Unit => q)) (h_step_40633 : ∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q)
    (h_step_55426 : (q : ℝ) * S ^ 20 ≤ Q) {K : ℝ} (hK0 : 0 ≤ K) (hKG : 12800 * K + 4 * S ^ 30 ≤ G)
    (h : w.AuxNs346 ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 g) β (fun _ => Q) (800 * K) (10 / S)) :
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => min (16 * g μ) 1) β (fun _ => q)
      (12800 * K + 4 * S ^ 30) (181 / S) := by
  have hS1 : 1 ≤ S := by linarith
  have h_step_52864 : 0 ≤ S ^ 30 := pow_nonneg (by linarith) 30
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / S := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hus : u ≤ 1 / 40000 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h_step_44778 : 1 / S = u := hu.symm
  have h2u : 2 / S = 2 * u := by rw [hu]; ring
  have h_step_42554 : 10 / S = 10 * u := by rw [hu]; ring
  have h_step_34959 : 181 / S = 181 * u := by rw [hu]; ring
  have hst : ∀ m, 1 ≤ m → m ≤ 13 → ∀ (M : ℝ) (f : ℝ → ℝ≥0), Measurable f → 0 ≤ M →
      (∀ μ, (f μ : ℝ) ≤ M) → M ≤ S → AuxNs2219 ω S m (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 f) :=
    fun m h1 h13 M f hf hM hfM aux_sym_3059 => of_measurable_log_lem_3 hf hM hfM aux_sym_3059 h1 hS1 (fun P hP' => by
      have h0 : (0 : ℝ) ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
      have hm : (m : ℝ) ≤ 13 := by exact_mod_cast h13
      nlinarith [hP P hP', mul_le_mul_of_nonneg_right hm h0])
  have hg1 : ∀ μ, (g μ : ℝ) ≤ 1 := fun μ => (h_step_28395 μ).trans (by norm_num)
  have h_step_54592 := hst 1 le_rfl (by norm_num) 1 g hgm zero_le_one hg1 (by linarith)
  have h1 : w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 g) β (fun _ => Q) (800 * K) (10 / S + 1 / S) := by
    intro X hX
    exact (h X hX).aux_decl_171 hreg (by norm_num)
      (aux_lem_33213 w hS1 hreg.2.1 (hst 13 (by norm_num) le_rfl 1 g hgm zero_le_one hg1 (by linarith)) h_step_32581 hX) h_step_54592
  have aux_sym_4595 : (16 : ℝ≥0) • (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 g) =
      fun _ _ => aux_sym_8013 (fun μ => 16 * g μ) := by
    funext P α m μ
    simp only [Pi.smul_apply, smul_eq_mul, aux_sym_8013]
    split_ifs <;> simp
  have h_step_16758 : Measurable fun μ => 16 * g μ := hgm.const_mul 16
  have h_step_40597 : ∀ μ, ((16 * g μ : ℝ≥0) : ℝ) ≤ 4 := fun μ => by push_cast; linarith [h_step_28395 μ]
  have h_step_3402 := hst 1 le_rfl (by norm_num) 4 (fun μ => 16 * g μ) h_step_16758 (by norm_num) h_step_40597 (by linarith)
  have h2 := AuxNs1686.AuxNs346.smul hreg h_step_54592 (c := 16) (by push_cast; linarith) (by rw [aux_sym_4595]; exact h_step_3402) h_step_8187
    (by linarith) (by linarith) (by push_cast; linarith) h1
  rw [aux_sym_4595] at h2
  have h3 := AuxNs1686.AuxNs346.aux_decl_243 hreg h_step_3402 (by simp; linarith) h_step_8187 (fun _ => h_step_40633) (θ := 1)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h2
  have h_step_31735 : (fun (_ : Nat.Primes) (_ : Unit) (i : ℕ) (μ : ℝ) =>
      min (aux_sym_8013 (fun μ => 16 * g μ) i μ) (1 : ℝ≥0)) = fun _ _ => aux_sym_8013 fun μ => min (16 * g μ) 1 := by
    funext P α i μ
    simp only [aux_sym_8013]
    split_ifs <;> simp
  rw [h_step_31735] at h3
  have h_step_14736 : Measurable fun μ => min (16 * g μ) (1 : ℝ≥0) := h_step_16758.min measurable_const
  have h_step_35108 : ∀ μ, ((min (16 * g μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun μ => by
    exact_mod_cast (min_le_right (16 * g μ) (1 : ℝ≥0))
  have h4 := AuxNs1686.AuxNs346.aux_sym_50 hreg (hst 1 le_rfl (by norm_num) 1 _ h_step_14736 zero_le_one h_step_35108 (by linarith))
    (by simp; linarith) h_step_8187 hq (fun _ => h_step_55426) (by push_cast; linarith) (by push_cast; linarith) h3
  intro X hX
  exact (h4 X hX).mono (by push_cast; linarith) (by push_cast; linarith)


private theorem of_log_sqrt_lem {w : AuxNs1686 L} {ω : AuxNs26} {S aux_sym_899 : ℝ} {m Q : ℕ} (aux_sym_10160 : w.aux_sym_9065 ≤ aux_sym_899)
    (h_step_8232 : 100 * aux_sym_899 ≤ Real.sqrt S) (hS0 : 0 ≤ S) (hQ : aux_sym_9833.AuxNs2627 ω S m (fun _ : Unit => Q))
    (h_step_6634 : Real.log Q ≤ 100 * aux_sym_899) : w.AuxNs2627 ω S m (fun _ : Unit => Q) := by
  intro α
  refine ⟨?_, (hQ α).2⟩
  have hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.aux_sym_2988
  have h_step_49417 : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have h_step_14704 : 0 ≤ aux_sym_899 := by linarith
  have h_step_46413 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hsq := Real.sq_sqrt hS0
  have h_step_49403 := Real.sqrt_nonneg S
  calc (Fintype.card w.D : ℝ) * Real.log (Q : ℝ) ≤ aux_sym_899 * (100 * aux_sym_899) :=
        mul_le_mul (hd.trans aux_sym_10160) h_step_6634 h_step_46413 h_step_14704
    _ ≤ S := by nlinarith [mul_le_mul h_step_8232 h_step_8232 (by positivity) h_step_49403]

theorem aux_lem_4145 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : logSqrtDef_2 L) : logDef_142 L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * c + 4 * c + 40, fun w ω β S G aux_sym_899 l Y q _inst hreg aux_sym_10160 hL2 aux_sym_9614 h_step_52494 hW hT h_step_8232 h_step_16026 _ _ h_step_2231 h_step_5984 hq h_step_960 => ?_⟩
  have h_step_4953 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hsq := Real.sq_sqrt hS0
  have h_step_49403 := Real.sqrt_nonneg S
  have aux_sym_1417 : 200 ≤ Real.sqrt S := by linarith
  have h_step_22369 : 200 * Real.sqrt S ≤ S := by nlinarith
  have aux_sym_2784 : 40000 ≤ S := by linarith
  have h_step_14704 : 0 ≤ aux_sym_899 := by linarith
  have h_step_38552 : 100 * aux_sym_899 ≤ S := by linarith
  have h_step_55890 : S ≤ l := (le_self_pow₀ hS1 (by omega)).trans h_step_16026
  have h_step_17229 : 0 < l := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.aux_sym_7409]; norm_num)
  have hζ : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have h_step_5230 : ∀ P : Nat.Primes, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P => by exact_mod_cast P.2.pos
  have h_step_46989 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y := fun P hP => by
    have h1 := (hT.1 P hP).2
    have h_step_33655 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hζ h_step_33655]
  have h_step_6438 : (1 : ℝ) ≤ Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.aux_sym_9979 P₀ hP₀
    linarith [h_step_46989 P₀ hP₀]
  have h_step_660 : ∀ P ∈ ω.S, Real.log ((P : ℕ) : ℝ) ≤ aux_sym_899 := fun P hP =>
    (Real.log_le_iff_le_exp (h_step_5230 P)).mpr (hW P hP).2
  have h_step_8188 : Real.log Y ≤ aux_sym_899 := by
    have h_step_28053 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hT.1 P₀ hP₀).1.le
    exact (Real.log_le_log (by linarith) h_step_28053).trans (h_step_660 P₀ hP₀)
  have hinv : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (S ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) c) (pow_le_pow_right₀ hS1 (by nlinarith))
  have hT' : w.AuxNs1736 ω Y (S ^ c)⁻¹ := AuxNs1686.AuxNs1736.mono w hinv hT
  obtain ⟨k, h_step_35499, h_step_48542, aux_sym_8910⟩ := aux_le_lem_6666 c h_step_4953 h_step_16026
  obtain ⟨Q, h_step_17208, h_step_34073, h_step_40633, h_step_55426, h_step_6634⟩ :=
    log_ne_zero_lem_3 (ω := ω) (q := q) aux_sym_2784 hL2 aux_sym_9614 h_step_38552 h_step_6438 h_step_8188 h_step_46989 h_step_960
  have : NeZero Q := ⟨h_step_17208⟩
  have h_step_37255 : ∀ m ≤ 13, w.AuxNs2627 ω S m (fun _ : Unit => Q) := fun m hm =>
    of_log_sqrt_lem aux_sym_10160 h_step_8232 (by linarith) (h_step_34073 m hm) h_step_6634
  have h_step_32163 : 8 * l ≤ l ^ 2 := by nlinarith
  have h_step_42107 : (8 * l) ^ c ≤ (Y : ℝ) := by
    calc (8 * l) ^ c ≤ (l ^ 2) ^ c := pow_le_pow_left₀ (by linarith) h_step_32163 c
      _ = l ^ (2 * c) := by rw [pow_mul]
      _ ≤ l ^ (c * c + 4 * c + 40) := pow_le_pow_right₀ (by linarith) (by nlinarith)
      _ ≤ Y := h_step_5984
  have h_step_40934 : (8 * l) ^ 3 ≤ G := by
    have : (8 * l) ^ 3 ≤ l ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (512 : ℝ) ≤ l by linarith) (pow_nonneg h_step_17229.le 3)]
    linarith
  have hsr := hc w ω β S G aux_sym_899 (100 * aux_sym_899) (8 * l) Y 13 4 1 k Q hreg aux_sym_10160 hT' hL2 aux_sym_9614 h_step_52494 h_step_8188
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) h_step_48542 aux_sym_8910 h_step_42107 h_step_40934
    (h_step_37255 13 le_rfl) (by linarith) h_step_6634 h_step_8232
  obtain ⟨hgm, h_step_28395, h_step_40708⟩ := measurable_le_lem_7 h_step_35499 h_step_17229
  have h_step_51110 : aux_sym_338 (auxDef_1231 k (8 * l)) (1 / (2 * ((4 : ℕ) : ℝ))) 1 =
      aux_sym_8013 fun μ => (max (max (auxDef_1231 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal := by
    rw [show (1 / (2 * ((4 : ℕ) : ℝ))) = 1 / 8 by norm_num]
    exact aux_eq_lem_9352 _ (by norm_num)
  obtain ⟨hKG, h_step_30404⟩ := aux_le_lem_8203 c aux_sym_2784 hL2 h_step_38552 h_step_16026 h_step_2231
  have h13 : w.AuxNs346 ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ =>
      (max (max (auxDef_1231 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) β (fun _ => Q)
      (800 * (l * aux_sym_899 ^ (c + 1))) (10 / S) := by
    intro X hX
    have hx := hsr X hX
    rw [h_step_51110] at hx
    exact hx.mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  have h_step_35559 : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by linarith [h_step_660 P hP]
  have h4 := AuxNs1686.AuxNs346.of_measurable_log_lem hreg aux_sym_2784 hgm h_step_28395 h_step_35559 (h_step_37255 13 le_rfl) (h_step_37255 1 (by norm_num)) hq h_step_40633
    h_step_55426 (mul_nonneg h_step_17229.le (pow_nonneg h_step_14704 _)) hKG h13
  refine ⟨fun μ => min (16 * (max (max (auxDef_1231 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) 1,
    (hgm.const_mul 16).min measurable_const, fun μ => min_le_right _ _, fun μ hμ => ?_, ?_⟩
  · apply min_eq_right
    have := h_step_40708 μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  · intro X hX
    exact (h4 X hX).mono h_step_30404 (by rw [div_le_div_iff_of_pos_right (by linarith)]; norm_num)

end aux_sym_9833.Field.AuxNs305
