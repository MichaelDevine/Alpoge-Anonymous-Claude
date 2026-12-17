module
public import Proofs.Measure.MeasureGaloisNumberFieldLe331
public import Proofs.Measure.MeasureGaloisNumberField261
public import Proofs.Measure.MeasureGaloisNumberField317
public import Proofs.Measure.MeasureZmodPrimeDefs26
public import Proofs.Measure.MeasureGaloisNumberFieldEq135

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs2910
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_9530 (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  calc NumberField.house (a + -b) ≤ NumberField.house a + NumberField.house (-b) := NumberField.house_add_le _ _
    _ = NumberField.house a + NumberField.house b := by
        rw [show NumberField.house (-b) = NumberField.house b by simp [NumberField.house]]

theorem zmod_eq_lem_18 {m k : ℕ} (hd : m ∣ k) {a b : ℤ} {c : ℕ}
    (h : ((a : ℤ) : ZMod k) = ((b : ℤ) : ZMod k) + (c : ZMod k)) :
    ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) + (c : ZMod m) := by
  have := congrArg (ZMod.castHom hd (ZMod m)) h
  simpa [map_add, map_intCast, map_natCast] using this

theorem number_field_card_le_of_alg_hom_lem (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') :
    NumberField.house ((w.algHomSumDef_3 β j : 𝓞 L) : L) ≤ w.aux_sym_9065 * Fintype.card w.D * ((H' + 1 : ℕ) : ℝ) := by
  have hx : w.algHomSumDef_3 β j = aux_sym_1850 (w.aux_decl_33 β) (fun c => (((j c : ℕ) + 1 : ℕ) : ZMod (H' + 1))) := by
    unfold AuxNs1686.algHomSumDef_3 aux_sym_1850
    refine Finset.sum_congr rfl fun c _ => ?_
    have hlt : (j c : ℕ) + 1 < H' + 1 := by have := (j c).isLt; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hx]
  exact w.number_field_card_le_lem β _

end AuxNs2910

namespace AuxNs1686.AuxNs6106
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}
  (T : w.AuxNs6106 ω Y ζ)

theorem number_field_le_of_alg_hom_card_lem (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc1 : 100 ≤ w.aux_sym_9065) (hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065) (hζ : ζ ≤ S⁻¹ ^ 300) (h_step_47210 : 1 ≤ w.auxDef_7095 Y S)
    (j : w.D → Fin (w.auxDef_7095 Y S)) :
    NumberField.house ((w.algHomSumDef_3 β j : 𝓞 L) : L) ≤ 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S ∧
      NumberField.house ((w.algHomSumDef_3 β j - T.u P : 𝓞 L) : L) ≤ 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S := by
  have hr : 0 ≤ w.aux_sym_10653 Y := by unfold AuxNs1686.aux_sym_10653; positivity
  have hfl : w.aux_sym_10653 Y * S⁻¹ ^ 200 < (w.auxDef_7095 Y S : ℝ) + 1 := by
    unfold AuxNs1686.auxDef_7095; exact Nat.lt_floor_add_one _
  have h_step_6656 : (1 : ℝ) ≤ w.auxDef_7095 Y S := by exact_mod_cast h_step_47210
  have h_step_53117 : 0 ≤ S⁻¹ := inv_nonneg.mpr (by linarith)
  have h_step_1396 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_step_41095 : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 := pow_le_pow_of_le_one h_step_53117 h_step_1396 (by norm_num)
  have hu : NumberField.house ((T.u P : 𝓞 L) : L) ≤ 2 * w.auxDef_7095 Y S := by
    calc NumberField.house ((T.u P : 𝓞 L) : L) ≤ ζ * w.aux_sym_10653 Y := T.number_field_fld_2 P hP
      _ ≤ S⁻¹ ^ 300 * w.aux_sym_10653 Y := mul_le_mul_of_nonneg_right hζ hr
      _ ≤ S⁻¹ ^ 200 * w.aux_sym_10653 Y := mul_le_mul_of_nonneg_right h_step_41095 hr
      _ ≤ (w.auxDef_7095 Y S : ℝ) + 1 := by rw [mul_comm]; exact hfl.le
      _ ≤ 2 * w.auxDef_7095 Y S := by linarith
  have aux_sym_5952 := AuxNs2910.number_field_card_le_of_alg_hom_lem w β j
  push_cast at aux_sym_5952
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith
  have hcd : w.aux_sym_9065 * Fintype.card w.D ≤ w.aux_sym_9065 * w.aux_sym_9065 := mul_le_mul_of_nonneg_left hd hc0
  have hJ2 : NumberField.house ((w.algHomSumDef_3 β j : 𝓞 L) : L) ≤ 2 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S := by
    calc NumberField.house ((w.algHomSumDef_3 β j : 𝓞 L) : L) ≤ w.aux_sym_9065 * Fintype.card w.D * ((w.auxDef_7095 Y S : ℝ) + 1) := aux_sym_5952
      _ ≤ (w.aux_sym_9065 * w.aux_sym_9065) * (2 * w.auxDef_7095 Y S) :=
          mul_le_mul hcd (by linarith) (by linarith) (by positivity)
      _ = 2 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S := by ring
  have aux_sym_514 : 2 ≤ w.aux_sym_9065 ^ 2 := by nlinarith
  have h_step_39626 : 2 * (w.auxDef_7095 Y S : ℝ) ≤ w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S :=
    mul_le_mul_of_nonneg_right aux_sym_514 (by linarith)
  have h_step_52760 : 0 ≤ w.aux_sym_9065 ^ 2 * (w.auxDef_7095 Y S : ℝ) := by positivity
  refine ⟨by linarith, ?_⟩
  have hsub : ((w.algHomSumDef_3 β j - T.u P : 𝓞 L) : L) = ((w.algHomSumDef_3 β j : 𝓞 L) : L) - ((T.u P : 𝓞 L) : L) := by push_cast; rfl
  rw [hsub]
  have := AuxNs2910.aux_le_lem_9530 ((w.algHomSumDef_3 β j : 𝓞 L) : L) ((T.u P : 𝓞 L) : L)
  linarith

theorem of_alg_hom_zmod_lem_16 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n k : ℕ}
    (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_step_28053 : Y < (P : ℕ))
    (h_step_43370 : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.aux_sym_9065 ^ 10 ≤ S)
    (hc1 : 100 ≤ w.aux_sym_9065) (hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065) (hζ : ζ ≤ S⁻¹ ^ 300)
    {E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : w.AuxNs1163 P n (AuxNs4950.aux_decl_515 P n N') E (T.V β N'))
    (hτ : w.cardDef_94 S P n Y N' ≤ 1) (h_step_47210 : 1 ≤ w.auxDef_7095 Y S) (h3 : 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S ≤ w.aux_sym_10653 Y)
    (h_step_43303 : (2 * w.aux_sym_9065 ^ 3 * w.auxDef_7095 Y S) ^ Fintype.card w.D < P)
    (hk : 2 * w.auxDef_7095 Y S ^ Fintype.card w.D + k ≤ (P : ℕ))
    (h_step_14260 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.aux_sym_1597 Y N')) ≤ S) :
    AuxStruct27.aux_sym_57 (w.core P).W' n (E 0) (T.aux_sym_3736 P n (E 1)) (w.finsetDef_213 Y N') (T.algHomZmodFinsetDef β P n (w.auxDef_7095 Y S) k)
      (w.logDef_17 S P n Y N') (w.cardDef_33 Y S) (1 / (w.auxDef_7095 Y S : ℝ)) S
      (w.auxDef_10354 β (H' := w.auxDef_7095 Y S)) (w.aux_sym_10696 β (H' := w.auxDef_7095 Y S)) (T.algHomDef_253 β P (H' := w.auxDef_7095 Y S))
      (T.aux_sym_120 P n) (T.AuxNs34 β N') := by
  have h0 : 0 < w.auxDef_7095 Y S := h_step_47210
  have hdP : (P : ℕ) ∣ (P : ℕ) ^ (n + 1) := dvd_pow_self _ (by omega)
  have h_step_2756 : (P : ℕ) ^ n ∣ (P : ℕ) ^ (n + 1) := pow_dvd_pow _ (Nat.le_succ n)
  have h_step_5968 := fun (u : 𝓞 L) (hu : NumberField.house (u : L) ≤ 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S) =>
    T.nonempty_of_number_field_alg_hom_lem β hIn hP hn hY hN h_step_28053 h_step_43370 hQ hS hc hζ hE hτ hu
  have aux_sym_8119 : ∀ u : 𝓞 L, ((T.aux_sym_120 P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.aux_sym_120 P n (false, u - T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro u
    have e := T.zmod_lem_107 hIn hP hn (u - T.u P)
    rwa [sub_add_cancel] at e
  have h_step_14316 : ∀ u : 𝓞 L, ((T.aux_sym_120 P n (true, u) : ℤ) : ZMod (P : ℕ)) =
      ((T.aux_sym_120 P n (false, u - T.u P) : ℤ) : ZMod (P : ℕ)) := by
    intro u
    have e := AuxNs2910.zmod_eq_lem_18 hdP (aux_sym_8119 u)
    rwa [ZMod.natCast_self, add_zero] at e
  have h_step_15255 : ∀ u : 𝓞 L, ((T.aux_sym_120 P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ((T.aux_sym_120 P n (false, u - T.u P) + (P : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro u
    have e := AuxNs2910.zmod_eq_lem_18 h_step_2756 (aux_sym_8119 u)
    push_cast
    exact e
  have h_step_30592 : ∀ j : w.D → Fin (w.auxDef_7095 Y S), Nonempty (AuxNs5255 (w.core P).W' n
      (T.aux_sym_120 P n (false, w.algHomSumDef_3 β j - T.u P)) (E 0) (T.aux_sym_3736 P n (E 1)) (w.finsetDef_213 Y N')
      (T.AuxNs34 β N' (false, w.algHomSumDef_3 β j - T.u P)) (T.AuxNs34 β N' (true, w.algHomSumDef_3 β j)) (w.logDef_17 S P n Y N')) := by
    intro j
    have e := h_step_5968 _ (T.number_field_le_of_alg_hom_card_lem β hP hS hc1 hd hζ h_step_47210 j).2
    rwa [sub_add_cancel] at e
  refine
    { fld_2478 := ⟨(false, fun _ => ⟨0, h0⟩)⟩
      fld_2071 := ⟨fun _ => ⟨0, h0⟩⟩
      aux_sym_1626 := ?_, edge := ?_, aux_sym_1207 := ?_, law := ?_, atom := ?_, off := ?_, fld_835 := ?_, fld_192 := ?_ }
  · intro j
    have e := h_step_14316 (w.algHomSumDef_3 β j + T.u P)
    rw [add_sub_cancel_right] at e
    exact e
  · intro j
    exact h_step_5968 _ (T.number_field_le_of_alg_hom_card_lem β hP hS hc1 hd hζ h_step_47210 j).1
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.aux_sym_120 P n (false, w.algHomSumDef_3 β j), T.AuxNs34 β N' (true, w.algHomSumDef_3 β j + T.u P), rfl,
        Or.inl (h_step_5968 _ (T.number_field_le_of_alg_hom_card_lem β hP hS hc1 hd hζ h_step_47210 j).1)⟩
    | true =>
      exact ⟨T.aux_sym_120 P n (false, w.algHomSumDef_3 β j - T.u P), T.AuxNs34 β N' (false, w.algHomSumDef_3 β j - T.u P),
        (h_step_14316 (w.algHomSumDef_3 β j)).symm, Or.inr (h_step_30592 j)⟩
  · intro f C hf
    exact T.le_of_alg_hom_lem_7 β hIn hP hS hc hζ h_step_47210 f C hf
  · intro c
    exact T.zmod_finset_le_of_alg_hom_lem β hIn hP hn h_step_47210 (by linarith) h_step_43303 c
  · intro θ
    exact (T.zmod_card_eq_of_alg_hom_lem β P n (w.auxDef_7095 Y S) k hk).2 θ
  · intro l
    exact (T.log_sqrt_le_of_alg_hom_lem_2 (w.core P).W' β hY hN l).trans h_step_14260
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.aux_sym_120 P n (false, w.algHomSumDef_3 β j), T.AuxNs34 β N' (true, w.algHomSumDef_3 β j + T.u P),
        Or.inl ⟨rfl, h_step_5968 _ (T.number_field_le_of_alg_hom_card_lem β hP hS hc1 hd hζ h_step_47210 j).1⟩⟩
    | true =>
      exact ⟨T.aux_sym_120 P n (false, w.algHomSumDef_3 β j - T.u P), T.AuxNs34 β N' (false, w.algHomSumDef_3 β j - T.u P),
        Or.inr ⟨(h_step_15255 (w.algHomSumDef_3 β j)).symm, h_step_30592 j⟩⟩

end AuxNs1686.AuxNs6106

end aux_sym_9833.Field.AuxNs305
