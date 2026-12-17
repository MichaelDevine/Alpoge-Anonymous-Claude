import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V IsLocalRing WithZero
open scoped Classical LaurentSeries

namespace PowerSeriesLaurentNs5

theorem laurent_alg_hom_lem_5 {K : Type} [Field K] (c : K) {l : ℤ} (h : l ≠ 0) : (algebraMap K K⸨X⸩ c).coeff l = 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h]

end PowerSeriesLaurentNs5

open PowerSeriesLaurentNs5 in
theorem aux_lem_21658 (h : AuxStruct303) : AuxNs4949.expCoeffDef := by
  intro K L _ _ _ _ _ _ W hW f m Q ν aux_sym_939 i J aux_sym_5952
  obtain ⟨⟨aux_sym_9003, aux_sym_8300, aux_sym_6212⟩, -, mem, -, step⟩ := h.fld_699 K L W hW f m Q ν aux_sym_939 i
  have law := (h.fld_1796 K L (Q i) _).2 J aux_sym_5952
  generalize aux_sym_2999 (Q i) f = u at *
  have u0 : u ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at aux_sym_9003
  have aux_sym_6612 : (ν.aux_sym_6215 i).1.aux_sym_27 u ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at aux_sym_6212
  have reg : ∀ z ∈ subringDef_44 ν i, (Q i).1 z ≤ exp 0 := fun z hz => ((mem z).1 hz).2 _ (ν.centre i).symm
  have neg : ∀ z ∈ subringDef_44 ν i, ∀ l < 0, (J z).coeff l = 0 := fun z hz l hl =>
    ((law z).1 0).1 (reg z hz) l (by omega)
  have zero : ∀ z ∈ subringDef_44 ν i, (J z).coeff 0 = (Q i).ev z := fun z hz => by
    simpa using (law z).2.1 0 (reg z hz)
  have succ : ∀ z, ∀ l : ℤ, l ≠ 0 → (J z).coeff l = (J (aux_sym_2999 (Q i) z / u)).coeff (l - 1) := fun z l hl => by
    rw [← (law _).2.2 1 (l - 1), zpow_one, div_mul_cancel₀ _ u0, sub_add_cancel, map_sub, J.commutes,
      HahnSeries.coeff_sub, laurent_alg_hom_lem_5 _ hl, sub_zero]
  have int : ∀ n : ℕ, ∀ z ∈ subringDef_44 ν i, (J z).coeff n ∈ W := fun n => by
    induction n with
    | zero => exact fun z hz => (zero z hz).symm ▸ (step z hz).1
    | succ n ih =>
      intro z hz
      rw [succ z _ (by omega), Nat.cast_succ, add_sub_cancel_right]
      exact ih _ (step z hz).2.1
  intro z hz
  refine ⟨fun l => ?_, fun n => ?_⟩
  · rcases lt_or_ge l 0 with hl | hl
    · rw [neg z hz l hl]
      exact W.zero_mem
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
      exact int n z hz
  induction n generalizing z with
  | zero =>
    refine iff_of_true (fun l hl => ?_) (by simpa using (step z hz).2.2.1)
    rw [neg z hz l hl, map_zero]
    exact zero_lt_one
  | succ n ih =>
    obtain ⟨aux_sym_9400, aux_sym_7654, -, aux_sym_7754⟩ := step z hz
    by_cases ha : W.valuation ((Q i).ev z) < 1
    · have e : (ν.aux_sym_6215 i).1.aux_sym_27 z = (ν.aux_sym_6215 i).1.aux_sym_27 (aux_sym_2999 (Q i) z / u) * (ν.aux_sym_6215 i).1.aux_sym_27 u := by
        have c := (ν.aux_sym_6215 i).1.aux_sym_4371 ⟨_, aux_sym_9400⟩
        rw [(residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff ⟨_, aux_sym_9400⟩).2 ha), map_zero] at c
        rw [← AuxNs5.aux_sym_6601 _ ((mem _).1 aux_sym_7654).1 ((mem _).1 aux_sym_8300).1, div_mul_cancel₀ _ u0,
          AuxNs5.aux_eq_lem_5028 _ ((mem _).1 hz).1 (((ν.aux_sym_6215 i).1.above _).2 aux_sym_9400), c, sub_zero]
      rw [e, map_mul, (ν.aux_sym_6215 i).2.aux_eq_lem_12141 aux_sym_6612, aux_sym_6212, Nat.cast_succ, neg_add, exp_add,
        mul_le_mul_iff_left₀ exp_pos, ← ih _ aux_sym_7654]
      refine ⟨fun H l hl => ?_, fun H l hl => ?_⟩
      · rcases lt_or_ge l 0 with h0 | h0
        · rw [neg _ aux_sym_7654 l h0, map_zero]
          exact zero_lt_one
        · have := H (l + 1) (by omega)
          rwa [succ z _ (by omega), add_sub_cancel_right] at this
      · rcases eq_or_ne l 0 with rfl | h0
        · rwa [zero z hz]
        · rw [succ z l h0]
          exact H _ (by omega)
    · refine iff_of_false (fun H => ha (zero z hz ▸ H 0 (by omega))) fun H => ha (aux_sym_7754.2 (H.trans_lt ?_))
      rw [← exp_zero, exp_lt_exp]
      omega

end aux_sym_5167.AuxNs99.AuxNs4949
