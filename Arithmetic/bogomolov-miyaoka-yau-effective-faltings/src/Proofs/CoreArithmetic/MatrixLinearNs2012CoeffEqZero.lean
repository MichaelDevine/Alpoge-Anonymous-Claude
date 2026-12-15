import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V IsLocalRing WithZero
open scoped Classical LaurentSeries

namespace CoreArithmeticNs1064

theorem coeff_eq_zero_lem_184 {K : Type} [Field K] (c : K) {l : ℤ} (h : l ≠ 0) : (algebraMap K K⸨X⸩ c).coeff l = 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h]

end CoreArithmeticNs1064

open CoreArithmeticNs1064 in
theorem core_arithmetic_eq_lem_16700 (h : WittSubspaceStruct298) : MatrixLinearNs2012.IsCoeffValIffPred := by
  intro K L _ _ _ _ _ _ W hW f m Q ν core_arithmetic_prop_of_prime_lem_8 i J matrix_eq_zero_lem_168
  obtain ⟨⟨matrix_linear_le_lem_2040, artinGaloisDef_1218, polynomial_rings_le_lem_1078⟩, -, mem, -, step⟩ := h.val_fld_1552 K L W hW f m Q ν core_arithmetic_prop_of_prime_lem_8 i
  have law := (h.val_fld_4066 K L (Q i) _).2 J matrix_eq_zero_lem_168
  generalize convexMeasureDef_242 (Q i) f = u at *
  have u0 : u ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at matrix_linear_le_lem_2040
  have abelianHeightsDef_526 : (ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef u ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at polynomial_rings_le_lem_1078
  have reg : ∀ z ∈ wittSubspaceDef_1042 ν i, (Q i).1 z ≤ exp 0 := fun z hz => ((mem z).1 hz).2 _ (ν.centre i).symm
  have neg : ∀ z ∈ wittSubspaceDef_1042 ν i, ∀ l < 0, (J z).coeff l = 0 := fun z hz l hl =>
    ((law z).1 0).1 (reg z hz) l (by omega)
  have zero : ∀ z ∈ wittSubspaceDef_1042 ν i, (J z).coeff 0 = (Q i).ev z := fun z hz => by
    simpa using (law z).2.1 0 (reg z hz)
  have succ : ∀ z, ∀ l : ℤ, l ≠ 0 → (J z).coeff l = (J (convexMeasureDef_242 (Q i) z / u)).coeff (l - 1) := fun z l hl => by
    rw [← (law _).2.2 1 (l - 1), zpow_one, div_mul_cancel₀ _ u0, sub_add_cancel, map_sub, J.commutes,
      HahnSeries.coeff_sub, coeff_eq_zero_lem_184 _ hl, sub_zero]
  have int : ∀ n : ℕ, ∀ z ∈ wittSubspaceDef_1042 ν i, (J z).coeff n ∈ W := fun n => by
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
    obtain ⟨convexMeasureDef_756, matrix_linear_mem_lem_1936, -, matrix_det_eq_lem_252⟩ := step z hz
    by_cases ha : W.valuation ((Q i).ev z) < 1
    · have e : (ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef z = (ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef (convexMeasureDef_242 (Q i) z / u) * (ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef u := by
        have c := (ν.core_arithmetic_eq_lem_14220 i).1.val_iff_lem_208 ⟨_, convexMeasureDef_756⟩
        rw [(residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff ⟨_, convexMeasureDef_756⟩).2 ha), map_zero] at c
        rw [← Comp2.zmod_le_lem_74 _ ((mem _).1 matrix_linear_mem_lem_1936).1 ((mem _).1 artinGaloisDef_1218).1, div_mul_cancel₀ _ u0,
          Comp2.core_arithmetic_eq_lem_7778 _ ((mem _).1 hz).1 (((ν.core_arithmetic_eq_lem_14220 i).1.above _).2 convexMeasureDef_756), c, sub_zero]
      rw [e, map_mul, (ν.core_arithmetic_eq_lem_14220 i).2.sum_eq_zero_lem_206 abelianHeightsDef_526, polynomial_rings_le_lem_1078, Nat.cast_succ, neg_add, exp_add,
        mul_le_mul_iff_left₀ exp_pos, ← ih _ matrix_linear_mem_lem_1936]
      refine ⟨fun H l hl => ?_, fun H l hl => ?_⟩
      · rcases lt_or_ge l 0 with h0 | h0
        · rw [neg _ matrix_linear_mem_lem_1936 l h0, map_zero]
          exact zero_lt_one
        · have := H (l + 1) (by omega)
          rwa [succ z _ (by omega), add_sub_cancel_right] at this
      · rcases eq_or_ne l 0 with rfl | h0
        · rwa [zero z hz]
        · rw [succ z l h0]
          exact H _ (by omega)
    · refine iff_of_false (fun H => ha (zero z hz ▸ H 0 (by omega))) fun H => ha (matrix_det_eq_lem_252.2 (H.trans_lt ?_))
      rw [← exp_zero, exp_lt_exp]
      omega

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
