module
public import Proofs.WittVector.WittMvpolySubmodule2
public import Foundations.WittVector.WittMvpolyPoly6
public import Foundations.WittVector.WittMvpolyPoly5
import Proofs.WittVector.WittMvpolyPoly12

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

theorem aux_lem_1238 : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ aux_sym_5976 p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := aux_sym_6310.aux_lem_1238 2 3
  refine ⟨c + 2, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ K _ _ _ r T hr hT => ?_⟩
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (AuxNs2445.matrixDef_78 (WittVector p K))
  obtain ⟨Q, rfl⟩ := AuxNs2445.aux_lem_1187 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have aux_sym_4786 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), aux_iff_lem_707.2 ⟨fun i => aux_sym_6919.2 fun a ha => ?_, ?_⟩⟩
  ·
    have aux_sym_10764 := hP.up 0 i
    rw [show AuxNs2445.matrixDef_78 (WittVector p K) 0 = 1 from rfl, aux_sym_6310.aux_sym_324, aux_sym_6310.aux_eq_lem_5603] at aux_sym_10764
    have hinj : Function.Injective fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := aux_sym_10764 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [AuxNs2445.finsupp_lem_56, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  ·
    intro v e he aux_sym_3326
    refine aux_iff_lem_488.2 fun I a ha => ?_
    have h := AuxNs2445.le_of_witt_lem hP v (Nat.not_dvd_of_pos_of_lt he (aux_sym_3326.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg aux_sym_4786 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change _ ≤ _
    rw [AuxNs2445.aux_eq_lem_14175, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end aux_sym_4249.AuxNs4096.aux_sym_9450
