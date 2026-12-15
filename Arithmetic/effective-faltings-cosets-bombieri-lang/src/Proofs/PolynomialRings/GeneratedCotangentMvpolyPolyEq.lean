module
public import Proofs.CoreArithmetic.EffectiveFormCoreArithmetic1554
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm

theorem mvpoly_poly_eq_lem_208 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m m' : ℕ} (hx : IsMvpolyPolyPropPred238 T ρ x)
    (hρ : ∀ i ∉ T, Bounded2 m (ρ i)) (hex : Exceptional m' fun t : T => x t) :
    ∃ s ∈ T, ∃ ρ' : ι → MvPolynomial ι ℤ, IsMvpolyPolyPropPred238 (T.erase s) ρ' x ∧
      (∀ i ∉ T.erase s, Bounded2 (coreArithmeticDef_1554 m m') (ρ' i)) ∧ ∀ i ∉ T, ρ' i = ρ i := by
  obtain ⟨H, hH, h_step_hyp_60686, h_step_hyp_45232⟩ := hex
  have hsize : m' * (m' + 1) ≤ (m' + 1) ^ (m' + 1) := by
    rcases Nat.eq_zero_or_pos m' with rfl | hm
    · simp
    · calc m' * (m' + 1) ≤ (m' + 1) ^ 2 := by nlinarith
        _ ≤ (m' + 1) ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨H', s, h_step_hyp_38632, h0, h1⟩ := h_step_hyp_60686.mvpoly_poly_deriv_exists_lem_8 hH h_step_hyp_45232 hsize
  set P : MvPolynomial ι ℤ := rename Subtype.val H' with hP
  have hPx : aeval x P = 0 := by rw [hP, aeval_rename]; exact h0
  have hPs : aeval x (pderiv (s : ι) P) ≠ 0 := by
    rw [hP, pderiv_rename Subtype.val_injective, aeval_rename]; exact h1
  have hPl : ∀ l ∉ T, pderiv l P = 0 := by
    intro l hl
    refine pderiv_eq_zero_of_notMem_vars fun core_arithmetic_eq_lem_15176 => hl ?_
    obtain ⟨t, -, rfl⟩ := mem_vars_rename Subtype.val H' core_arithmetic_eq_lem_15176
    exact t.2
  have hPb : Bounded2 ((m' + 1) ^ (m' + 1)) P := h_step_hyp_38632.rename Subtype.val
  have h_sum_hyp_338 : (s : ι) ∉ T.erase s := Finset.notMem_erase _ _
  have h_step_hyp_53356 : ∀ i ∉ T, Function.update ρ s P i = ρ i := fun i hi =>
    Function.update_of_ne (fun (h : i = s) => hi (h ▸ s.2)) _ _
  have hnotMem : ∀ i ∉ T.erase s, i ≠ (s : ι) → i ∉ T := fun i hi his hT =>
    hi (Finset.mem_erase.mpr ⟨his, hT⟩)
  refine ⟨s, s.2, Function.update ρ s P, ⟨fun i hi => ?_, fun v core_arithmetic_eq_lem_15176 det_exists_lem_30 => ?_⟩, fun i hi => ?_,
    h_step_hyp_53356⟩
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact hPx
    · rw [h_step_hyp_53356 i (hnotMem i hi his)]; exact hx.1 i (hnotMem i hi his)
  · have hs0 : v s = 0 := by
      have h := det_exists_lem_30 s h_sum_hyp_338
      rw [Function.update_self, Finset.sum_eq_single (s : ι)] at h
      · exact (mul_eq_zero.mp h).resolve_right hPs
      · intro l _ hl
        by_cases h_norm_hyp_30 : l ∈ T
        · rw [core_arithmetic_eq_lem_15176 l (Finset.mem_erase.mpr ⟨hl, h_norm_hyp_30⟩), zero_mul]
        · rw [hPl l h_norm_hyp_30, map_zero, mul_zero]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    refine hx.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hls : l = s
      · rw [hls]; exact hs0
      · exact core_arithmetic_eq_lem_15176 l (Finset.mem_erase.mpr ⟨hls, hl⟩)
    · have h := det_exists_lem_30 i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [h_step_hyp_53356 i hi] at h
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact Bounded2.mono (le_max_right _ _) hPb
    · rw [h_step_hyp_53356 i (hnotMem i hi his)]
      exact Bounded2.mono (le_max_left _ _) (hρ i (hnotMem i hi his))

end EffectiveForm

end Corollaries.GeneratedCotangent
