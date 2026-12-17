module
public import Proofs.General.AuxLemmas939
import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

theorem mvpoly_eq_of_finset_lem {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m m' : ℕ} (hx : mvpolyFinsetAevalDef_14 T ρ x)
    (hρ : ∀ i ∉ T, aux_sym_388 m (ρ i)) (hex : aux_sym_6190 m' fun t : T => x t) :
    ∃ s ∈ T, ∃ ρ' : ι → MvPolynomial ι ℤ, mvpolyFinsetAevalDef_14 (T.erase s) ρ' x ∧
      (∀ i ∉ T.erase s, aux_sym_388 (auxDef_7396 m m') (ρ' i)) ∧ ∀ i ∉ T, ρ' i = ρ i := by
  obtain ⟨H, hH, h_step_53716, h_step_39941⟩ := hex
  have hsize : m' * (m' + 1) ≤ (m' + 1) ^ (m' + 1) := by
    rcases Nat.eq_zero_or_pos m' with rfl | hm
    · simp
    · calc m' * (m' + 1) ≤ (m' + 1) ^ 2 := by nlinarith
        _ ≤ (m' + 1) ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨H', s, h_step_34113, h0, h1⟩ := h_step_53716.mvpoly_aeval_ne_zero_lem_9 hH h_step_39941 hsize
  set P : MvPolynomial ι ℤ := rename Subtype.val H' with hP
  have hPx : aeval x P = 0 := by rw [hP, aeval_rename]; exact h0
  have hPs : aeval x (pderiv (s : ι) P) ≠ 0 := by
    rw [hP, pderiv_rename Subtype.val_injective, aeval_rename]; exact h1
  have hPl : ∀ l ∉ T, pderiv l P = 0 := by
    intro l hl
    refine pderiv_eq_zero_of_notMem_vars fun aux_sym_6589 => hl ?_
    obtain ⟨t, -, rfl⟩ := mem_vars_rename Subtype.val H' aux_sym_6589
    exact t.2
  have hPb : aux_sym_388 ((m' + 1) ^ (m' + 1)) P := h_step_34113.rename Subtype.val
  have h_step_53037 : (s : ι) ∉ T.erase s := Finset.notMem_erase _ _
  have h_step_47250 : ∀ i ∉ T, Function.update ρ s P i = ρ i := fun i hi =>
    Function.update_of_ne (fun (h : i = s) => hi (h ▸ s.2)) _ _
  have hnotMem : ∀ i ∉ T.erase s, i ≠ (s : ι) → i ∉ T := fun i hi his hT =>
    hi (Finset.mem_erase.mpr ⟨his, hT⟩)
  refine ⟨s, s.2, Function.update ρ s P, ⟨fun i hi => ?_, fun v aux_sym_6589 aux_sym_5181 => ?_⟩, fun i hi => ?_,
    h_step_47250⟩
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact hPx
    · rw [h_step_47250 i (hnotMem i hi his)]; exact hx.1 i (hnotMem i hi his)
  · have hs0 : v s = 0 := by
      have h := aux_sym_5181 s h_step_53037
      rw [Function.update_self, Finset.sum_eq_single (s : ι)] at h
      · exact (mul_eq_zero.mp h).resolve_right hPs
      · intro l _ hl
        by_cases h_step_10141 : l ∈ T
        · rw [aux_sym_6589 l (Finset.mem_erase.mpr ⟨hl, h_step_10141⟩), zero_mul]
        · rw [hPl l h_step_10141, map_zero, mul_zero]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    refine hx.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hls : l = s
      · rw [hls]; exact hs0
      · exact aux_sym_6589 l (Finset.mem_erase.mpr ⟨hls, hl⟩)
    · have h := aux_sym_5181 i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [h_step_47250 i hi] at h
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact aux_sym_388.mono (le_max_right _ _) hPb
    · rw [h_step_47250 i (hnotMem i hi his)]
      exact aux_sym_388.mono (le_max_left _ _) (hρ i (hnotMem i hi his))

end aux_sym_7037

end AuxNs3019.AuxNs4389
