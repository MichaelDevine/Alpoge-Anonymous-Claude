import Proofs.NumberField.NumberFieldPlaceMatrix2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open scoped Classical

namespace AuxNs2413

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem le_of_place_matrix_lem_6 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ auxDef_3356 M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem aux_ne_zero_lem_16 {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (aux_sym_8036 : ((auxDef_8717 F n).addSubgroupOf G).index ≠ 0) :
    ((auxDef_8717 F n).addSubgroupOf G').index ≠ 0 :=
  fun h => aux_sym_8036 (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem place_det_le_of_matrix_lem (h_step_39981 : AuxNs1205) (hfin : AuxNs2742)
    (h_step_13455 : numberFieldPlaceMatrixDef_9) (h_step_21866 : AuxNs5406) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : AuxNs3334 M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ auxDef_3356 M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = auxDef_3356 M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = placeMatrixFinsetDef_2 M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((auxDef_8717 F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', aux_sym_8036⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((auxDef_8717 F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (aux_ne_zero_lem_16 hle' aux_sym_8036)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ h_step_32713
    obtain ⟨G₁, hG₁⟩ := (h_step_39981 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (h_step_39981 F ι n M Φ {w}).2
    have h₁ := ih (fun v aux_sym_6589 => ho v (Finset.mem_insert_of_mem aux_sym_6589)) G₁ hG₁
    have h₂ := h_step_13455 F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (le_of_place_matrix_lem_6 hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', aux_sym_8036⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG h_step_32713
    have h₃ := h_step_21866 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => le_of_place_matrix_lem_6 hunit v) hG₁ hG₂
      h_step_32713 (aux_ne_zero_lem_16 hle' aux_sym_8036)
    have h₃' : (((auxDef_8717 F n).addSubgroupOf G₁).index : ℝ) *
        ((auxDef_8717 F n).addSubgroupOf G₂).index ≤ ((auxDef_8717 F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end AuxNs2413

open AuxNs2413 in
theorem aux_lem_18300 : AuxNs2413 := by
  intro hden h_step_39981 hfin h_step_13455 h_step_21866 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := h_step_39981 F ι n M Φ T
  obtain ⟨N, hN, h_step_39293⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', aux_sym_8036⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, h_step_6662, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => h_step_39293 a (hG ▸ ha) k)
  refine ⟨L, hdisc, h_step_6662, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := place_det_le_of_matrix_lem h_step_39981 hfin h_step_13455 h_step_21866 hst hunit G hG o T ho G' hG'
    have hmono : (((auxDef_8717 F n).addSubgroupOf G').index : ℝ) ≤
        ((auxDef_8717 F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' aux_sym_8036
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end aux_sym_5167.AuxNs1036
