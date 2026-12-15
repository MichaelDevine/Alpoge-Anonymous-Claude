import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix268

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace WittSubspaceNs400

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem witt_subspace_le_of_fin_place_matrix_lem_6 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ coreArithmeticDef_724 M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem witt_subspace_ne_zero_lem {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (coeff_ne_zero_of_val_lem : ((wittSubspaceDef_674 F n).addSubgroupOf G).index ≠ 0) :
    ((wittSubspaceDef_674 F n).addSubgroupOf G').index ≠ 0 :=
  fun h => coeff_ne_zero_of_val_lem (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem fin_place_det_le_of_matrix_lem (h_mem_hyp_3096 : WittSubspaceNs180) (hfin : WittSubspaceNs456)
    (h_prod_hyp_2 : FinPlaceMatrixDetStruct2) (h_step_hyp_24706 : WittSubspaceNs942) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : CoreArithmeticNs1966 M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ coreArithmeticDef_724 M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = coreArithmeticDef_724 M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = finPlaceMatrixDef M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((wittSubspaceDef_674 F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', coeff_ne_zero_of_val_lem⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((wittSubspaceDef_674 F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (witt_subspace_ne_zero_lem hle' coeff_ne_zero_of_val_lem)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ h_le_hyp_9182
    obtain ⟨G₁, hG₁⟩ := (h_mem_hyp_3096 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (h_mem_hyp_3096 F ι n M Φ {w}).2
    have h₁ := ih (fun v core_arithmetic_eq_lem_15176 => ho v (Finset.mem_insert_of_mem core_arithmetic_eq_lem_15176)) G₁ hG₁
    have h₂ := h_prod_hyp_2 F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (witt_subspace_le_of_fin_place_matrix_lem_6 hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', coeff_ne_zero_of_val_lem⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG h_le_hyp_9182
    have h₃ := h_step_hyp_24706 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => witt_subspace_le_of_fin_place_matrix_lem_6 hunit v) hG₁ hG₂
      h_le_hyp_9182 (witt_subspace_ne_zero_lem hle' coeff_ne_zero_of_val_lem)
    have h₃' : (((wittSubspaceDef_674 F n).addSubgroupOf G₁).index : ℝ) *
        ((wittSubspaceDef_674 F n).addSubgroupOf G₂).index ≤ ((wittSubspaceDef_674 F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end WittSubspaceNs400

open WittSubspaceNs400 in
theorem witt_subspace_eq_lem_1964 : WittSubspaceNs400 := by
  intro hden h_mem_hyp_3096 hfin h_prod_hyp_2 h_step_hyp_24706 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := h_mem_hyp_3096 F ι n M Φ T
  obtain ⟨N, hN, h_step_hyp_44490⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', coeff_ne_zero_of_val_lem⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, h_step_hyp_7594, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => h_step_hyp_44490 a (hG ▸ ha) k)
  refine ⟨L, hdisc, h_step_hyp_7594, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := fin_place_det_le_of_matrix_lem h_mem_hyp_3096 hfin h_prod_hyp_2 h_step_hyp_24706 hst hunit G hG o T ho G' hG'
    have hmono : (((wittSubspaceDef_674 F n).addSubgroupOf G').index : ℝ) ≤
        ((wittSubspaceDef_674 F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' coeff_ne_zero_of_val_lem
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end Arithmetic2.FixedDegree
