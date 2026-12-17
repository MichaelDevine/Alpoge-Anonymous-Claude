module
public import Proofs.NumberField.NumberFieldMatrixDetLe12
import all Proofs.NumberField.NumberFieldMatrixFinrankEq23

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem submodule_iff_of_matrix_card_lem {A : Matrix m n F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (auxDef_6454 F J).size (A k l) ≤ G^[i] b) :
    ∃ z : n → n → F, (∀ a l, (auxDef_6454 F J).size (z a l) ≤ G^[i + 7] b) ∧
      ∀ c, A *ᵥ c = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  classical
  obtain ⟨t, hli, hcol⟩ := lin_indep_finset_eq_of_matrix_lem A
  set B := A.submatrix id ((↑) : t → n)
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hB : ∀ k l, (auxDef_6454 F J).size (B k l) ≤ G^[i] b := fun k l => hA k l
  choose y hy using hcol
  have h_step_41736 : ∀ a l, (auxDef_6454 F J).size (y a l) ≤ G^[i + 5] b := fun a l =>
    le_of_matrix_lin_indep_lem_2 hG ht hB (fun k => hA k a) hli (hy a) l
  refine ⟨fun a => Pi.single a 1 - auxDef_9926 t (y a), fun a l => ?_, fun x => ?_⟩
  · have h1 : (auxDef_6454 F J).size ((Pi.single a (1 : F) : n → F) l) ≤ G^[i + 5] b := by
      by_cases hl : l = a
      · subst hl
        simp
      · simp [hl]
    have h2 : (auxDef_6454 F J).size (auxDef_9926 t (y a) l) ≤ G^[i + 5] b := by
      by_cases hl : l ∈ t
      · simpa [auxDef_9926, hl] using h_step_41736 a ⟨l, hl⟩
      · simp [auxDef_9926, hl]
    exact hG.up ((auxDef_6454 F J).aux_lem_490 hG h1 h2) (by omega)
  constructor
  · intro hx
    have h0 : ∑ a, x a • y a = 0 := mulVec_injective_iff.mpr hli (by
      rw [Matrix.mulVec_sum, Matrix.mulVec_zero, ← hx, sum_eq_of_matrix_lem_48 A]
      simp [Matrix.mulVec_smul, hy])
    have he : ∑ a, x a • auxDef_9926 t (y a) = 0 := by
      funext k
      by_cases hk : k ∈ t
      · simpa [auxDef_9926, hk, Finset.sum_apply] using congr_fun h0 ⟨k, hk⟩
      · simp [auxDef_9926, hk]
    have hx' : x = ∑ a, x a • (Pi.single a 1 - auxDef_9926 t (y a)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, he, sub_zero]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro hx
    have hle : Submodule.span F (Set.range fun a => (Pi.single a 1 - auxDef_9926 t (y a) : n → F)) ≤
        LinearMap.ker A.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp [Matrix.mulVec_sub, eq_of_matrix_finset_lem, hy, B]
    simpa using hle hx

end aux_sym_5167.aux_sym_3096
