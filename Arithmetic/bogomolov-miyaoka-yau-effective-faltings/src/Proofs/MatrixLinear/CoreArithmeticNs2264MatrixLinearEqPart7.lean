import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace MatrixLinearNs2410

variable {L K : Type} [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K]

theorem matrix_linear_eq_lem_5322 (hC : LinearRecurrenceNs64) (P : Place L K) {a b : K} (ha : a ≠ 0) (hb : P.suppSumProdDef (P.nat_deg_exists_lem a + 1) b) :
    P.nat_deg_exists_lem (a + b) = P.nat_deg_exists_lem a := by
  rcases hb with hb | hb
  · rw [hb, add_zero]
  · by_cases polynomial_rings_eq_lem_496 : b = 0
    · rw [polynomial_rings_eq_lem_496, add_zero]
    · exact P.core_arithmetic_eq_lem_19856 hC ha (by omega)

theorem norm_le_of_matrix_abs_lem_2 (hC : LinearRecurrenceNs64) (h_step_hyp_19088 : ConvexMeasureNs1594) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : Place L K)
    (h : arithmeticAction φ P = P) (c : L) (v : K) (core_arithmetic_eq_lem_15176 : v ≠ 0) (hT : pull X φ v = c • v) :
    c = IsAbsExistsPred256 φ P ^ (P.nat_deg_exists_lem v + 2 * X.K P + 2) := by
  obtain ⟨-, -, hA⟩ := h_step_hyp_19088 L K X
  have := ((hA φ φ).2.2.2.2.2.2 P h).2.1 v core_arithmetic_eq_lem_15176
  rw [hT, Algebra.smul_def, mul_div_assoc, div_self core_arithmetic_eq_lem_15176, mul_one,
    P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816] at this
  exact this.2

end MatrixLinearNs2410

theorem matrix_linear_eq_lem_5684 : IsMatrixLinearEqPred1144 := by
  classical
  intro hC hE h_step_hyp_19088 h_step_hyp_34482 zmodDef_324 L K _ _ _ _ X E φ e ζ d s hP P k O hfix h_step_hyp_53306 hO
  have hR := (zmodDef_324 L K X E φ e ζ d s hP).1
  obtain ⟨-, hsup, hind⟩ := hE L K e ζ (pull X φ) (X.R 2 E) hR
  have abelianHeightsDef_556 : ∀ j ∈ O, ∃ v ∈ X.R 2 E, v ≠ 0 ∧ P.nat_deg_exists_lem v + 2 * X.K P + 2 = j ∧
      pull X φ v = ζ ^ (j * k) • v := by
    intro j hj
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442, h_step_hyp_56282⟩ := hO j hj
    rw [← hsup] at hq
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ q).1 hq
    have h_step_hyp_18784 : ∀ i, (μ i : K) ∈ X.R 2 E := fun i => (Submodule.mem_inf.1 (μ i).2).1
    have h_step_hyp_19450 : ∀ i, pull X φ (μ i) = ζ ^ i • (μ i : K) := fun i =>
      Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 (μ i).2).2
    have hdist : ∀ i ∈ range e, ∀ i' ∈ range e, (μ i : K) ≠ 0 → (μ i' : K) ≠ 0 →
        P.nat_deg_exists_lem (μ i : K) = P.nat_deg_exists_lem (μ i' : K) → i = i' := by
      intro i hi i' hi' h0 h_deriv_hyp_28 ho
      have e1 := MatrixLinearNs2410.norm_le_of_matrix_abs_lem_2 hC h_step_hyp_19088 X φ P hfix _ _ h0 (h_step_hyp_19450 i)
      have e2 := MatrixLinearNs2410.norm_le_of_matrix_abs_lem_2 hC h_step_hyp_19088 X φ P hfix _ _ h_deriv_hyp_28 (h_step_hyp_19450 i')
      rw [ho, ← e2] at e1
      exact hP.prim.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') e1
    have h1 : ∑ i ∈ (range e).filter (fun i => (μ i : K) ≠ 0), (μ i : K) = q :=
      (Finset.sum_filter_of_ne fun x _ hx => hx).trans hμ
    have coeff_ne_zero_of_val_lem : ((range e).filter (fun i => (μ i : K) ≠ 0)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.sum_empty] at h1
      exact polynomial_rings_eq_lem_1442 h1.symm
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390, artin_galois_exists_of_submodule_matrix_lem⟩ :=
      ((range e).filter (fun i => (μ i : K) ≠ 0)).exists_min_image (fun i => P.nat_deg_exists_lem (μ i : K)) coeff_ne_zero_of_val_lem
    have hm0 := Finset.mem_filter.1 matrix_linear_eq_zero_lem_1390
    have h_prod_mem_hyp_4 : P.suppSumProdDef (P.nat_deg_exists_lem (μ i0 : K) + 1)
        (∑ i ∈ ((range e).filter (fun i => (μ i : K) ≠ 0)).erase i0, (μ i : K)) := by
      apply P.sum_mem_lem_1008 hC.artinGaloisDef_482
      intro i hi
      obtain ⟨hii, his⟩ := Finset.mem_erase.1 hi
      have hm := Finset.mem_filter.1 his
      right
      have h2 := artin_galois_exists_of_submodule_matrix_lem i his
      have h3 : P.nat_deg_exists_lem (μ i : K) ≠ P.nat_deg_exists_lem (μ i0 : K) := fun h => hii (hdist i hm.1 i0 hm0.1 hm.2 hm0.2 h)
      omega
    have h_step_hyp_30152 : P.nat_deg_exists_lem q = P.nat_deg_exists_lem (μ i0 : K) := by
      rw [← h1, ← Finset.add_sum_erase _ _ matrix_linear_eq_zero_lem_1390]
      exact MatrixLinearNs2410.matrix_linear_eq_lem_5322 hC P hm0.2 h_prod_mem_hyp_4
    refine ⟨μ i0, h_step_hyp_18784 i0, hm0.2, by rw [← h_step_hyp_30152]; exact h_step_hyp_56282, ?_⟩
    rw [h_step_hyp_19450 i0]
    congr 1
    have e1 := MatrixLinearNs2410.norm_le_of_matrix_abs_lem_2 hC h_step_hyp_19088 X φ P hfix _ _ hm0.2 (h_step_hyp_19450 i0)
    rw [← h_step_hyp_30152, h_step_hyp_56282, h_step_hyp_53306, zpow_natCast] at e1
    rw [e1, ← pow_mul, mul_comm]
  choose! v h_step_hyp_192 abs_sum_le_lem_246 hvo h_step_hyp_43026 using abelianHeightsDef_556
  have hli : LinearIndependent L (fun j : ↥O => v j) := by
    apply (h_step_hyp_34482 L K P).1
    · intro j
      exact abs_sum_le_lem_246 j j.2
    · intro a b h
      change P.nat_deg_exists_lem (v a) = P.nat_deg_exists_lem (v b) at h
      have ha := hvo a a.2
      have hb := hvo b b.2
      apply Subtype.ext
      have : ((a : ℕ) : ℤ) = (b : ℕ) := by rw [← ha, ← hb, h]
      exact_mod_cast this
  have := (hind ↥O (fun j : ↥O => v j) (fun j => j * k) hli (fun j => h_step_hyp_192 j j.2) (fun j => h_step_hyp_43026 j j.2)).1
  exact (Finset.sum_coe_sort O (fun j => ((j * k % e : ℕ) : ℝ) / e)).symm.trans_le this

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
