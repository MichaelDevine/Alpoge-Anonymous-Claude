import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace SubmoduleLinIndepNs

variable {L K : Type} [Field L] [Field K] [Algebra L K] [AuxNs699 L K]

theorem aux_eq_lem_6336 (hC : AuxNs2638) (P : aux_sym_9762 L K) {a b : K} (ha : a ≠ 0) (hb : P.aux_decl_218 (P.aux_sym_61 a + 1) b) :
    P.aux_sym_61 (a + b) = P.aux_sym_61 a := by
  rcases hb with hb | hb
  · rw [hb, add_zero]
  · by_cases aux_sym_989 : b = 0
    · rw [aux_sym_989, add_zero]
    · exact P.aux_lem_25731 hC ha (by omega)

theorem aux_sym_7358 (hC : AuxNs2638) (h_step_16885 : AuxStruct247) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : aux_sym_9762 L K)
    (h : aux_sym_47 φ P = P) (c : L) (v : K) (aux_sym_6589 : v ≠ 0) (hT : pull X φ v = c • v) :
    c = aux_sym_7321 φ P ^ (P.aux_sym_61 v + 2 * X.K P + 2) := by
  obtain ⟨-, -, hA⟩ := h_step_16885 L K X
  have := ((hA φ φ).2.2.2.2.2.2 P h).2.1 v aux_sym_6589
  rw [hT, Algebra.smul_def, mul_div_assoc, div_self aux_sym_6589, mul_one,
    P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926] at this
  exact this.2

end SubmoduleLinIndepNs

theorem aux_lem_13483 : auxDef_8260 := by
  classical
  intro hC hE h_step_16885 h_step_30401 aux_sym_8794 L K _ _ _ _ X E φ e ζ d s hP P k O hfix h_step_47203 hO
  have hR := (aux_sym_8794 L K X E φ e ζ d s hP).1
  obtain ⟨-, hsup, hind⟩ := hE L K e ζ (pull X φ) (X.R 2 E) hR
  have aux_sym_7047 : ∀ j ∈ O, ∃ v ∈ X.R 2 E, v ≠ 0 ∧ P.aux_sym_61 v + 2 * X.K P + 2 = j ∧
      pull X φ v = ζ ^ (j * k) • v := by
    intro j hj
    obtain ⟨q, hq, aux_sym_2439, h_step_49821⟩ := hO j hj
    rw [← hsup] at hq
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ q).1 hq
    have h_step_16591 : ∀ i, (μ i : K) ∈ X.R 2 E := fun i => (Submodule.mem_inf.1 (μ i).2).1
    have h_step_17212 : ∀ i, pull X φ (μ i) = ζ ^ i • (μ i : K) := fun i =>
      Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 (μ i).2).2
    have hdist : ∀ i ∈ range e, ∀ i' ∈ range e, (μ i : K) ≠ 0 → (μ i' : K) ≠ 0 →
        P.aux_sym_61 (μ i : K) = P.aux_sym_61 (μ i' : K) → i = i' := by
      intro i hi i' hi' h0 h_step_51736 ho
      have e1 := SubmoduleLinIndepNs.aux_sym_7358 hC h_step_16885 X φ P hfix _ _ h0 (h_step_17212 i)
      have e2 := SubmoduleLinIndepNs.aux_sym_7358 hC h_step_16885 X φ P hfix _ _ h_step_51736 (h_step_17212 i')
      rw [ho, ← e2] at e1
      exact hP.prim.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') e1
    have h1 : ∑ i ∈ (range e).filter (fun i => (μ i : K) ≠ 0), (μ i : K) = q :=
      (Finset.sum_filter_of_ne fun x _ hx => hx).trans hμ
    have aux_sym_8036 : ((range e).filter (fun i => (μ i : K) ≠ 0)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.sum_empty] at h1
      exact aux_sym_2439 h1.symm
    obtain ⟨i0, aux_sym_8999, aux_sym_2099⟩ :=
      ((range e).filter (fun i => (μ i : K) ≠ 0)).exists_min_image (fun i => P.aux_sym_61 (μ i : K)) aux_sym_8036
    have hm0 := Finset.mem_filter.1 aux_sym_8999
    have h_step_12352 : P.aux_decl_218 (P.aux_sym_61 (μ i0 : K) + 1)
        (∑ i ∈ ((range e).filter (fun i => (μ i : K) ≠ 0)).erase i0, (μ i : K)) := by
      apply P.sum_mem_of_finset_lem_38 hC.aux_sym_3120
      intro i hi
      obtain ⟨hii, his⟩ := Finset.mem_erase.1 hi
      have hm := Finset.mem_filter.1 his
      right
      have h2 := aux_sym_2099 i his
      have h3 : P.aux_sym_61 (μ i : K) ≠ P.aux_sym_61 (μ i0 : K) := fun h => hii (hdist i hm.1 i0 hm0.1 hm.2 hm0.2 h)
      omega
    have h_step_26621 : P.aux_sym_61 q = P.aux_sym_61 (μ i0 : K) := by
      rw [← h1, ← Finset.add_sum_erase _ _ aux_sym_8999]
      exact SubmoduleLinIndepNs.aux_eq_lem_6336 hC P hm0.2 h_step_12352
    refine ⟨μ i0, h_step_16591 i0, hm0.2, by rw [← h_step_26621]; exact h_step_49821, ?_⟩
    rw [h_step_17212 i0]
    congr 1
    have e1 := SubmoduleLinIndepNs.aux_sym_7358 hC h_step_16885 X φ P hfix _ _ hm0.2 (h_step_17212 i0)
    rw [← h_step_26621, h_step_49821, h_step_47203, zpow_natCast] at e1
    rw [e1, ← pow_mul, mul_comm]
  choose! v h_step_144 aux_sym_10642 hvo h_step_37996 using aux_sym_7047
  have hli : LinearIndependent L (fun j : ↥O => v j) := by
    apply (h_step_30401 L K P).1
    · intro j
      exact aux_sym_10642 j j.2
    · intro a b h
      change P.aux_sym_61 (v a) = P.aux_sym_61 (v b) at h
      have ha := hvo a a.2
      have hb := hvo b b.2
      apply Subtype.ext
      have : ((a : ℕ) : ℤ) = (b : ℕ) := by rw [← ha, ← hb, h]
      exact_mod_cast this
  have := (hind ↥O (fun j : ↥O => v j) (fun j => j * k) hli (fun j => h_step_144 j j.2) (fun j => h_step_37996 j j.2)).1
  exact (Finset.sum_coe_sort O (fun j => ((j * k % e : ℕ) : ℝ) / e)).symm.trans_le this

end aux_sym_5167.AuxNs6291.AuxNs3879
