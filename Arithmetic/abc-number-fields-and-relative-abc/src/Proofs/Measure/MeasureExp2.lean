import Proofs.Measure.MeasureZmodExp4

open MeasureTheory
noncomputable section
namespace aux_sym_5167.E
open aux_sym_4249 aux_sym_4249.AuxNs1028

theorem aux_lem_18888 : auxDef_14147 := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩

theorem aux_lem_11862 (aux_sym_1264 : expDef_17) : expDef_18 := by
  intro σ _ _ Z z π h α γ aux_sym_8036 χ
  have key := aux_sym_1264 Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr aux_sym_8036.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v aux_sym_6589 => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (aux_sym_6589 γ) (abs_nonneg _))
  have e1 : aux_sym_6009 Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β =>
      Z β ω := by
    simp [aux_sym_6009]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) =
      π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key

theorem aux_lem_33137 : auxDef_10093 := by
  intro σ g g' Z
  rfl

theorem aux_lem_1403 (h1 : auxDef_11694) (h2 : auxDef_3383) (h3 : auxDef_7288) (h4 : auxDef_291) (h5 : auxDef_14071)
    (aux_sym_10106 : expDef_66)
    (h7 : expDef_17) (h_step_21241 : finsetDef_286) (h_step_256 : expFinsetSumDef_3) (h_step_42554 : auxDef_1571) (h_step_11541 : finsetDef_353)
    (h12 : auxDef_6988)
    (h13 : auxDef_11133) (h_step_24143 : expSumDef_2) (h_step_8262 : auxDef_9197) (h_step_17156 : zmodFinsetDef_23) (h_step_16774 : zmodDef_196)
    (h_step_36220 : zmodDef_23)
    (h_step_9170 : zmodDef_167) (h_step_41701 : zmodDef_13) (h21 : zmodDef_70) (h_step_11716 : zmodLogDef) (h23 : auxDef_9610) (h_step_43846 : auxDef_7736)
    (h_step_24191 : zmodDef_97)
    (h_step_27729 : zmodDef_189) (h_step_19903 : auxDef_9678) : auxDef_14202 :=
  ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, aux_lem_33137, h_step_11541, h12, h13, h_step_24143, h_step_8262, h_step_17156, h_step_16774, h_step_36220,
      h_step_9170, h_step_41701, h21, h_step_11716, h23, h_step_43846,
    h_step_24191, h_step_27729, aux_lem_18888, aux_lem_11862 h7, h_step_19903⟩

end aux_sym_5167.E
