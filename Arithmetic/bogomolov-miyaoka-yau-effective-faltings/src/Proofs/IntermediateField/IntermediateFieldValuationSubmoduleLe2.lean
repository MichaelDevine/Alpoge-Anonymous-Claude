import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe3

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs1236

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : AuxNs345 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : aux_sym_3292 L t → V → ℝ≥0} {ν' : aux_sym_3292 L t → V' → ℝ≥0} {e : Fin r → V}

theorem submodule_exp_le_of_lin_indep_lem_2 (h_step_42221 : ValuationNormNnrealStruct) (hG : AuxStruct2) (hbase : AuxNs311 L t) (h_step_50472 : AuxNs6310 N σ j ν ν' e)
    (h_step_45374 : LinearIndependent Ω (j ∘ e)) (b : aux_sym_3292 L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (aux_decl_353 N σ j ν ν' e b) = both Ω j e ∧ AuxNs420 b.1 (aux_sym_1470 N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (aux_sym_1470 N σ j ν ν' e b) (both Ω j e) = r * auxDef_11864 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ aux_sym_1470 N σ j ν ν' e b p ∧
        Real.exp (-auxDef_11864 N σ b) * aux_sym_1470 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have hM := h_step_42221.mean L Ω t hbase
  obtain ⟨H, hH, h_step_2341⟩ := matrix_sum_mem_of_submodule_lem N (h_step_42221.degree L Ω t hbase V V V) b h_step_50472.ind h_step_50472.aux_sym_1762
    (h_step_50472.fld_761.1 b) (h_step_50472.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have aux_sym_6822 := submodule_eq_of_valuation_lin_indep_lem h_step_2341 h_step_50472.ind hfe
  have h_step_15207 := sum_of_nnreal_lem_10 hM h_step_50472 hcol hH h_step_2341
  have h_step_54320 := submodule_eq_of_valuation_lin_indep_lem h_step_15207 h_step_45374 fun i => submodule_mem_lem_2 h_step_50472 (hfe i)
  have aux_sym_10702 : auxDef_11864 N σ b = b.aux_sym_303 N := by
    unfold auxDef_11864
    split_ifs with h
    · rfl
    · exact absurd hcol h
  obtain ⟨-, ⟨w, -, hw⟩, -⟩ := hM.aux_sym_4795 N b
  obtain ⟨h_step_22472, hw1, h_step_40886⟩ := exp_nnreal_lt_lem hM hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at h_step_22472
  have aux_sym_4200 : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-auxDef_11864 N σ b) := by rw [aux_sym_10702, h_step_40886]
  refine submodule_exp_le_of_prod_lem aux_sym_6822 h_step_54320 aux_sym_4200 (by rw [aux_sym_10702, hw])
    (submodule_prod_le_of_sum_lem hG (h_step_42221.norm Ω (V × V') (V × V') b.1) h_step_2341 h_step_15207 hw0 hw1.le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [auxDef_6562, Fin.append_left]
      exact aux_sym_632.mpr (Or.inl ⟨⟨H i, hH i, rfl⟩, rfl, (h_step_2341.apply i).le, (h_step_15207.apply i).le⟩)
    | right i =>
      simp only [auxDef_6562, Fin.append_right]
      refine aux_sym_632.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [AuxNs3290.smul h_step_2341 w (Submodule.subset_span ⟨i, rfl⟩), h_step_2341.apply i, h_step_15207.aux_eq_zero_lem_15, mul_one,
        max_eq_left zero_le, aux_sym_4200]
  · rw [aux_sym_6822, h_step_54320]
    exact aux_subset_lem_110 h_step_50472 b
  · intro p hp
    rcases aux_sym_632.mp hp with ⟨aux_sym_6589, h2, h3, -⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a, haN, ha⟩ := sum_eq_of_matrix_lin_indep_lem N hH h_step_2341.lin_indep_lem aux_sym_6589
      refine ⟨a, fun i => σ (a i), Prod.ext ha ?_, fun i => ?_⟩
      · rw [h2, ha, map_sum]
        exact Finset.sum_congr rfl fun i _ => h_step_50472.aux_sym_1933 _ _
      · have hai : b.1 (a i) ≤ 1 := by
          have := AuxNs3290.aux_le_lem_22 h_step_2341 a i
          rw [← ha] at this
          exact this.trans h3
        refine ⟨(hcol _ (haN i)).trans_le hai, ?_⟩
        rw [Valuation.map_sub_swap]
        exact aux_le_lem_902 hM hcol hw (haN i) hai
    · have hs : ν b p.1 ⊔ ν' b p.2 ≤ b.1 w := by
        rw [← aux_sym_4200] at h3
        exact_mod_cast h3
      exact sum_le_of_submodule_nnreal_lem h_step_2341 h_step_15207 (aux_sym_6822 ▸ h1) (h_step_54320 ▸ h2) hs hw1.le

theorem submodule_exp_le_of_lin_indep_lem (h_step_42221 : ValuationNormNnrealStruct) (hG : AuxStruct2) (hbase : AuxNs311 L t) (h_step_50472 : AuxNs6310 N σ j ν ν' e)
    (h_step_45374 : LinearIndependent Ω (j ∘ e)) (h_step_50841 : AuxNs1126 ν' (Submodule.span Ω (Set.range (j ∘ e))))
    (b : aux_sym_3292 L t) (hcol : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (aux_decl_353 N σ j ν ν' e b) = both Ω j e ∧ AuxNs420 b.1 (aux_sym_1470 N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (aux_sym_1470 N σ j ν ν' e b) (both Ω j e) = r * auxDef_11864 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ aux_sym_1470 N σ j ν ν' e b p ∧
        Real.exp (-auxDef_11864 N σ b) * aux_sym_1470 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  obtain ⟨H, -, h_step_2341⟩ := matrix_sum_mem_of_submodule_lem N (h_step_42221.degree L Ω t hbase V V V) b h_step_50472.ind h_step_50472.aux_sym_1762
    (h_step_50472.fld_761.1 b) (h_step_50472.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have aux_sym_6822 := submodule_eq_of_valuation_lin_indep_lem h_step_2341 h_step_50472.ind hfe
  obtain ⟨s, f', hs, h_step_15207⟩ := h_step_50841.1 b
  have hr : s = r := by
    have h1 := AuxNs420.finrank_eq_lem h_step_15207 hs
    rw [finrank_span_eq_card h_step_45374, Fintype.card_fin] at h1
    exact h1.symm
  subst hr
  have aux_sym_10702 : auxDef_11864 N σ b = 0 := by
    unfold auxDef_11864
    split_ifs with h
    · exact absurd h hcol
    · rfl
  have aux_sym_4200 : ((b.1 1 : ℝ≥0) : ℝ) = Real.exp (-auxDef_11864 N σ b) := by simp [aux_sym_10702]
  refine submodule_exp_le_of_prod_lem aux_sym_6822 hs aux_sym_4200 (by rw [aux_sym_10702, map_one, aux_sym_1385])
    (submodule_prod_le_of_sum_lem hG (h_step_42221.norm Ω (V × V') (V × V') b.1) h_step_2341 h_step_15207 one_ne_zero (map_one b.1).le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [auxDef_6562, Fin.append_left]
      refine aux_sym_632.mpr (Or.inr ⟨hfe i, hs ▸ Submodule.subset_span ⟨i, rfl⟩, ?_⟩)
      rw [h_step_2341.apply i, h_step_15207.apply i, aux_sym_10702]
      simp
    | right i =>
      simp only [auxDef_6562, Fin.append_right]
      refine aux_sym_632.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [one_smul, h_step_2341.apply i, h_step_15207.aux_eq_zero_lem_15, aux_sym_10702]
      simp
  · rw [aux_sym_6822, hs]
    exact aux_subset_lem_110 h_step_50472 b
  · intro p hp
    have hmem := Submodule.mem_prod.mp (aux_subset_lem_110 h_step_50472 b hp)
    have hle : ν b p.1 ⊔ ν' b p.2 ≤ b.1 1 := by
      rw [map_one]
      rcases aux_sym_632.mp hp with ⟨-, -, h3, h4⟩ | ⟨-, -, h3⟩
      · exact max_le h3 h4
      · rw [aux_sym_10702, neg_zero, Real.exp_zero] at h3
        exact_mod_cast h3
    exact sum_le_of_submodule_nnreal_lem h_step_2341 h_step_15207 (aux_sym_6822 ▸ hmem.1) (hs ▸ hmem.2) hle (map_one b.1).le

end aux_sym_5167.AuxNs6291.Pair.AuxNs1236

namespace aux_sym_5167.AuxNs6291.Pair

open AuxNs1236

theorem aux_lem_32847 : auxDef_6196 := by
  intro h_step_42221 hG h_step_15261 L Ω _ _ _ t hbase N σ V V' _ _ _ _ r j ν ν' e h_step_50472 b
  obtain ⟨h_step_45374, h_step_50841, -⟩ := h_step_15261 L Ω t hbase N σ V V' r j ν ν' e h_step_50472
  by_cases hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · exact submodule_exp_le_of_lin_indep_lem_2 h_step_42221 hG hbase h_step_50472 h_step_45374 b hcol
  · exact submodule_exp_le_of_lin_indep_lem h_step_42221 hG hbase h_step_50472 h_step_45374 h_step_50841 b hcol

end aux_sym_5167.AuxNs6291.Pair
