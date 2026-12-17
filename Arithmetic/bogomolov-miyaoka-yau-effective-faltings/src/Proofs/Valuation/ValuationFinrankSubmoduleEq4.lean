import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Submodule.SubmoduleLocalRingAlgHom
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

namespace ValuationFinrankNs3

theorem aux_eq_lem_2543 (x : ℝ≥0) (m : ℤ) : aux_sym_6360 (x ^ m) = m * aux_sym_6360 x := by
  simp [aux_sym_6360, NNReal.coe_zpow, Real.log_zpow]

end ValuationFinrankNs3

theorem aux_lem_2936 : auxDef_783 := by
  intro hC hA hB L Ω F _ _ _ _ _ _ t hb hg C b r hr
  obtain ⟨h_step_50841, -, ⟨r', e, h_step_26873, hli, hinv, aux_sym_8683, -⟩, -, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  have : FiniteDimensional Ω (C.X.R 2 0) := hC.fld_1753 Ω F _
  have aux_sym_8921 : ((2 : ℤ) • C.X.K + 0 : AuxNs84 Ω F).aux_sym_377 = 4 * (aux_sym_2928 Ω F : ℤ) - 4 := by
    rw [add_zero, AuxNs84.aux_lem_9692, hC.fld_1093 Ω F C.X]; ring
  have hdim : finrank Ω (C.X.R 2 0) = r := by
    have h1 := hC.fld_1690 Ω F ((2 : ℤ) • C.X.K + 0) (by rw [aux_sym_8921]; omega)
    rw [aux_sym_8921] at h1
    show finrank Ω (aux_sym_2217 Ω ((2 : ℤ) • C.X.K + 0)) = r
    omega
  have hr' : r' = r := by
    rw [← hdim, ← h_step_26873, finrank_span_eq_card hli, Fintype.card_fin]
  subst hr'
  obtain ⟨g, c, h_step_26496, hon⟩ := (hA.degree L Ω t hb F F F).aux_sym_7831 C.N (C.ν 2) r' e b hli aux_sym_8683
    (by rw [h_step_26873]; exact h_step_50841.1 b)
  obtain ⟨hu, ⟨w, h_step_35341, h_step_45958⟩, -⟩ := (hA.mean L Ω t hb).aux_sym_4795 C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, aux_sym_3619] at h_step_45958; linarith
  have h_step_10860 : ∀ k, e k ∈ C.X.R 2 0 := fun k => h_step_26873 ▸ Submodule.subset_span ⟨k, rfl⟩
  set S : Fin r' → F := fun i => ∑ k, g i k • e k with hS
  have h_step_34360 : ∀ i, S i ∈ C.X.R 2 0 := fun i =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h_step_10860 k)
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := hon.apply i
    rw [h, zero_smul, hon.aux_eq_zero_lem_15] at h1
    exact zero_ne_one h1
  set n : Fin r' → ℤ := fun i => ⌊aux_sym_6360 (b.1 (c i)) / b.aux_sym_303 C.N⌋ with hn
  have hcs : ∀ i, (c i * w ^ (-n i)) • (w ^ n i • S i) = c i • S i := fun i => by
    rw [smul_smul, mul_assoc, ← zpow_add₀ hw0, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨fun i => (w ^ n i) • S i, fun i => c i * w ^ (-n i), ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (h_step_34360 i)
    · have h_step_55727 := hon.lin_indep_lem
      have hle : Submodule.span Ω (Set.range fun i => c i • S i) ≤ C.X.R 2 0 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (h_step_34360 i)
      have heq := Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card h_step_55727, Fintype.card_fin, hdim])
      rw [← heq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show c i • S i ∈ _
      rw [← hcs i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro γ i
    have hfix : ∀ a ∈ C.N.1, γ a = a := fun a ha => γ.commutes ⟨a, ha⟩
    have h_step_38953 : ∀ (a : Ω) (f : F), C.ρ γ (a • f) = γ a • C.ρ γ f := fun a f => by
      rw [Algebra.smul_def, map_mul, C.aux_sym_1933, ← Algebra.smul_def]
    show C.ρ γ (w ^ n i • ∑ k, g i k • e k) = w ^ n i • ∑ k, g i k • e k
    rw [h_step_38953, map_zpow₀, hfix w h_step_35341, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h_step_38953, hfix _ (h_step_26496 i k), hinv γ k]
  · have h3 : (fun i => (c i * w ^ (-n i)) • (w ^ n i • S i)) = fun i => c i • S i := funext hcs
    rw [h3]; exact hon
  · intro i
    have hbc : b.1 (c i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hc0 i)
    have hbw : b.1 w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
    rw [map_mul, map_zpow₀, aux_lem_10854 hbc (zpow_ne_zero _ hbw), ValuationFinrankNs3.aux_eq_lem_2543, h_step_45958]
    have h1 := Int.floor_le (aux_sym_6360 (b.1 (c i)) / b.aux_sym_303 C.N)
    have h2 := Int.lt_floor_add_one (aux_sym_6360 (b.1 (c i)) / b.aux_sym_303 C.N)
    rw [le_div_iff₀ hu] at h1
    rw [div_lt_iff₀ hu] at h2
    simp only [hn]
    push_cast
    constructor <;> nlinarith

end aux_sym_5167.AuxNs6291.AuxNs3879
