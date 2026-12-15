import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.MatrixLinearNs1626Submodule292

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module
open scoped Classical

theorem matrix_linear_eq_lem_3060 : IsArtinGaloisEqPred710 := by
  intro hL k F _ _ _ _ U E E₀ hU hdim
  have : IsAlgClosed k := MatrixLinearNs232.val_fld_182 (k := k) (F := F)
  have hbot : ¬ U ≤ ⊥ := by
    intro h
    rw [le_bot_iff] at h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨s', h_step_hyp_18478, h_mvpoly_poly_ne_zero_hyp_22, h_step_hyp_3502⟩ := MatrixLinearNs1626.mvpoly_poly_eq_zero_lem_108 hL hU E.support ⊥ hbot
  rw [Submodule.mem_bot] at h_mvpoly_poly_ne_zero_hyp_22
  have hTfin : {P : Place k F | P.nat_deg_exists_lem s' ≠ -E P}.Finite := by
    apply ((hL.val_fld_6160 k F s' h_mvpoly_poly_ne_zero_hyp_22).union E.support.finite_toSet).subset
    intro P hP
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h hP
    exact hP (by rw [h.1, h.2, neg_zero])
  have h_mem_hyp_2074 : ¬ U ≤ Submodule.span k {s'} := by
    intro h
    have h1 := Submodule.finrank_mono h
    rw [finrank_span_singleton h_mvpoly_poly_ne_zero_hyp_22] at h1
    omega
  obtain ⟨s₀, h_step_hyp_4004, hs₀s, h_step_hyp_13494⟩ := MatrixLinearNs1626.mvpoly_poly_eq_zero_lem_108 hL hU hTfin.toFinset _ h_mem_hyp_2074
  have h_ne_zero_hyp_1324 : s₀ ≠ 0 := fun h => hs₀s (h ▸ Submodule.zero_mem _)
  obtain ⟨f, hf⟩ : ∃ f, f = s₀ / s' := ⟨_, rfl⟩
  have hnc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    apply hs₀s
    have h_step_hyp_43330 : s₀ = c • s' := by rw [Algebra.smul_def, ← hc, hf, div_mul_cancel₀ _ h_mvpoly_poly_ne_zero_hyp_22]
    rw [h_step_hyp_43330]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self s')
  obtain ⟨D, hD⟩ := hL.val_fld_2444 k F f hnc
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Frame k F, Φ.D = D := ⟨⟨f, D, hD⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := k)).exists_notMem_finset
    ((E.support ∪ E₀.support ∪ Φ.K.support).image fun P => P.val f)
  obtain ⟨s, hs⟩ : ∃ s, s = s₀ - c • s' := ⟨_, rfl⟩
  have h_ne_zero_hyp_718 : f - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hss : s = s' * (f - algebraMap k F c) := by
    rw [hs, hf, Algebra.smul_def]
    field_simp
  have hs0 : s ≠ 0 := by
    rw [hss]
    exact mul_ne_zero h_mvpoly_poly_ne_zero_hyp_22 h_ne_zero_hyp_718
  have matrix_linear_exists_lem_288 : ∀ P : Place k F, P.nat_deg_exists_lem s + E P = 0 ∨
      (P.nat_deg_exists_lem s + E P = 1 ∧ E P = 0 ∧ E₀ P = 0 ∧ P.nat_deg_exists_lem s' = 0) := by
    intro P
    have h_step_hyp_45862 : P.suppSumProdDef (-E P) s' := (hL.val_fld_2362 k F E s').1 (hU.1 h_step_hyp_18478) P
    have h_step_hyp_3402 : P.suppSumProdDef (-E P) s₀ := (hL.val_fld_2362 k F E s₀).1 (hU.1 h_step_hyp_4004) P
    by_cases hT : P.nat_deg_exists_lem s' = -E P
    · have hinv : P.suppSumProdDef (E P) s'⁻¹ :=
        Or.inr (by rw [P.artin_galois_eq_lem_9850 hL.val_eq_lem_308 h_mvpoly_poly_ne_zero_hyp_22, hT, neg_neg])
      have hfge : P.suppSumProdDef 0 f := by
        have h := P.matrix_linear_le_lem_176 hL.val_eq_lem_308 h_step_hyp_3402 hinv
        rw [hf, div_eq_mul_inv]
        simpa using h
      have h_step_hyp_31724 : P.nat_deg_exists_lem s = -E P + P.nat_deg_exists_lem (f - algebraMap k F c) := by
        rw [hss, hL.val_eq_lem_308 k F P _ _ h_mvpoly_poly_ne_zero_hyp_22 h_ne_zero_hyp_718, hT]
      by_cases h_exp_le_hyp_16 : P.val f = c
      · right
        have hnot : P ∉ E.support ∪ E₀.support ∪ Φ.K.support :=
          fun hm => hc (Finset.mem_image.mpr ⟨P, hm, h_exp_le_hyp_16⟩)
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        obtain ⟨⟨hE, h_step_hyp_40588⟩, hK⟩ := hnot
        have h1 : 1 ≤ P.nat_deg_exists_lem (f - algebraMap k F c) := by
          rcases P.matrix_linear_prop_lem_254 hL.val_fld_4816 hfge with h | h
          · rw [h_exp_le_hyp_16] at h
            exact absurd h h_ne_zero_hyp_718
          · rwa [h_exp_le_hyp_16] at h
        have hD1 : Φ.D (f - algebraMap k F c) = 1 := by
          rw [hΦ, map_sub, hD, Derivation.map_algebraMap, sub_zero]
        have h2 := MatrixLinearNs1626.matrix_linear_eq_lem_7530 hL Φ P h_ne_zero_hyp_718 hD1 h1 hK
        exact ⟨by omega, hE, h_step_hyp_40588, by omega⟩
      · left
        have hsplit : f - algebraMap k F c =
            algebraMap k F (P.val f - c) + (f - algebraMap k F (P.val f)) := by
          rw [map_sub]
          ring
        have h_ne_zero_hyp_144 : P.val f - c ≠ 0 := sub_ne_zero.mpr h_exp_le_hyp_16
        have h2 := (MatrixLinearNs1626.matrix_linear_ne_zero_lem_504 hL P (n := 0) ((map_ne_zero _).mpr h_ne_zero_hyp_144)
          (hL.val_fld_270 k F P _ h_ne_zero_hyp_144) (by simpa using P.matrix_linear_prop_lem_254 hL.val_fld_4816 hfge)).2
        rw [← hsplit] at h2
        omega
    · left
      have hP : P ∈ hTfin.toFinset := by simpa using hT
      have h0 := h_step_hyp_13494 P hP
      have h' : P.suppSumProdDef (-E P + 1) s' := by
        rcases h_step_hyp_45862 with h | h
        · exact absurd h h_mvpoly_poly_ne_zero_hyp_22
        · exact Or.inr (by omega)
      have hgt : P.suppSumProdDef (-E P + 1) (-(c • s')) := by
        apply P.matrix_linear_eq_lem_9004 hL.val_eq_lem_308
        rw [Algebra.smul_def]
        simpa using P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (P.artin_galois_eq_lem_1500 hL.val_fld_270 c) h'
      have h2 := (MatrixLinearNs1626.matrix_linear_ne_zero_lem_504 hL P h_ne_zero_hyp_1324 h0 hgt).2
      rw [hs, sub_eq_add_neg, h2]
      omega
  have log_height_le_lem_26 : ∀ P, core_arithmetic_eq_lem_300 k s P = P.nat_deg_exists_lem s := supp_eq_lem hL.val_fld_6160 hs0
  refine ⟨s, ?_, s', h_step_hyp_18478, (core_arithmetic_eq_lem_300 k s + E).support, hs0, h_mvpoly_poly_ne_zero_hyp_22, ?_, ?_⟩
  · rw [hs]
    exact U.sub_mem h_step_hyp_4004 (U.smul_mem c h_step_hyp_18478)
  · have IsPolyCoeffNatDegLePred6 : (core_arithmetic_eq_lem_300 k s + E).deg_ne_lem = E.deg_ne_lem := by
      rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, hL.val_fld_6542 k F s hs0, zero_add]
    rw [← IsPolyCoeffNatDegLePred6, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, log_height_le_lem_26] at hP
    simp only [Pi.add_apply, log_height_le_lem_26]
    rcases matrix_linear_exists_lem_288 P with h | h
    · exact absurd h hP
    · exact h.1.symm
  · intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, log_height_le_lem_26] at hP
    rcases matrix_linear_exists_lem_288 P with h | h
    · exact absurd h hP
    · exact ⟨h.2.2.1, by omega, h.2.2.2⟩

end Arithmetic2.CoreArithmeticNs3662.Pair
