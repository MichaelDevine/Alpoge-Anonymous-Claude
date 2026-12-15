import Proofs.ArtinGalois.PairBirational
import Proofs.ArtinGalois.MatrixLinearNs2432ArtinGaloisMem

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module IntermediateField MatrixLinearNs2432
open scoped NNReal

theorem artin_galois_eq_lem_902 : IsArtinGaloisEqPred602 := by
  intro hA h_step_hyp_29660 h_step_hyp_5954 h_step_hyp_17296 h_step_hyp_26900
  unfold IsFinrankSubmoduleNeZeroPred IsMatrixLinearPropPred82
  intro L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  obtain ⟨h_le_hyp_13486, h_step_hyp_54218, h_step_hyp_45570, h_step_hyp_20444, h_step_hyp_24406, h_step_hyp_48968⟩ := h_step_hyp_17296 L Ω t hB N σ V V' r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have h_step_hyp_37360 : ConvexMeasureNs18 (IsMatrixLinearMemPred78 N σ) := (h_step_hyp_29660 L Ω t hB N).1 σ hT.core_arithmetic_exists_lem_1016
  obtain ⟨N', hNN', -, hG⟩ := hM.level N ∅
  obtain ⟨h_eq_zero_hyp_88, h_step_hyp_50886⟩ := h_step_hyp_48968 N' hNN' hG
  have hσ : ∀ c ∈ N.1, σ c ∈ N'.1 := fun c hc => artin_galois_mem_of_galois_lem_8 hNN' hG σ hc
  have hloc := h_step_hyp_26900 L Ω t hB N σ V V' r j ν ν' e hT
  have MvpolyPolyStruct142 := hA.degree L Ω t hB (V × V') V V
  have IsArtinGaloisEqPred1122 := hA.degree L Ω t hB V V' V
  have h_deg_eq_hyp_6 := hA.degree L Ω t hB V' V V
  have hμ : MatrixLinearLocalNs (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) ∧
      submoduleDef_78 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) =
        submoduleDef_78 ν (.span Ω (Set.range e)) + submoduleDef_78 ν' (.span Ω (Set.range (j ∘ e))) :=
    IsArtinGaloisEqPred1122.prod ν ν' _ _ hT.val_fld_1726 h_step_hyp_54218
  have hP : MatrixLinearLocalNs (matrixLinearDef_206 N σ j ν ν' e) (both Ω j e) := by
    refine ⟨fun b => (hloc b).2.1, N', r + r, sumDef_328 j e, submodule_eq_lem_268 j e,
      artin_galois_prop_of_lin_indep_submodule_lem_2 hNN' hσ hT.mvpoly_poly_eq_lem_416 hT.ind h_le_hyp_13486 h_eq_zero_hyp_88 h_step_hyp_50886 fun b => (hloc b).1, ?_⟩
    obtain ⟨-, -, -, h₁⟩ := IsArtinGaloisEqPred1122.basis ν r e hT.val_fld_1726 hT.ind
    obtain ⟨-, -, -, h₂⟩ := h_deg_eq_hyp_6.basis ν' r (j ∘ e) h_step_hyp_54218 h_le_hyp_13486
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (hM.both _ _ h₁ h₂) h_step_hyp_37360.2
    refine ⟨c, hc, fun b hb => ?_⟩
    obtain ⟨⟨hb₁, hb₂⟩, h_ideal_exists_hyp⟩ := hp b hb
    refine (matrix_linear_eq_lem_5114 hb₁ hb₂).congr fun p hp => ?_
    rw [submodule_eq_lem_268] at hp
    obtain ⟨-, -, -, hle⟩ := hloc b
    refine le_antisymm (hle p hp).1 ?_
    have h := (hle p hp).2
    rw [h_ideal_exists_hyp, neg_zero, Real.exp_zero, one_mul] at h
    exact_mod_cast h
  have h_step_hyp_35236 : (fun b => drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (matrixLinearDef_206 N σ j ν ν' e b) (both Ω j e)) =
      fun b => (r : ℝ) * IsMatrixLinearMemPred78 N σ b := funext fun b => (hloc b).2.2.1
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : integrable_integral_eq_of_tendsto_lem (fun b => (r : ℝ) * IsMatrixLinearMemPred78 N σ b) = r * integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N σ) :=
    hM.val_fld_2324.smul (r : ℝ) _ h_step_hyp_37360
  have hde := (MvpolyPolyStruct142.drop_eq _ _ _ hμ.1 hP).2
  rw [h_step_hyp_35236] at hde
  refine ⟨hP, by linarith [hμ.2], ?_⟩
  intro J matrix_eq_zero_lem_168 a ha
  have h_eq_hyp_3220 := MvpolyPolyStruct142.sub _ _ J hμ.1 matrix_eq_zero_lem_168
  have h_le_hyp_3272 := MvpolyPolyStruct142.drop_eq _ _ J h_eq_hyp_3220 (MvpolyPolyStruct142.sub _ _ J hP matrix_eq_zero_lem_168)
  have hfb := finrank_eq_of_lin_indep_lem_4 hT.ind h_le_hyp_13486
  have matrix_linear_exists_lem_288 : ∀ b, ((finrank Ω J : ℝ) - r) * IsMatrixLinearMemPred78 N σ b ≤
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (matrixLinearDef_206 N σ j ν ν' e b) J := by
    intro b
    obtain ⟨-, h_step_hyp_7594, hdb, hle⟩ := hloc b
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = Real.exp (-IsMatrixLinearMemPred78 N σ b) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
    have hc0 : 0 < c := by
      rw [← NNReal.coe_pos, hc]
      exact Real.exp_pos _
    have hlg : matrixLinearDef_900 c = IsMatrixLinearMemPred78 N σ b := by simp only [matrixLinearDef_900, hc, Real.log_exp, neg_neg]
    have hcle : ∀ p ∈ both Ω j e, c * matrixLinearDef_206 N σ j ν ν' e b p ≤ ν b p.1 ⊔ ν' b p.2 := fun p hp => by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hc]
      exact (hle p hp).2
    have hds := (hA.norm Ω (V × V') V b.1).prop_fld_60 (fun p : V × V' => ν b p.1 ⊔ ν' b p.2)
      (matrixLinearDef_206 N σ j ν ν' e b) (both Ω j e) J c (hμ.1.1 b) h_step_hyp_7594 matrix_eq_zero_lem_168 hc0 hcle
    rw [hdb, hfb, hlg] at hds
    push_cast at hds
    have he1 : ((finrank Ω J : ℝ) - r) * IsMatrixLinearMemPred78 N σ b =
        r * IsMatrixLinearMemPred78 N σ b - ((r : ℝ) + r - finrank Ω J) * IsMatrixLinearMemPred78 N σ b := by ring
    rw [he1]
    exact hds
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs18 fun b => ((finrank Ω J : ℝ) - r) * IsMatrixLinearMemPred78 N σ b :=
    ConvexMeasureNs18.map₂ hM.both (fun x _ => ((finrank Ω J : ℝ) - r) * x) (by simp) h_step_hyp_37360 h_step_hyp_37360
  have hmono := hM.val_fld_2324.mono hM.both mvpoly_poly_supp_mem_lem_114 h_le_hyp_3272.1 matrix_linear_exists_lem_288
  have h_step_hyp_45354 : integrable_integral_eq_of_tendsto_lem (fun b => ((finrank Ω J : ℝ) - r) * IsMatrixLinearMemPred78 N σ b) =
      ((finrank Ω J : ℝ) - r) * integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N σ) :=
    hM.val_fld_2324.smul _ _ h_step_hyp_37360
  have h_eq_hyp_4572 := (h_step_hyp_5954 L Ω t hB (V × V') _ J h_eq_hyp_3220).2.2.1 a fun p hp hp0 => by
    have hpb : p ∈ (Submodule.span Ω (Set.range e)).prod (Submodule.span Ω (Set.range (j ∘ e))) := matrix_eq_zero_lem_168 hp
    obtain ⟨hp1, hp2⟩ := Submodule.mem_prod.mp hpb
    have h_step_hyp_36690 := (MvpolyPolyStruct142.line _ _ p hμ.1 (matrix_eq_zero_lem_168 hp) hp0).1
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp0 (Prod.ext h1 h2)
      have hw : j.symm p.2 ∈ Submodule.span Ω (Set.range e) :=
        (h_step_hyp_20444 _).mpr (by rwa [AddEquiv.apply_symm_apply])
      have hw0 : j.symm p.2 ≠ 0 := fun h => h2 (by simpa using congrArg j h)
      have core_arithmetic_eq_lem_15176 := h_step_hyp_24406 _ hw hw0
      rw [AddEquiv.apply_symm_apply] at core_arithmetic_eq_lem_15176
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 := (h_deg_eq_hyp_6.line ν' _ p.2 h_step_hyp_54218 hp2 h2).1
      have hm := hM.val_fld_2324.mono hM.both h_step_hyp_36690 polynomial_rings_mem_of_mvpoly_poly_lem_170 fun b =>
        log_sum_prod_ne_zero_lem (matrix_linear_lt_of_submodule_lem_2 (h_step_hyp_54218.1 b) hp2 h2) le_sup_right
      exact hm.trans (core_arithmetic_eq_lem_15176.le.trans (ha _ hw hw0))
    · have val_fld_1682 := (IsArtinGaloisEqPred1122.line ν _ p.1 hT.val_fld_1726 hp1 h1).1
      have hm := hM.val_fld_2324.mono hM.both h_step_hyp_36690 val_fld_1682 fun b =>
        log_sum_prod_ne_zero_lem (matrix_linear_lt_of_submodule_lem_2 (hT.val_fld_1726.1 b) hp1 h1) le_sup_left
      exact hm.trans (ha _ hp1 h1)
  linarith [h_le_hyp_3272.2]

end Arithmetic2.CoreArithmeticNs3662.Pair
