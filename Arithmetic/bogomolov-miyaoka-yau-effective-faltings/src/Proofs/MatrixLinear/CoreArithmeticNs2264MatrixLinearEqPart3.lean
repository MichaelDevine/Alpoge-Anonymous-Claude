import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem matrix_linear_eq_lem_12782 : IsArtinGaloisEqPred1396 := by
  intro hA hB hM hP hS hc hpo matrix_eq_zero_lem_168 hL hK L Ω F _ _ _ _ _ _ t hb hg C h_eq_hyp_6070 r d₀ d a₀ a hs
  have matrixLinearDef_444 := hA.mean L Ω t hb
  have matrixLinearDef_724 := hA.degree L Ω t hb F F F
  have hI := matrixLinearDef_444.val_fld_2324
  obtain ⟨hν, hh, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨h_le_hyp_2294, -, -⟩ := hM L Ω F t hb hg C
  obtain ⟨hka, hde, -, -⟩ := hP L Ω F t hb hg C
  obtain ⟨sc, polynomial_rings_eq_of_matrix_lem_166⟩ := hc L Ω t hb C.N
  obtain ⟨core_arithmetic_eq_lem_15176, -, ⟨f, hf, hft⟩, ⟨e, he⟩, hj⟩ := matrix_eq_zero_lem_168 L Ω F t hb hg C r d₀ d a₀ a hs
  obtain ⟨hi, hj0, -⟩ := hj e he
  have hl := hL L Ω F t hb hg C r d₀ d a₀ a hs h_eq_hyp_6070 e he
  obtain ⟨schemesCurvesDef_666, mv, -, -⟩ := matrixLinearDef_724.basis (C.ν 2) _ e (he ▸ hν) hi
  rw [he] at mv
  obtain ⟨sj, matrix_linear_mem_of_norm_lem_8⟩ := matrixLinearDef_444.product _ hj0
  have lin : ∀ (x y : ℝ) (φ ψ : ArtinGaloisDefsNs6 L t → ℝ), ConvexMeasureNs18 φ → ConvexMeasureNs18 ψ →
      ConvexMeasureNs18 (fun b => x * φ b + y * ψ b) ∧ integrable_integral_eq_of_tendsto_lem (fun b => x * φ b + y * ψ b) = x * integrable_integral_eq_of_tendsto_lem φ + y * integrable_integral_eq_of_tendsto_lem ψ := by
    intro x y φ ψ h1 h2
    refine ⟨matrixLinearDef_444.map₂ (fun u v => x * u + y * v) φ ψ (by simp) h1 h2, ?_⟩
    rw [← hI.smul x φ h1, ← hI.smul y ψ h2]
    exact hI.add (x • φ) (y • ψ) (matrixLinearDef_444.map₂ (fun u _ => x * u) φ φ (by simp) h1 h1)
      (matrixLinearDef_444.map₂ (fun u _ => y * u) ψ ψ (by simp) h2 h2)
  obtain ⟨s1, m1⟩ := lin 1 (-1) _ _ schemesCurvesDef_666 sj
  obtain ⟨s2, log_sum_prod_exists_lem⟩ := lin 1 (-1) _ _ s1 sc
  have e2 : (fun b => 1 * (1 * matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν 2 b) e) + -1 * matrixLinearDef_900 (b.1 (matrix_linear_eq_lem_128 C.X a₀ a e))) + -1 * abelianHeightsDef_12 C.N b) =
      defect C a₀ a e := by
    funext b
    simp only [defect]
    ring
  rw [e2] at s2 log_sum_prod_exists_lem
  rw [m1, ← mv, matrix_linear_mem_of_norm_lem_8, polynomial_rings_eq_of_matrix_lem_166] at log_sum_prod_exists_lem
  have slope := hS L Ω F t hb hg C (le_trans (by norm_num) h_eq_hyp_6070) core_arithmetic_eq_lem_15176 _ s2 fun b => (hl b).1
  have hk : C.matrixLinearDef_800 = 12 * ((submoduleDef_78 (C.ν 2) (C.X.R 2 0) + C.deriv_eq_zero_lem) / 13) - C.deriv_eq_zero_lem := rfl
  have hd : integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => delta L C.X b.1) = C.deriv_eq_zero_lem := rfl
  obtain ⟨sd, finrankDef_12⟩ := matrixLinearDef_724.drop_eq _ _ _ hν hh
  obtain ⟨witt_subspace_eq_lem_2272, abelian_heights_eq_lem_2914⟩ := lin (2000 * 10 ^ 12) (-4000) _ _ h_le_hyp_2294 s2
  have h3 := hI.mono matrixLinearDef_444.both sd witt_subspace_eq_lem_2272 fun b => ((hl b).2.1).trans (le_of_eq (by ring))
  obtain ⟨witt_subspace_eq_lem_3180, val_fld_1812⟩ := lin (10 ^ 12) (-1) _ _ h_le_hyp_2294 s2
  obtain ⟨witt_subspace_le_lem_560, val_fld_5106⟩ := lin 1 1 _ _ sc witt_subspace_eq_lem_3180
  have h5 := hK L Ω F t hb (C.hat 2) _ f _ hh hft witt_subspace_le_lem_560 fun b v core_arithmetic_eq_lem_15176 => by
    rw [hf v core_arithmetic_eq_lem_15176]
    refine ((hl b).2.2 v core_arithmetic_eq_lem_15176).trans (mul_le_mul (le_of_eq ?_) (by exact_mod_cast (hle b v core_arithmetic_eq_lem_15176).1) (by positivity)
      (by positivity))
    congr 1
    ring
  have hW : Submodule.span Ω {q | q ∈ C.X.R 2 0 ∧ sumDef_80 C.X a₀ q = 0} = C.X.R 2 0 ⊓ LinearMap.ker f := by
    rw [← Submodule.span_eq (C.X.R 2 0 ⊓ LinearMap.ker f)]
    congr 1
    ext q
    exact and_congr_right fun hq => by simp [hf q hq]
  rw [abelian_heights_eq_lem_2914, hd, ← finrankDef_12] at h3
  rw [val_fld_5106, val_fld_1812, polynomial_rings_eq_of_matrix_lem_166, hd] at h5
  rw [hW]
  refine ⟨by linarith, by linarith, by linarith, fun b i q hq h0 => ?_⟩
  obtain ⟨-, ⟨w, hw, hwu⟩, -⟩ := matrixLinearDef_444.deriv_norm_eventually_lem C.N b
  simpa [h0] using (hpo L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu q hq).2 i

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
