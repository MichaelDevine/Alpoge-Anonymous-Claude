module
public import Proofs.WittSubspace.CurveReductionCoreArithmeticLe
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart3
public import Proofs.WittSubspace.CurveReductionInfPlaceFin

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω ψ φ : Type}

theorem ArtinGaloisNs388.artin_galois_exists_lem_932 [Finite ψ] [Finite φ] (h_step_hyp_56518 : IsMvpolyPolyInfPlaceExistsPred2) (hs : s.MatrixLinearNs220)
    (V : ArtinGaloisNs388 hT s d Ω) (c : CoreArithmeticNs2900 s ψ φ) (hp : c.power = s.artinGaloisDef_754)
    (hc : ∀ i, c.lines i = ArtinGaloisNs1470.primeSpectrumAbsDef (c.val_fld_848 i)) {δ : ℝ} (hδ : 0 < δ)
    (F : ∀ o, (V.C o).ArtinGaloisNs3190 c (V.lam o) (δ * V.J o)) : ∃ ρ > (0 : ℝ), ∀ o, ρ * V.J o < (V.X o).size := by
  classical
  obtain ⟨t, ht⟩ := V.artin_galois_prop_lem_2664 hs c hp hδ F
  have hg : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have hK : (0 : ℝ) < 32 * (8 * s.σ.g - 8 : ℕ) := by positivity
  obtain ⟨ρ₀, h_le_hyp_2296, H⟩ := CoreArithmeticNs2456.inf_place_fin_place_exists_of_finrank_lem (F := fun o => (V.X o).F) (J := V.J) h_step_hyp_56518 hT
    (fun o => (V.X o).finrank_eq) V.matrix_linear_le_lem_14 c t (fun o => (ht o).1) (div_pos hδ hK)
  set M : ℝ := max 1 (Real.log s.cardDef_106) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have h_lt_hyp_2154 : 0 < M := lt_of_lt_of_le one_pos hM1
  refine ⟨ρ₀ / M, div_pos h_le_hyp_2296 h_lt_hyp_2154, fun o => ?_⟩
  by_contra hlt'
  have hlt := not_lt.mp hlt'
  have matrix_eq_zero_lem_168 : 1 ≤ V.J o := V.matrix_linear_le_lem_14 o
  have hsize : 1 ≤ (V.X o).size := (V.X o).polynomial_rings_le_lem_1932
  have h_le_hyp_4602 : ρ₀ / M * V.J o ≤ ρ₀ * V.J o := by
    gcongr
    exact div_le_self h_le_hyp_2296.le hM1
  have diff_on_diff_exists_lem_8 : Real.log s.cardDef_106 ≤ ρ₀ * V.J o := by
    have h1 : 1 ≤ ρ₀ / M * V.J o := hsize.trans hlt
    have h2 : ρ₀ * V.J o = M * (ρ₀ / M * V.J o) := by field_simp
    rw [h2]
    calc Real.log s.cardDef_106 ≤ M := le_max_right _ _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (ρ₀ / M * V.J o) := by gcongr
  have hm := (ht o).2
  have hf := V.reduced o
  have h_step_hyp_34482 := H o (fun v => .inr ((F o).inf_place_fld_6 v)) (fun w => (F o).prime_spectrum_fld w.maximalIdeal)
    (((V.X o).artin_galois_le_lem_2236.trans hlt).trans h_le_hyp_4602)
    (fun w z hz => by
      have := hm.fin_place_le_of_prime_spectrum_lem (F o) hc hf w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hm.witt_subspace_le_of_inf_place_lem_32 (F o) hc hf v z hz).trans
      ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr diff_on_diff_exists_lem_8)))
  rw [hm.ideal_log_eq_lem (F o)] at h_step_hyp_34482
  have h_eq_hyp_1620 := (F o).wittSubspaceDef_534
  have hd : (1 : ℝ) ≤ d := by
    rw [← (V.X o).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have hnn : 0 ≤ δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by positivity
  have : δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by
    calc δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o = δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by ring
      _ ≤ 1 * (δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ))) := (one_mul _).ge
      _ ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by gcongr
  linarith

end Arithmetic2.CurveReduction
