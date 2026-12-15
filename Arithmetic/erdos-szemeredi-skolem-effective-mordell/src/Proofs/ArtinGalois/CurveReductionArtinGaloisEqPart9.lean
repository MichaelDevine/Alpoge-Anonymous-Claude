module
public import Proofs.ArtinGalois.CurveReductionDegLe
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart16
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

variable {sp : CoreArithmeticNs226 k L → CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380} {z : L}

theorem ArtinGaloisNs1092.artin_galois_eq_lem_8582 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) (h : R.ArtinGaloisNs20) (hz : R.ArtinGaloisNs92 z) :
    submoduleSuppDef coreArithmeticDef_352 (R.combinatoricsGraphDef_30 z) = (submoduleSuppDef k z).mapDomain sp := by
  classical
  have hzs := hz.isSeparating
  have hzb := hz.val_fld_4008
  refine artin_galois_eq_of_deg_lem_12 (fun Q => ?_) ?_
  swap
  · rw [deg_le_lem, (deg_eq_lem_46 hzs).1, (deg_eq_lem_46 hzb).1, h.finrank_mem_lem_8]
  obtain ⟨x, hx⟩ := h.prop_fld_1206
  obtain ⟨t, ht, h_step_hyp_45786⟩ : ∃ t, R.ArtinGaloisNs1984 t ∧ Q.1 (R.combinatoricsGraphDef_30 t) ≤ 1 := by
    rcases le_total (Q.1 (R.combinatoricsGraphDef_30 x)) 1 with hle | hle
    · exact ⟨x, hx, hle⟩
    · refine ⟨x⁻¹, hx.core_arithmetic_eq_lem_90, ?_⟩
      rw [artin_galois_eq_zero_lem_860, map_inv₀]
      exact inv_le_one_of_one_le₀ hle
  obtain ⟨m₀, hm₀⟩ := artin_galois_exists_lem_156 ht.transcendental h_step_hyp_45786
  obtain ⟨m₁, hm₁⟩ := ht.artin_galois_exists_lem_320 h.finrank_mem_lem_8
  obtain ⟨b, hbL, polynomial_rings_eq_lem_496, h_eq_hyp_9456, -⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) ∅
  obtain ⟨a, h_lt_hyp_154, h_step_hyp_27878, hab⟩ := hm₁ (max m₀ m₁) (le_max_right _ _) b hbL
  set m := max m₀ m₁
  have hE : (0 : CoreArithmeticNs1746 k L) ≤ m • (val_iff_lem_160 k t)⁻ := nsmul_nonneg (negPart_nonneg _) m
  have hd := mvpoly_poly_submodule_exists_lem_6 _ _ (artin_galois_mem_lem_532 hzs hE h_lt_hyp_154)
  rw [hz.prop_fld_2248 a h_step_hyp_27878, hab] at hd
  obtain ⟨core_arithmetic_exists_lem_828, h_step_hyp_3190⟩ := artin_galois_ne_zero_lem_504 hzb h_eq_hyp_9456
  have hQ := (artin_galois_iff_lem_798 core_arithmetic_exists_lem_828).1 hd Q
  rw [h_step_hyp_3190] at hQ
  have h_step_hyp_59630 : ((2 • m • (val_iff_lem_160 k t)⁻).mapDomain sp) Q = 0 := by
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, ← mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_lem_8194 ht]
    simp [(artin_galois_iff_lem_302).2 h_step_hyp_45786]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, h_step_hyp_59630, add_zero] at hQ
  linarith

theorem ArtinGaloisNs1092.artin_galois_eq_lem_8620 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) (h : R.ArtinGaloisNs20) (hz : R.ArtinGaloisNs92 z)
    (n : ℕ) : submoduleDef_316 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 z) n = matrixDef_200 (((n : ℤ) • submoduleSuppDef k z).mapDomain sp) := by
  rw [submoduleDef_316, mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_lem_8582 h hz, Finsupp.mapDomain_smul]

omit [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
theorem deg_le_lem_34 (hz : IsDerivCoeffExistsPred2 k z) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus k L) :
    2 * (genus k L : ℤ) ≤ ((n : ℤ) • submoduleSuppDef k z).degree := by
  rw [map_zsmul, (deg_eq_lem_46 hz).1, smul_eq_mul]
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hg' : (2 : ℤ) ≤ genus k L := by exact_mod_cast hg
  nlinarith

theorem ArtinGaloisNs1092.artin_galois_eq_lem_914 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) (h : R.ArtinGaloisNs20) (hz : R.ArtinGaloisNs92 z)
    {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus k L) :
    R.submoduleSubmoduleDef_6 (submoduleDef_316 k z n) = submoduleDef_316 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 z) n := by
  rw [submoduleDef_316, mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_of_deg_lem_6 h ((deg_le_lem_34 hz.isSeparating hn hg).trans' (by omega)),
    ← mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_lem_8620 h hz n, submoduleDef_316]

end MatrixLinearNs112

end Arithmetic2.CurveReduction
