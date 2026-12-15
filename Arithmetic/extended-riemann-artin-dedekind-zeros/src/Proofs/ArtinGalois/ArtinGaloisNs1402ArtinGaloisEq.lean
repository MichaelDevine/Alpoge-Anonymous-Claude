module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1402

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}

theorem artin_galois_eq_of_sum_lem_34 (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (hx : 1 ≤ ArtinGaloisNs846.x) (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, R.S k.1 τ u = R.artinGaloisDef_890 b τ u := by
  classical
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have h_le_hyp_4202 : ArtinGaloisNs846.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have core_arithmetic_eq_zero_lem_46 : 0 < R.coreArithmeticDef_826 := by
    unfold ArtinGaloisNs1672.coreArithmeticDef_826
    exact div_pos hη (by exact_mod_cast R.val_fld_2190)
  have hf1 : R.coreArithmeticDef_826 ≤ 1 / 10 := by
    unfold ArtinGaloisNs1672.coreArithmeticDef_826
    have := R.prop_fld_44
    have h1 : ArtinGaloisNs846.η * ArtinGaloisNs846.x ^ (-6 : ℝ) ≤ ArtinGaloisNs846.η := mul_le_of_le_one_right hη.le h_le_hyp_4202
    linarith [ArtinGaloisNs846.prop_fld_1322]
  have hL : 0 ≤ R.schemeSchemeDef_22 := by
    unfold ArtinGaloisNs1672.schemeSchemeDef_22
    exact Real.log_nonneg (by exact_mod_cast R.prime_fld_4.one_lt.le)
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => R.absDef_362 k = b) (fun k => by simp)
    (fun k => R.S k τ u)]
  simp only [ArtinGaloisNs1672.artinGaloisDef_890, Pi.add_apply]
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b <;> simp [h, ArtinGaloisNs1672.absDef_362, ArtinGaloisNs1672.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [ArtinGaloisNs1672.absDef_362, hb'])
      (by simp)]
    simp only [ArtinGaloisNs1672.absDef_362, ArtinGaloisNs1672.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) i τ u) R.poly_coeff_mem_of_mvpoly_lem]
    exact sum_mem_lem_1676 core_arithmetic_eq_zero_lem_46 hf1 hL τ u

end ArtinDedekindLSeries.ArtinGaloisNs1402
