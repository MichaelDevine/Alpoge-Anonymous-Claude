module

public import Proofs.Measure.MeasureGaloisNumberField61

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3196

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}

theorem sum_eq_of_alg_hom_lem_7 (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (hx : 1 ≤ AuxStruct101.x) (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, R.S k.1 τ u = R.algHomDef_146 b τ u := by
  classical
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hη : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
  have h_step_15339 : AuxStruct101.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have aux_sym_706 : 0 < R.aux_sym_3124 := by
    unfold AuxNs3715.aux_sym_3124
    exact div_pos hη (by exact_mod_cast R.fld_972)
  have hf1 : R.aux_sym_3124 ≤ 1 / 10 := by
    unfold AuxNs3715.aux_sym_3124
    have := R.fld_60
    have h1 : AuxStruct101.η * AuxStruct101.x ^ (-6 : ℝ) ≤ AuxStruct101.η := mul_le_of_le_one_right hη.le h_step_15339
    linarith [AuxStruct101.fld_1681]
  have hL : 0 ≤ R.auxDef_5804 := by
    unfold AuxNs3715.auxDef_5804
    exact Real.log_nonneg (by exact_mod_cast R.prime_fld_3.one_lt.le)
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => R.auxDef_8728 k = b) (fun k => by simp)
    (fun k => R.S k τ u)]
  simp only [AuxNs3715.algHomDef_146, Pi.add_apply]
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : AuxStruct101.aux_sym_7739 ν = b <;> simp [h, AuxNs3715.auxDef_8728, AuxNs3715.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [AuxNs3715.auxDef_8728, hb'])
      (by simp)]
    simp only [AuxNs3715.auxDef_8728, AuxNs3715.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) i τ u) R.aux_decl_444]
    exact finset_sum_eq_lem_131 aux_sym_706 hf1 hL τ u

end aux_sym_10207.AuxNs3196
