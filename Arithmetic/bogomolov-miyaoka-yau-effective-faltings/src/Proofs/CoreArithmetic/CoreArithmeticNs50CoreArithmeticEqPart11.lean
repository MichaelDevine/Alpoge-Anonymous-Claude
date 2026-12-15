import Proofs.CoreArithmetic.CoreArithmeticNs3354CoreArithmeticExists

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing CoreArithmeticNs806 CoreArithmeticNs3354

theorem core_arithmetic_eq_lem_16006 (h : CoreArithmeticStruct354) : IsMatrixLinearExistsPred420 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, h_tendsto_hyp_70, h_measurable_hyp_24, mvpoly_poly_eq_lem_1066, el⟩ := artin_galois_mem_of_finrank_lem_2 hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [MatrixLinearNs118.core_arithmetic_eq_lem_236, mvpoly_poly_eq_lem_1066, el]
  obtain ⟨fin, ne, -, top, cl, -⟩ := h.closure K L W hW φ h_tendsto_hyp_70
  have sum_ne_zero_of_abs_lem := (h.val_fld_5898 K L W hW φ h_tendsto_hyp_70 U hU).2.2.2.2.2.2.1 h_measurable_hyp_24
  obtain ⟨a, ha, va⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_470 hU hφ h_measurable_hyp_24
  have mem : φ - algebraMap K L a ∈ core_arithmetic_eq_lem_236 W φ U := sub_mem (core_arithmetic_exists_lem_360 hφ core_arithmetic_mem_lem_604) (matrix_linear_mem_lem_1210 ha)
  have a0 : φ - algebraMap K L a ≠ 0 := fun e => h_tendsto_hyp_70 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  have core_arithmetic_ne_zero_lem_70 : ∀ V ∈ tot_deg_sum_prod_exists_lem W φ, core_arithmetic_eq_lem_236 W φ U ≤ V.V.toSubring → ∃ P, core_arithmetic_eq_lem_236 W φ (MatrixLinearNs118.ring ⟨V, P⟩) = core_arithmetic_eq_lem_236 W φ U := by
    intro V matrix_linear_iff_lem_784 le
    obtain ⟨_, -⟩ := hV V
    let ρ : core_arithmetic_eq_lem_236 W φ U →+* V.PolynomialRingsStruct14 := (residue V.V).comp ((core_arithmetic_eq_lem_236 W φ U).subtype.codRestrict V.V fun y => le y.2)
    have hρ : ∀ y, ρ y = V.zmodZmodDef y := fun y => (V.core_arithmetic_eq_zero_lem_240 (le y.2)).symm
    let I : Ideal (core_arithmetic_eq_lem_236 W φ U) := (maximalIdeal U).comap ((core_arithmetic_eq_lem_236 W φ U).subtype.codRestrict U fun y => log_height_finrank_log_le_lem hU y.2)
    have hI : ∀ y, y ∈ I ↔ U.valuation y < 1 := fun y => U.valuation_lt_one_iff _
    obtain ⟨O, hO⟩ := core_arithmetic_exists_lem_704 ρ I fun y hy e => by
      obtain ⟨n, i⟩ := core_arithmetic_ne_zero_of_val_lem_2 y.2 ((hI y).1 hy)
      refine V.val_iff_lem_198.2 (tensor_liouville_eq_zero_lem_2 n (le (sub_mem (one_mem _) y.2)) (le i)) ?_
      rw [V.core_arithmetic_eq_lem_7778 V.V.one_mem (le y.2), V.ideal_iff_lem_106, ← hρ, e, sub_self]
    obtain ⟨P, hP⟩ := coeff_exists_of_nat_deg_lem_2 (k := ResidueField W) O (fun e => by
      have := (val_iff_lem_274 _).1 ((hO ⟨_, mem⟩).2 ((hI _).2 va))
      rw [hρ, V.coeff_iff_lem_18 (le mem), e] at this
      exact this.elim (matrix_linear_iff_lem_784.2 a).not_gt fun c => c (ValuationSubring.mem_top _)) fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      rw [← V.val_iff_lem_208]
      exact hρ ⟨_, matrix_linear_mem_lem_1210 c.2⟩ ▸ (hO _).1
    obtain ⟨matrixLinearDef_184, hr⟩ := hb ⟨V, P⟩
    refine ⟨P, ((val_iff_lem_410 hU matrixLinearDef_184).2 fun x hx => ⟨(hr x).2.1.2 ⟨le hx, (hP _).1 (hρ ⟨x, hx⟩ ▸ (hO _).1)⟩,
      fun l => (hr x).2.2.2 ⟨le hx, ?_⟩⟩).symm⟩
    have := (hO ⟨x, hx⟩).2 ((hI _).2 l)
    rw [hρ, show O = P.1.valuationSubring from ValuationSubring.ext _ _ hP] at this
    exact P.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 this
  have matrix_linear_le_lem_512 : ∀ Q : CoreArithmeticNs226 K L, (∀ x ∈ core_arithmetic_eq_lem_236 W φ U, Q.1 x ≤ 1) → core_arithmetic_eq_lem_236 W φ (SchemesCurvesStruct118 W Q) = core_arithmetic_eq_lem_236 W φ U := by
    intro Q le
    obtain ⟨matrixLinearDef_184, hr⟩ := hQ Q
    have lt : ∀ x ∈ core_arithmetic_eq_lem_236 W φ U, U.valuation x < 1 → (SchemesCurvesStruct118 W Q).valuation x < 1 := fun x hx l => by
      refine (hr x).2.2.2 ⟨le x hx, (val_iff_lem_274 _).2 (or_iff_not_imp_left.2 fun c0 ci => ?_)⟩
      obtain ⟨n, i⟩ := core_arithmetic_ne_zero_of_val_lem_2 (mul_mem (matrix_linear_mem_lem_1210 ci) hx) (by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 ((hU _).2 ci))).trans_lt l)
      have := le _ i
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n)), show 1 - algebraMap K L (Q.ev x)⁻¹ * x =
        algebraMap K L (-(Q.ev x)⁻¹) * (x - algebraMap K L (Q.ev x)) by
          rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ c0, map_neg, map_neg, map_one]; ring,
        map_mul, Q.2.2 _ (by simpa using c0), one_mul] at this
      exact this.not_gt (Q.schemes_curves_le_lem_178 (le x hx))
    refine ((val_iff_lem_410 hU matrixLinearDef_184).2 fun x hx => ⟨?_, lt x hx⟩).symm
    obtain ⟨c, hc, l⟩ := sum_ne_zero_of_abs_lem x hx
    simpa using (SchemesCurvesStruct118 W Q).add_mem _ _ (((SchemesCurvesStruct118 W Q).valuation_le_one_iff _).1
      (lt _ (sub_mem hx (matrix_linear_mem_lem_1210 hc)) l).le) ((matrixLinearDef_184 c).2 hc)
  have hB : ∀ V ∈ tot_deg_sum_prod_exists_lem W φ, tendsto_eq_lem_112 W.toSubring φ ≤ V.V.toSubring := fun V matrix_linear_iff_lem_784 => artin_galois_le_lem_1992 V.above matrix_linear_iff_lem_784.1
  refine ⟨?_, ?_, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩
  · by_contra! c
    choose! t coeffSumDef_6 ht using fun V (matrix_linear_iff_lem_784 : V ∈ tot_deg_sum_prod_exists_lem W φ) => core_arithmetic_ne_zero_lem_692 hφ (hB V matrix_linear_iff_lem_784)
      fun le => (core_arithmetic_ne_zero_lem_70 V matrix_linear_iff_lem_784 le).elim fun P => c ⟨V, P⟩ matrix_linear_iff_lem_784
    have coreArithmeticDef_2286 : ∏ V ∈ fin.toFinset, t V ∈ den W U φ := prod_mem fun V matrix_linear_iff_lem_784 => coeffSumDef_6 V (fin.mem_toFinset.1 matrix_linear_iff_lem_784)
    obtain ⟨e, e0, ⟨V, matrix_linear_iff_lem_784, ev⟩, he⟩ := tensorLiouvilleDef_6 fin ne (x := ∏ V ∈ fin.toFinset, t V)
      (fun z => by simpa [z] using coreArithmeticDef_2286.2) fun V => (hV V).2.1 _
    have := artin_galois_le_lem_1992 hU hφ ((cl _).2 ⟨by
      rw [div_eq_mul_inv, ← map_inv₀]; exact mul_mem (val_exists_lem_14 le_top coreArithmeticDef_2286.1) (core_arithmetic_mem_lem_386 trivial), he⟩)
    refine ((val_iff_lem_202 U (by simpa using e0)).1 this).not_gt ?_
    classical
    rw [coreArithmeticDef_2286.2, coeff_val_iff_lem hU, ← coeff_val_iff_lem V.above, ← ev, ← Finset.prod_erase_mul _ t (fin.mem_toFinset.2 matrix_linear_iff_lem_784), map_mul]
    refine (mul_le_of_le_one_left' ((V.V.valuation_le_one_iff _).2 ?_)).trans_lt (ht V matrix_linear_iff_lem_784)
    exact prod_mem fun V' m' => hB V matrix_linear_iff_lem_784 (coeffSumDef_6 V' (fin.mem_toFinset.1 (Finset.mem_of_mem_erase m'))).1
  · by_contra! c
    obtain ⟨s, coreArithmeticDef_2286, hs⟩ := clear (W := W) (x := (φ - algebraMap K L a)⁻¹) hφ top fun Q le => (c Q (matrix_linear_le_lem_512 Q le)).elim
    rw [← div_eq_mul_inv] at hs
    have := artin_galois_le_lem_1992 hU hφ ((cl _).2 ⟨hs, fun V matrix_linear_iff_lem_784 => (val_iff_lem_202 _ a0).2
      (((V.V.valuation_le_one_iff _).2 (hB V matrix_linear_iff_lem_784 coreArithmeticDef_2286.1)).trans (matrix_linear_iff_lem_784.2 a))⟩)
    exact ((val_iff_lem_202 U a0).1 this).not_gt (coreArithmeticDef_2286.2 ▸ va)

end Arithmetic2.CoreArithmeticNs50
