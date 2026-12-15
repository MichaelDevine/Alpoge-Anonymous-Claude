import Proofs.CoreArithmetic.CoreArithmeticNs2746IdealPrimeEq

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing CoreArithmeticNs806 CoreArithmeticNs3354 CoreArithmeticNs2746

theorem core_arithmetic_eq_lem_10018 (h : CoreArithmeticStruct376) : IsMatrixLinearLePred18 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m x
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, h_tendsto_hyp_70, h_measurable_hyp_24, mvpoly_poly_eq_lem_1066, el⟩ := artin_galois_mem_of_finrank_lem_2 hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [MatrixLinearNs118.core_arithmetic_eq_lem_236, mvpoly_poly_eq_lem_1066, el]
  intro hb hQ
  obtain ⟨fin, -, -, top, cl, -, -, fr, -⟩ := h.closure K L W hW φ h_tendsto_hyp_70
  obtain ⟨-, -, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := h.val_fld_2490 K L W hW φ h_tendsto_hyp_70 U hU h_measurable_hyp_24
  obtain ⟨s, coreArithmeticDef_2286, hs⟩ := clear (W := W) (x := x) hφ top fun Q le => hQ Q (matrix_linear_le_lem_512 Q le)
  have hB : ∀ V ∈ tot_deg_sum_prod_exists_lem W φ, tendsto_eq_lem_112 W.toSubring φ ≤ V.V.toSubring := fun V matrix_linear_iff_lem_784 => artin_galois_le_lem_1992 V.above matrix_linear_iff_lem_784.1
  obtain ⟨t, coeffSumDef_6, ht⟩ := MvpolyPolyStruct6 (den W U φ) fin.toFinset (fun V => V.V.toSubring) (fun _ => x)
    (fun V matrix_linear_iff_lem_784 s hs => hB V (fin.mem_toFinset.1 matrix_linear_iff_lem_784) hs.1) fun V matrix_linear_iff_lem_784 => by
      have matrix_linear_iff_lem_784 := fin.mem_toFinset.1 matrix_linear_iff_lem_784
      obtain ⟨T, matrix_linear_ne_zero_lem_350, le, hT⟩ := tot_deg_exists_of_mvpoly_poly_lem_2 h.val_fld_6454 hU hφ V matrix_linear_iff_lem_784
        (matrix_linear_dvd_of_ideal_prime_lem V matrix_linear_iff_lem_784.1 h_tendsto_hyp_70 (hV V).2.1 fun p => (((hV V).2.2.2 φ matrix_linear_iff_lem_784).2 p).1)
      obtain ⟨P, hP⟩ := core_arithmetic_ne_zero_lem_70 T matrix_linear_ne_zero_lem_350 le
      obtain ⟨t, a, b, c⟩ := fr T matrix_linear_ne_zero_lem_350 x (hb ⟨T, P⟩ matrix_linear_ne_zero_lem_350 hP)
      obtain ⟨r, IsCoreArithmeticEqPred2478, hr⟩ := hT t ⟨a, b⟩
      refine ⟨r, IsCoreArithmeticEqPred2478, (V.V.valuation_le_one_iff _).1 (le_trans ?_ ((V.V.valuation_le_one_iff _).2 (hB V matrix_linear_iff_lem_784 c)))⟩
      rw [map_mul, map_mul]
      exact mul_le_mul_left hr _
  refine (val_iff_lem_444 hφ).2 ⟨s * t, mul_mem coreArithmeticDef_2286 coeffSumDef_6, (cl _).2 ⟨?_, fun V matrix_linear_iff_lem_784 => ?_⟩⟩
  · rw [mul_right_comm]; exact mul_mem hs (val_exists_lem_14 le_top coeffSumDef_6.1)
  · rw [mul_assoc]; exact mul_mem (hB V matrix_linear_iff_lem_784 coreArithmeticDef_2286.1) (ht V (fin.mem_toFinset.2 matrix_linear_iff_lem_784))

end Arithmetic2.CoreArithmeticNs50
