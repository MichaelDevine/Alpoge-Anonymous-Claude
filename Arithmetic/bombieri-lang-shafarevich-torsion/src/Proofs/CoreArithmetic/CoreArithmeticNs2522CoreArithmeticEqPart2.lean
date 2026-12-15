import Proofs.ArtinGalois.ArtinGaloisNs2628IdealNormIdeal
import Proofs.AbelianHeights.CoreArithmeticNs2522FinrankMatrixExists
import Proofs.AbelianHeights.CoreArithmeticNs2522SumEqMatrix

namespace CoreArithmeticNs2522

open ArtinGaloisNs2628 NumberField Module ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs3620

theorem core_arithmetic_eq_lem_426 (h : Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) : IsFinrankMatrixExistsPred := fun g ε hε => by
  obtain ⟨M, hM, h_dvd_hyp_98, C, hC⟩ := LogHeightDiscrFinrankStruct8 h g hε
  obtain ⟨Φ, hΦ⟩ := ideal_norm_ideal_discr_le_lem
  refine ⟨M, hM, h_dvd_hyp_98, fun d m hm => ⟨IsFinrankNeZeroPred (g + M + d + m), (g + ε) * Φ (IsFinrankNeZeroPred (g + M + d + m)) +
    ((Finset.range (IsFinrankNeZeroPred (g + M + d + m) + 1)).sup C : ℕ), ?_⟩⟩
  rintro K _ A S σ U t u Ω N hK rfl good x h_step_hyp_61992 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_hyp_61992 hN hm ker exp
  obtain ⟨L, _, y, e, deg, le, polynomial_rings_eq_zero_of_inj_lem_4⟩ := core_arithmetic_prop_of_finrank_matrix_lem_2 (n := SchemesCurvesGaloisNs4.dim A + M + d + m)
    (hK.trans (by omega)) (by omega) hM (by omega) h_dvd_hyp_98 good (b.subsetEqualIndicator hm q) (by omega) hm (by omega) fun _ => b.mvpoly_poly_le_of_submodule_lem hm q
  refine ⟨L, inferInstance, y, e, deg, ?_⟩
  rw [← mul_div_assoc, ← add_assoc, ← mul_add]
  refine (div_le_div_of_nonneg_right (hC L y) (Nat.cast_nonneg _)).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hΦ K L _ S le deg polynomial_rings_eq_zero_of_inj_lem_4) (by positivity))
    ((div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range_succ_iff.2 deg))))

end CoreArithmeticNs2522
