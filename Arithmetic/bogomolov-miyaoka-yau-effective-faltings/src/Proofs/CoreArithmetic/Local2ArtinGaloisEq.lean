import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem artin_galois_eq_lem_1790 : ArtinGaloisNs1700 := by
  intro G h_eq_hyp_8192 h_step_hyp_9172 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β y hy
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  obtain ⟨-, -, x1, core_arithmetic_le_lem_5742⟩ := h_eq_hyp_8192 L Ω F t hB X b S M hM β
  have h_mem_hyp_3274 := M.core_arithmetic_mem_lem_1034 hC hV β (b.artin_galois_exists_lem_4 (β.2.val y))
  suffices h : ∃ a ∈ M.CoreArithmeticNs16 β, M.red β.1 a = y - algebraMap L _ (β.2.val y) ∧ (β ∈ S.convexMeasureDef_14 → M.v (S.matrix_linear_eq_lem_3368 β).1 a < 1) by
    obtain ⟨a, a1, a2, a3⟩ := h
    refine ⟨_, (M.ring hC β).add_mem a1 h_mem_hyp_3274, ?_, fun hβ => ?_⟩
    · rw [hV.zmod_le_lem_42 _ _ _ a1.2.1 h_mem_hyp_3274.2.1, a2, hV.val_iff_lem_208, sub_add_cancel]
    · rw [hV.zmod_le_lem_42 _ _ _ a1.2.2 h_mem_hyp_3274.2.2, (hV.core_arithmetic_eq_zero_lem_196 _ _ a1.2.2).mpr (a3 hβ), hV.val_iff_lem_208, zero_add]
  have h1 := β.2.core_arithmetic_eq_lem_11278 hC hy
  generalize y - algebraMap L _ (β.2.val y) = y' at h1
  rcases eq_or_ne y' 0 with rfl | sumDef_200
  · exact ⟨0, (M.ring hC β).zero_mem, hV.core_arithmetic_eq_zero_lem_278 _, fun _ => by simp⟩
  obtain ⟨f, hf, rfl⟩ := hV.prop_fld_1048 β.1 y'
  have f1 := (hV.core_arithmetic_iff_lem_1046 hf).mpr sumDef_200
  obtain ⟨e, k, m, u, he, -, hm, hu, matrix_linear_eq_lem_13958, -⟩ := hF L Ω F t hB X b S M hM β f fun h => by simp [h] at f1
  have cl := fun ξ hξ => (h_step_hyp_9172 L Ω F t hB X b S M hM β).1 ξ (hm ξ hξ)
  have abelianHeightsDef_526 := (hV.core_arithmetic_iff_lem_1046 x1.le).mp x1
  obtain ⟨p1, j, p2⟩ : M.v β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 ∧
      ∃ j : ℤ, M.red β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = M.red β.1 (M.par β) ^ j :=
    Finset.prod_induction _ (fun g => M.v β.1 g = 1 ∧ ∃ j : ℤ, M.red β.1 g = M.red β.1 (M.par β) ^ j)
      (fun g g' ⟨h1, j, h2⟩ ⟨h3, j', h4⟩ => ⟨by rw [map_mul, h1, h3, one_mul], j + j', by
        rw [hV.zmod_le_lem_74 _ _ _ h1.le h3.le, h2, h4, zpow_add₀ abelianHeightsDef_526]⟩) ⟨map_one _, 0, by rw [hV.ideal_iff_lem_106, zpow_zero]⟩
      fun ξ hξ => ⟨by rw [map_zpow₀, (cl ξ hξ).1, one_zpow], m ξ, by rw [hV.abs_eq_lem_188 (cl ξ hξ).1, (cl ξ hξ).2.1]⟩
  generalize (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at *
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := hu.2 β (.inl rfl)
  have artinGaloisDef_1474 : ∀ i : ℤ, M.v β.1 (M.par β ^ i) = 1 := fun i => by rw [map_zpow₀, x1, one_zpow]
  have be : b.1 e = 1 := by rwa [matrix_linear_eq_lem_13958, hV.core_arithmetic_le_lem_834, map_mul, map_mul, artinGaloisDef_1474, p1, u1, mul_one, mul_one, mul_one] at f1
  have e1 : M.red β.1 f = M.red β.1 (e • (M.par β ^ (k + j) * u)) := by
    have h0 := (hV.ext β.1 e).trans be
    have h2 := hV.core_arithmetic_le_lem_4136 (artinGaloisDef_1474 k).le p1.le
    rw [matrix_linear_eq_lem_13958, Algebra.smul_def, Algebra.smul_def, hV.zmod_le_lem_74 _ _ _ h0.le (hV.core_arithmetic_le_lem_4136 h2 u1.le),
      hV.zmod_le_lem_74 _ _ _ h0.le (hV.core_arithmetic_le_lem_4136 (artinGaloisDef_1474 _).le u1.le), hV.zmod_le_lem_74 _ _ _ h2 u1.le,
      hV.zmod_le_lem_74 _ _ _ (artinGaloisDef_1474 _).le u1.le, hV.zmod_le_lem_74 _ _ _ (artinGaloisDef_1474 k).le p1.le, p2, hV.abs_eq_lem_188 x1, hV.abs_eq_lem_188 x1,
      zpow_add₀ abelianHeightsDef_526]
  obtain ⟨l, convexMeasureDef_642, -, hl⟩ := hV.core_arithmetic_ne_zero_lem_562 (G.val_fld_1726.mean L Ω t hB) be (hV.core_arithmetic_le_lem_4136 (artinGaloisDef_1474 (k + j)).le u1.le)
  have h2 := h1.resolve_left sumDef_200
  rw [e1, hl, β.2.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 convexMeasureDef_642, hV.zmod_le_lem_74 _ _ _ (artinGaloisDef_1474 _).le u1.le, hV.abs_eq_lem_188 x1,
    hC.val_eq_lem_308 _ _ _ _ _ (zpow_ne_zero _ abelianHeightsDef_526) (β.2.abs_ne_zero_lem_268 hC core_arithmetic_eq_lem_20322), β.2.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 abelianHeightsDef_526,
    (hM.par β).2.1, β.2.combinatorics_graph_eq_zero_lem_632 hC core_arithmetic_eq_lem_20322] at h2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + j by omega)
  rw [hn, zpow_natCast] at e1
  refine ⟨_, ?_, e1.symm, fun hβ => ?_⟩
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.core_arithmetic_mem_lem_1034 hC hV β be.le)
      ((M.ring hC β).mul_mem (M.sum_mem_lem_1474 hC β (hM.par β).1 n) hu.core_arithmetic_iff_lem_306)
  · rw [hV.core_arithmetic_le_lem_834, be, map_mul, hu.combinatorics_graph_mem_lem_92, one_mul, mul_one, map_pow, pow_lt_one_iff (by omega)]
    exact (log_iff_lem_10 ((map_ne_zero (M.v (S.matrix_linear_eq_lem_3368 β).1)).mpr fun h => by simp [h] at x1)).mp (core_arithmetic_le_lem_5742 hβ).1

end Arithmetic2.CoreArithmeticNs3662.Local2
