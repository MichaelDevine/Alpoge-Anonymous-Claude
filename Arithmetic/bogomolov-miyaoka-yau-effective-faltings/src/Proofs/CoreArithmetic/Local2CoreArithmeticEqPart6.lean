import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_21114 : IsMatrixLinearEqPred1600 := by
  intro G hG
  constructor
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    have hV := hM.toCoreArithmeticNs1792
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨hz, le⟩ := h1 _ _ (h2 S _ hV i).1
    choose up mvpoly_poly_ideal_exists_lem_42 h_step_hyp_26672 using hV.prop_fld_1048 i
    have key : ∀ f, M.v i f ≤ 1 → M.red i (X.D (up (M.red i f)) / X.D (M.z i)) = M.red i (X.D f / X.D (M.z i)) :=
      fun f hf => by
        rw [hV.zmod_iff_lem_40 ((le _).trans (mvpoly_poly_ideal_exists_lem_42 _)) ((le _).trans hf), ← sub_div, ← map_sub]
        exact (le _).trans_lt ((hV.zmod_iff_lem_40 (mvpoly_poly_ideal_exists_lem_42 _) hf).1 (h_step_hyp_26672 _))
    have int : ∀ y, M.v i (X.D (up y) / X.D (M.z i)) ≤ 1 := fun y => (le _).trans (mvpoly_poly_ideal_exists_lem_42 y)
    let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
      { toFun := fun y => M.red i (X.D (up y) / X.D (M.z i))
        map_add' := fun y y' => by
          have := key _ (hV.core_arithmetic_le_lem_6336 (mvpoly_poly_ideal_exists_lem_42 y) (mvpoly_poly_ideal_exists_lem_42 y'))
          rwa [hV.zmod_le_lem_42 _ _ _ (mvpoly_poly_ideal_exists_lem_42 y) (mvpoly_poly_ideal_exists_lem_42 y'), h_step_hyp_26672, h_step_hyp_26672, map_add, add_div,
            hV.zmod_le_lem_42 _ _ _ (int y) (int y')] at this
        map_smul' := fun c y => by
          have := key (algebraMap L Ω c • up y) (by rw [hV.core_arithmetic_le_lem_834]; exact mul_le_one' (b.artin_galois_exists_lem_4 c) (mvpoly_poly_ideal_exists_lem_42 y))
          rwa [hV.core_arithmetic_eq_lem_22518 (b.artin_galois_exists_lem_4 c) (mvpoly_poly_ideal_exists_lem_42 y), h_step_hyp_26672, Derivation.map_smul, smul_div_assoc,
            hV.core_arithmetic_eq_lem_22518 (b.artin_galois_exists_lem_4 c) (int y), ← Algebra.smul_def, ← Algebra.smul_def] at this }
      fun y y' => by
        have := key _ (hV.core_arithmetic_le_lem_4136 (mvpoly_poly_ideal_exists_lem_42 y) (mvpoly_poly_ideal_exists_lem_42 y'))
        rwa [hV.zmod_le_lem_74 _ _ _ (mvpoly_poly_ideal_exists_lem_42 y) (mvpoly_poly_ideal_exists_lem_42 y'), h_step_hyp_26672, h_step_hyp_26672, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div,
          mul_div_assoc, mul_div_assoc, hV.zmod_le_lem_42 _ _ _ (hV.core_arithmetic_le_lem_4136 (mvpoly_poly_ideal_exists_lem_42 y) (int y')) (hV.core_arithmetic_le_lem_4136 (mvpoly_poly_ideal_exists_lem_42 y') (int y)),
          hV.zmod_le_lem_74 _ _ _ (mvpoly_poly_ideal_exists_lem_42 y) (int y'), hV.zmod_le_lem_74 _ _ _ (mvpoly_poly_ideal_exists_lem_42 y') (int y), h_step_hyp_26672, h_step_hyp_26672] at this
    have hx : δ (S.X i).x = 1 := by
      have := key _ (hV.frame i).1
      rwa [(hV.frame i).2, div_self hz, hV.ideal_iff_lem_106] at this
    have e := G.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2134 L _ (S.X i).D δ _ (S.X i).hD
    rw [hx, one_smul] at e
    intro f hf
    rw [← e, ComplexAnalyticNs64.norm_le_lem_972, zpow_one]
    exact (key f hf).symm
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨g, -, matrix_det_eq_lem_112⟩ := h2 S _ hM.toCoreArithmeticNs1792 i
    refine ⟨fun f hf hn => ⟨matrix_det_eq_lem_112 f hf hn, ?_⟩, g, (h1 _ _ g).1⟩
    have le : ∀ z f, ArtinGaloisNs1820 b.1 (M.v i) z → M.v i f ≤ 1 → M.v i (X.D f) ≤ M.v i (X.D z) := fun z f hz hf => by
      have := ((h1 _ _ hz).2 f).trans hf
      rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using (h1 _ _ hz).1)] at this
    exact le_antisymm (le _ _ g hf) (le _ _ (matrix_det_eq_lem_112 f hf hn) g.combinatorics_graph_eq_lem_6374.le)

end Arithmetic2.CoreArithmeticNs3662.Local2
