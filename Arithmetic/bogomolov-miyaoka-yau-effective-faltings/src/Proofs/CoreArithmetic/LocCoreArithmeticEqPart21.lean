import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_22084 : IsMatrixLinearEqPred452 := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs e l n s hO h
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have n1 := (hE _ e.2).1
  have IsCoreArithmeticLtPred24 : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt ((hc e).sum_mem_of_ideal_lem_10.2 n1)).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp IsCoreArithmeticLtPred24
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have hV := (hc e).verts
  have matrix_linear_mem_lem_1776 : (C e).m (C e).z = 1 := (hc e).coord ▸ (hc e).mid.1.combinatorics_graph_eq_lem_6374
  have z0 : (C e).z ≠ 0 := fun h => by simp [h] at matrix_linear_mem_lem_1776
  have submoduleZmodDef_2 : M.gen X e.1 = (C e).z / X.D (C e).z := by
    rw [ComplexAnalyticNs64.gen, if_pos n1, (hc e).coord, div_eq_inv_mul (M.par e.1) (algebraMap Ω F _), ← map_inv₀,
      ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero _).mpr (inv_ne_zero c0))]
  obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ : ∃ κ, (M.matrix_linear_eq_lem_220 I sp p).gen X (S.coreArithmeticDef_18 C e l) = M.gen X e.1 * κ ∧ (C e).m κ = 1 ∧
      ((C e).pt l).nat_deg_exists_lem ((C e).red κ) = 0 := by
    have r1 : (C e).red 1 = 1 := hV.ideal_iff_lem_106 ()
    have g1 : ∀ γ ∈ I.coreArithmeticDef_86.convexMeasureDef_14, (M.matrix_linear_eq_lem_220 I sp p).gen X γ = p γ / X.D (p γ) := fun γ h =>
      congrArg (· / _) (if_pos h)
    have g2 : ∀ γ ∉ I.coreArithmeticDef_86.convexMeasureDef_14, (M.matrix_linear_eq_lem_220 I sp p).gen X γ = 1 / X.D (p γ) := fun γ h => congrArg (· / _) (if_neg h)
    rw [submoduleZmodDef_2]
    rcases l with _ | l
    · refine ⟨-1, ?_, by simp, ?_⟩
      · refine (g1 _ ((hs.nodes.2 e _).mpr (.inl rfl))).trans ?_
        rw [hs.inf, X.D.leibniz_inv, smul_eq_mul]
        by_cases h : X.D (C e).z = 0
        · simp [h]
        · field_simp
      · rw [show (C e).red (-1) = -(C e).red 1 from hV.core_arithmetic_eq_lem_6620 (i := ()) (by simp), r1, Place.matrix_linear_eq_zero_lem_22 _ hC.val_eq_lem_308]
    by_cases h : l = 0
    · refine ⟨1, ?_, by simp, by rw [r1, Place.artin_galois_eq_zero_lem_10 _ hC.val_eq_lem_308]⟩
      refine (g1 _ ((hs.nodes.2 e _).mpr (.inr (by rw [h])))).trans ?_
      rw [hs.fin, h]
      simp
    · refine ⟨(C e).z⁻¹, ?_, by simp [matrix_linear_mem_lem_1776], ?_⟩
      · refine (g2 _ fun h' => by simpa [h] using (hs.nodes.2 e _).mp h').trans ?_
        rw [hs.fin, map_sub, X.D.map_algebraMap, sub_zero]
        field_simp
      · have := (C e).line.fin l 0
        rw [if_neg h, map_zero, sub_zero] at this
        rw [show (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ from hV.core_arithmetic_ne_zero_lem_542 (i := ()) matrix_linear_mem_lem_1776,
          Place.artin_galois_eq_lem_9850 _ hC.val_eq_lem_308 ((hV.core_arithmetic_iff_lem_1046 (i := ()) matrix_linear_mem_lem_1776.le).mp matrix_linear_mem_lem_1776),
          show (C e).artin_galois_prop_lem_12.red () (C e).z = (C e).X.x from (hV.frame ()).2, this, neg_zero]
  have m1 := (hc e).mid.2 _ hO
  have log_sum_prod_exists_lem := (T.val_fld_2492 L Ω F t₀ hB X b S M hM e.1 _ _ c0 (hc e).sum_mem_of_ideal_lem_10 (hc e).mid).1 _ hO
  have abelian_heights_eq_lem_2914 := ((hV.zmod_iff_lem_40 (i := ()) m1 ((hV.ext () _).trans_le (b.artin_galois_exists_lem_4 _))).mpr log_sum_prod_exists_lem).trans
    (hV.val_iff_lem_208 () _)
  have val_fld_1812 : (C e).m (κ ^ n) ≤ 1 := by simp [linear_recurrence_eq_lem_500]
  have linear_recurrence_eq_lem_476 : (C e).red κ ≠ 0 := (hV.core_arithmetic_iff_lem_1046 (i := ()) linear_recurrence_eq_lem_500.le).mp linear_recurrence_eq_lem_500
  have val_fld_5106 : (C e).red (s * (M.gen X e.1 * κ) ^ n) =
      algebraMap L (C e).K (e.1.2.val (convex_measure_eq_lem_128 X M n e.1 s)) * (C e).red κ ^ n := by
    rw [mul_pow, ← mul_assoc]
    exact (hV.zmod_le_lem_74 () _ _ m1 val_fld_1812).trans (congrArg₂ (· * ·) abelian_heights_eq_lem_2914 (hV.abs_sum_le_lem_66 (i := ()) linear_recurrence_eq_lem_500.le n))
  change ((C e).pt l).val ((C e).red (s * (M.matrix_linear_eq_lem_220 I sp p).gen X (S.coreArithmeticDef_18 C e l) ^ n)) ≠ 0
  have artin_galois_eq_lem_252 : ((C e).pt l).nat_deg_exists_lem (algebraMap L (C e).K (e.1.2.val (convex_measure_eq_lem_128 X M n e.1 s)) * (C e).red κ ^ n) = 0 := by
    rw [Place.matrix_linear_eq_lem_1704 _ hC.val_eq_lem_308 hC.val_fld_270 h, Place.artin_galois_eq_lem_18 _ hC.val_eq_lem_308 linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_320, mul_zero]
  rw [linear_recurrence_eq_lem_486, val_fld_5106]
  exact (Place.core_arithmetic_iff_lem_16 _ hC (mul_ne_zero ((map_ne_zero _).mpr h) (pow_ne_zero _ linear_recurrence_eq_lem_476)) (.inr artin_galois_eq_lem_252.ge)).mpr artin_galois_eq_lem_252

end Arithmetic2.Parshin.Loc
