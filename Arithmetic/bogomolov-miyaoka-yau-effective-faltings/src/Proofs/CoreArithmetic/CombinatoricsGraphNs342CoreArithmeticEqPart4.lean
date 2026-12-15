import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_15386 : IsArtinGaloisEqPred560 := by
  intro G K W hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS β hβ η hη
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  have n1 := (Finset.mem_filter.mp hβ).1
  obtain ⟨S', M', h', β', polynomial_rings_not_lem_24, core_arithmetic_eq_lem_15176, ho, l1, sqrtNormIntegralDef⟩ := hL L Ω F t hB X b S M hM.pre hS β hβ η hη
  obtain ⟨val_mem_fld, x1, core_arithmetic_le_lem_5742⟩ := h'.par β'
  obtain ⟨c0, h_le_hyp_2986, h_step_hyp_62632, hxy⟩ := core_arithmetic_le_lem_5742 polynomial_rings_not_lem_24
  obtain ⟨c, rfl⟩ := hB.polynomial_rings_ne_zero_lem_2 c0 two_pos
  have hc : c ≠ 0 := fun h => h_le_hyp_2986 (by simp [h])
  have IsCoreArithmeticLtPred24 : b.1 c ≠ 0 := (map_ne_zero _).mpr hc
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have v1 := (K.coord L Ω F t hB X b S' M' h' β').2.2.1
  have v2 : M'.v (S'.matrix_linear_eq_lem_3368 β').1 (M'.par β') = b.1 c ^ 2 := by
    rw [← map_pow, ← h'.ext (S'.matrix_linear_eq_lem_3368 β').1, ← hxy, map_mul, (K.coord L Ω F t hB X b S' M' h' _).2.2.1, mul_one]
  have c1 : b.1 c < 1 := by rwa [map_pow, pow_lt_one_iff two_ne_zero] at h_step_hyp_62632
  have len : M'.mvpolyPolySuppDef β' = 2 * matrixLinearDef_900 (b.1 c) := by rw [ComplexAnalyticNs64.mvpolyPolySuppDef, v2, card_eq_lem_550, Nat.cast_two]
  have mid : M'.CoreArithmeticNs2922 b.1 β' c := ⟨c1, fun _ => by
    rw [v2, sq]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr IsCoreArithmeticLtPred24) c1⟩
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S' M' h' β' c hc mid
  have gen : M'.gen X β' = M'.par β' / X.D (M'.par β') := by rw [ComplexAnalyticNs64.gen, if_pos polynomial_rings_not_lem_24]
  refine ⟨m, _, _, c, M'.ring hC β', ⟨hc, c1, len ▸ l1, len ▸ sqrtNormIntegralDef⟩, hxy, hm.1, hm.2,
    (K.split L Ω F t hB X b S' M' h' β').2, fun f => ?_, (G.matrix_linear_dvd_of_ideal_prime_lem L Ω F t hB b m _ hm.1).2.2.1, fun n hn q hq h1 => ?_⟩
  · have h := ((K.val_fld_4610 L Ω F t hB X b).1 m _ hm.1).2 f
    have e : X.D (M'.par β' / algebraMap Ω F c) = X.D (M'.par β') / algebraMap Ω F c := by
      rw [div_eq_inv_mul, div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, ← Algebra.smul_def, X.D.map_smul]
    rw [← one_mul (m (_ / _)), ← hm.1.combinatorics_graph_eq_lem_6374, ← map_mul, e] at h
    convert h using 2
    field_simp
  obtain ⟨r1, r2, matrix_linear_le_lem_238, -⟩ := W.val_fld_4822 L Ω F t hB X b S' M' h' β' n q
  have le : ∀ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), CoreArithmeticNs2878 b.1 M → ∀ i, M.val_le_lem_110 X n i q ≤ 1 := fun S M h i =>
    (Finset.le_sup (f := fun i => M.val_le_lem_110 X n i q) (Finset.mem_univ i)).trans
      ((W.IsAbsExistsPred188 L Ω F t hB X b S M h n (by omega) q hq).2.ge.trans h1)
  rw [gen] at r1 r2 matrix_linear_le_lem_238
  have coreArithmeticDef_1982 : q * (M'.par β' / X.D (M'.par β')) ^ n ∈ M'.CoreArithmeticNs16 β' := by
    refine ⟨fun x hx => ?_, r1 ▸ le S' M' h' _, r2 ▸ le S' M' h' _⟩
    by_cases h0 : q = 0
    · exact .inl (by rw [h0, zero_mul])
    · have := ((hC.val_fld_2362 _ _ _ q).mp hq x).resolve_left h0
      refine .inr ?_
      rw [matrix_linear_le_lem_238 h0 x hx]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at this
      omega
  refine ⟨coreArithmeticDef_1982, fun h0 => ?_⟩
  rw [core_arithmetic_eq_lem_15176] at v1
  rw [ho] at x1
  have witt_subspace_eq_lem_336 : M.v β.1 (q / X.D (M.z β.1) ^ n) = 1 := (hV.core_arithmetic_iff_lem_1046 (le S M hM.pre β.1)).mpr h0
  obtain ⟨t1, -, z0⟩ := K.vertex L Ω F t hB X b S M hM.pre β.1
  have d1 : M.v β.1 (X.D (M'.par β') / X.D (M.z β.1)) = 1 := by
    rw [map_div₀, (t1 _ v1.le fun l h => ?_).2, div_self ((map_ne_zero _).mpr z0)]
    by_cases hl : l = 0
    · exact (hV.core_arithmetic_iff_lem_1046 v1.le).mp v1 (by rw [h, hl, map_zero])
    · rw [h, hC.val_fld_270 _ _ _ l hl] at x1
      exact zero_ne_one x1
  have d2 := K.val_fld_5176 L Ω F t hB X b S M hM.pre β.1 _ v1.le
  rw [ComplexAnalyticNs64.norm_le_lem_972, zpow_one] at d2
  have g1 : M.v β.1 (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) = 1 := by rw [map_div₀, v1, d1, div_one]
  have e : q * (M'.par β' / X.D (M'.par β')) ^ n =
      q / X.D (M.z β.1) ^ n * (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n := by
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_zpow]
    field_simp
  have g2 : M.v β.1 ((M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n) = 1 := by rw [map_zpow₀, g1, one_zpow]
  have a1 : M'.v β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n) = 1 := by rw [core_arithmetic_eq_lem_15176, e, map_mul, witt_subspace_eq_lem_336, g2, one_mul]
  have a2 := (K.val_fld_226 L Ω F t hB X b S' M' h' β' polynomial_rings_not_lem_24 _ coreArithmeticDef_1982.1 a1).2 c m mid hm
  have a3 := ((K.fill L Ω F t hB X b S' M' h').value β' _ coreArithmeticDef_1982).1.resolve_left ((h'.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 a1.le).mp a1)
  obtain ⟨s1, s2⟩ := (K.skel L S).2.2.1 β
  have polynomial_rings_le_lem_1128 : β'.2.nat_deg_exists_lem (M'.red β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n)) =
      β.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q β.1 * S.gen β ^ n) := by
    have u := (hV.core_arithmetic_iff_lem_1046 g1.le).mp g1
    rw [ho, e, hV.zmod_le_lem_74 _ _ _ witt_subspace_eq_lem_336.le g2.le, hV.abs_eq_lem_188 g1, hC.val_eq_lem_308 _ _ _ _ _ h0 (zpow_ne_zero _ s1),
      hC.val_eq_lem_308 _ _ _ (M.red β.1 _) _ h0 (zpow_ne_zero _ u), β.2.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 u, β.2.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 s1,
      hV.core_arithmetic_eq_lem_23342 v1.le d1, β.2.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 ((hV.core_arithmetic_iff_lem_1046 v1.le).mp v1) ((hV.core_arithmetic_iff_lem_1046 d1.le).mp d1), d2,
      s2, (K.skel L S).2.1, if_pos n1, hC.val_fld_2682 _ _ _ _ _ x1, x1, ComplexAnalyticNs64.norm_le_lem_972]
    ring
  rw [polynomial_rings_le_lem_1128] at a2 a3
  exact a2.trans (mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast a3))

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
