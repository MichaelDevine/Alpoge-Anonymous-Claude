import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem witt_subspace_eq_lem_1808 : WittSubspaceNs530 := by
  intro G h_mem_hyp_248 h_eq_hyp_8192 h_step_hyp_9172 L Ω F _ _ _ _ _ _ t hB X b S M hM β u hu0 hu1 hu2
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hR := G.val_fld_1726.mean L Ω t hB
  have hV := hM.toCoreArithmeticNs1792
  have g1 := fun i => ((h_mem_hyp_248 L Ω F t hB X b).2 S M.toCoreArithmeticNs3360 hV i).2.1
  obtain ⟨coeff_eq_zero_lem_232, linear_recurrence_le_lem_88, h_eq_hyp_4736, -⟩ := h_eq_hyp_8192 L Ω F t hB X b S M hM β
  obtain ⟨log_height_finrank_ne_zero_lem_6, log_height_finrank_exists_lem_10, -⟩ := h_step_hyp_9172 L Ω F t hB X b S M hM β
  obtain ⟨h_eq_hyp_5250, hx1, hx2⟩ := hM.par β
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hu : u ≠ 0 := nz hu1
  have hx0 := nz h_eq_hyp_4736
  have det_eq_lem_190 : ∀ x, M.Over x β → x.suppSumProdDef 0 u := fun x hx => .inr (hu0 x hx).ge
  have D : ∀ (γ : S.CoreArithmeticNs3758) (e : Ω), M.v γ.1 u = 1 → γ.2.suppSumProdDef 1 (M.red γ.1 u - 1) → ¬b.1 (e - 1) < 1 →
      u - algebraMap Ω F e ≠ 0 ∧ M.toCoreArithmeticNs3360.o Ω γ.1 γ.2 (u - algebraMap Ω F e) = 0 ∧
        (b.1 e ≤ 1 → M.v γ.1 (u - algebraMap Ω F e) = 1) := by
    intro γ e h1 h2 h3
    rcases le_or_gt (b.1 e) 1 with he | he
    · obtain ⟨l, hl⟩ := hR.residue b e he
      have val_fld_1682 : (1 - l : L) ≠ 0 := fun h => h3 (by rwa [← sub_eq_zero.mp h, map_one] at hl)
      have hle := (hV.ext γ.1 e).le.trans he
      have e1 : M.red γ.1 (u - algebraMap Ω F e) = algebraMap L _ (1 - l) + (M.red γ.1 u - 1) := by
        rw [hV.core_arithmetic_eq_lem_7778 h1.le hle, hV.core_arithmetic_eq_lem_18132 (b.artin_galois_exists_lem_4 l) hl, map_sub, map_one]
        ring
      have abelianHeightsDef_526 : γ.2.suppSumProdDef 0 (M.red γ.1 (u - algebraMap Ω F e)) :=
        e1 ▸ hC.artinGaloisDef_482 _ _ _ _ _ _ (γ.2.artin_galois_eq_lem_1500 hC.val_fld_270 _) (γ.2.sum_mem_lem_1812 zero_le_one h2)
      have r1 := γ.2.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (a := M.red γ.1 (u - algebraMap Ω F e))
        (c := 1 - l) (by rwa [e1, add_sub_cancel_left])
      have r2 : M.red γ.1 (u - algebraMap Ω F e) ≠ 0 := fun h =>
        val_fld_1682 (r1 ▸ (γ.2.matrix_linear_iff_lem_4 hC abelianHeightsDef_526).mpr (.inl h))
      have matrix_linear_le_lem_238 := (hV.core_arithmetic_iff_lem_1046 (hV.core_arithmetic_le_lem_5036 h1.le hle)).mpr r2
      exact ⟨nz matrix_linear_le_lem_238, (hV.core_arithmetic_eq_lem_10024 hC hR _ matrix_linear_le_lem_238).trans ((γ.2.core_arithmetic_iff_lem_16 hC r2 abelianHeightsDef_526).mp (r1 ▸ val_fld_1682)), fun _ => matrix_linear_le_lem_238⟩
    · have he0 : e ≠ 0 := fun h => by simp [h] at he
      refine ⟨fun h => ?_, ?_, fun h => (he.not_ge h).elim⟩
      · rw [sub_eq_zero.mp h, hV.ext] at h1
        exact he.ne' h1
      · rw [hV.core_arithmetic_ne_zero_lem_508 hC hR (g1 _) γ.2 (a := algebraMap Ω F (-e)), hV.core_arithmetic_eq_zero_lem_750 hC hR _ (neg_ne_zero.mpr he0)]
        rwa [hV.ext, Valuation.map_neg, map_neg, sub_neg_eq_add, sub_add_cancel, h1]
  have two : M.v (S.matrix_linear_eq_lem_3368 β).1 u = 1 ∧ (S.matrix_linear_eq_lem_3368 β).2.suppSumProdDef 1 (M.red (S.matrix_linear_eq_lem_3368 β).1 u - 1) := by
    by_cases hβ : β ∈ S.convexMeasureDef_14
    swap
    · rw [S.core_arithmetic_iff_lem_156.mp hβ]
      exact ⟨hu1, hu2⟩
    have h_step_hyp_9448 : M.toCoreArithmeticNs3360.o Ω β.1 β.2 (M.par β) = 1 := (hV.core_arithmetic_eq_lem_10024 hC hR _ h_eq_hyp_4736).trans hx1
    have h_step_hyp_62362 : M.toCoreArithmeticNs3360.o Ω (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2 (M.par β) = -1 := by
      have := hM.sum_le_lem_1498 hC hR g1 β hx0
      rw [(M.core_arithmetic_iff_lem_914 hC hx0 h_eq_hyp_5250.1).mpr (log_height_finrank_exists_lem_10 hβ), if_pos hβ] at this
      omega
    have A : ∀ a, (∀ x, M.Over x β → x.suppSumProdDef 0 a) → M.v β.1 a = 1 → M.toCoreArithmeticNs3360.o Ω β.1 β.2 a = 0 →
        1 ≤ M.v (S.matrix_linear_eq_lem_3368 β).1 a := by
      intro a h1 h2 h3
      by_contra hlt
      obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one
        (pos_iff_ne_zero.mpr ((map_ne_zero (M.v (S.matrix_linear_eq_lem_3368 β).1)).mpr hx0)) (not_le.mp hlt)
      have hp : M.v β.1 (a ^ N) = 1 := by rw [map_pow, h2, one_pow]
      have mvpoly_poly_tot_deg_exists_lem_18 := (hV.core_arithmetic_iff_lem_1046 h2.le).mp h2
      rw [hV.core_arithmetic_eq_lem_10024 hC hR _ h2] at h3
      have e0 : β.2.nat_deg_exists_lem (M.red β.1 a ^ N) = 0 := by rw [β.2.artin_galois_eq_lem_18 hC.val_eq_lem_308 mvpoly_poly_tot_deg_exists_lem_18, h3, mul_zero]
      have e1 : M.red β.1 (a ^ N + M.par β) = M.red β.1 a ^ N + M.red β.1 (M.par β) := by
        rw [hV.zmod_le_lem_42 _ _ _ hp.le h_eq_hyp_4736.le, hV.abs_sum_le_lem_66 h2.le]
      have e2 : M.red β.1 (a ^ N + M.par β) ≠ 0 := by
        intro h
        rw [e1, add_eq_zero_iff_eq_neg] at h
        rw [h, β.2.artin_galois_eq_lem_102 hC.val_eq_lem_308, hx1] at e0
        exact one_ne_zero e0
      have matrix_linear_eq_lem_9940 := (hV.core_arithmetic_iff_lem_1046 (hV.core_arithmetic_le_lem_6336 hp.le h_eq_hyp_4736.le)).mpr e2
      have matrix_linear_eq_lem_662 := hM.sum_le_lem_1498 hC hR g1 β (nz matrix_linear_eq_lem_9940)
      rw [if_pos hβ, hV.core_arithmetic_eq_lem_10024 hC hR _ matrix_linear_eq_lem_9940, e1, β.2.core_arithmetic_eq_lem_19856 hC (pow_ne_zero _ mvpoly_poly_tot_deg_exists_lem_18) (by omega), e0,
        hV.core_arithmetic_ne_zero_lem_508 hC hR (g1 _) _ (a := M.par β) (by rwa [add_sub_cancel_right, map_pow]), h_step_hyp_62362] at matrix_linear_eq_lem_662
      have matrix_linear_eq_lem_8308 := M.core_arithmetic_le_lem_6458 hC (nz matrix_linear_eq_lem_9940) fun x hx =>
        hC.artinGaloisDef_482 _ _ _ _ _ _ (x.artin_galois_prop_lem_1450 hC (h1 x hx) N) (h_eq_hyp_5250.1 x hx)
      omega
    have ou : M.toCoreArithmeticNs3360.o Ω β.1 β.2 u = 0 := (hV.core_arithmetic_eq_lem_10024 hC hR _ hu1).trans (β.2.combinatorics_graph_eq_zero_lem_632 hC hu2)
    have v2 : M.v (S.matrix_linear_eq_lem_3368 β).1 u = 1 := by
      have h1 := A u det_eq_lem_190 hu1 ou
      have h2 := A u⁻¹ (fun x hx => x.core_arithmetic_ne_zero_lem_790 hC hu (hu0 x hx)) (by rw [map_inv₀, hu1, inv_one])
        (by rw [hV.core_arithmetic_eq_lem_3088 hC hR (g1 _) _ hu, ou, neg_zero])
      rw [map_inv₀] at h2
      exact le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le h1)).mp h2) h1
    have polynomial_rings_le_lem_1078 := hM.sum_le_lem_1498 hC hR g1 β hu
    rw [(M.core_arithmetic_iff_lem_914 hC hu det_eq_lem_190).mpr hu0, if_pos hβ, ou, zero_add, hV.core_arithmetic_eq_lem_10024 hC hR _ v2] at polynomial_rings_le_lem_1078
    have s1 := (S.matrix_linear_eq_lem_3368 β).2.core_arithmetic_eq_lem_11278 hC (a := M.red (S.matrix_linear_eq_lem_3368 β).1 u) (.inr polynomial_rings_le_lem_1078.le)
    generalize (S.matrix_linear_eq_lem_3368 β).2.val (M.red (S.matrix_linear_eq_lem_3368 β).1 u) = l at s1
    refine ⟨v2, ?_⟩
    by_cases hl : l = 1
    · rwa [hl, map_one] at s1
    exfalso
    obtain ⟨a0, a1, a2⟩ := D β (algebraMap L Ω l) hu1 hu2 (by
      rw [← map_one (algebraMap L Ω), ← map_sub, b.core_arithmetic_le_lem_50 (sub_ne_zero.mpr hl)]
      exact lt_irrefl _)
    replace a2 := a2 (b.artin_galois_exists_lem_4 l)
    have hle := (hV.ext (S.matrix_linear_eq_lem_3368 β).1 _).le.trans (b.artin_galois_exists_lem_4 l)
    rw [← hV.val_iff_lem_208, ← hV.core_arithmetic_eq_lem_7778 v2.le hle] at s1
    have h_step_hyp_57780 : ∀ x, M.Over x β → x.suppSumProdDef 0 (u - algebraMap Ω F (algebraMap L Ω l)) := fun x hx =>
      x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 (det_eq_lem_190 x hx) (x.artin_galois_eq_lem_1500 hC.val_fld_270 _)
    have a3 := le_antisymm (hV.core_arithmetic_le_lem_5036 v2.le hle) (A _ h_step_hyp_57780 a2 a1)
    generalize u - algebraMap Ω F (algebraMap L Ω l) = a at *
    have polynomial_rings_le_lem_1128 := hM.sum_le_lem_1498 hC hR g1 β a0
    have polynomial_rings_le_lem_1056 := s1.resolve_left ((hV.core_arithmetic_iff_lem_1046 a3.le).mp a3)
    rw [if_pos hβ, a1, zero_add, hV.core_arithmetic_eq_lem_10024 hC hR _ a3] at polynomial_rings_le_lem_1128
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.nat_deg_exists_lem a ≠ 0 := by
      by_contra h
      have := (M.core_arithmetic_iff_lem_914 hC a0 h_step_hyp_57780).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := coeff_eq_zero_lem_232 y hy
    obtain ⟨d1, d2, d3⟩ := log_height_finrank_ne_zero_lem_6 _ m1
    have d0 := nz d1
    have key := A (a * M.par β * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹) (fun x hx => .inr ?_)
      (by rw [map_mul, map_mul, map_inv₀, a2, h_eq_hyp_4736, d1]; simp) (by
        rw [hV.core_arithmetic_eq_lem_16186 hC hR (g1 _) _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hV.core_arithmetic_eq_lem_16186 hC hR (g1 _) _ a0 hx0,
          hV.core_arithmetic_eq_lem_3088 hC hR (g1 _) _ d0, hV.core_arithmetic_eq_lem_10024 hC hR _ d1, d2, hx1, a1, h_step_hyp_9448]
        rfl)
    · rw [map_mul, map_mul, map_inv₀, a3, one_mul, d3 hβ, ← div_eq_mul_inv,
        one_le_div₀ (zero_le.trans_lt (m1.2 hβ))] at key
      exact key.not_gt (m1.2 hβ)
    · rw [hC.val_eq_lem_308 _ _ x _ _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hC.val_eq_lem_308 _ _ x _ _ a0 hx0,
        x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 d0, log_height_finrank_exists_lem_10 hβ x hx]
      have abelianHeightsDef_526 := (h_step_hyp_57780 x hx).resolve_left a0
      by_cases hxy : x = y
      · subst hxy
        omega
      · have r1 := h_eq_hyp_5250.1 x hx
        have r2 := x.artin_galois_eq_lem_1500 hC.val_fld_270 (y.val (M.par β))
        have matrix_linear_le_lem_238 := (x.core_arithmetic_iff_lem_16 hC d0 (x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 r1 r2)).mp (by
          rw [x.artin_galois_mem_lem_14 hC r1 r2, x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816, sub_ne_zero]
          exact fun h => hxy ((linear_recurrence_le_lem_88 _ m1).unique ⟨hx, h⟩ ⟨hy, rfl⟩))
        omega
  refine ⟨fun x hx => ⟨hu0 x hx, ?_⟩, ?_⟩
  · by_contra h
    obtain ⟨a0, a1, -⟩ := D β _ hu1 hu2 h
    have a2 := (D (S.matrix_linear_eq_lem_3368 β) _ two.1 two.2 h).2.1
    have a3 := hM.sum_le_lem_1498 hC hR g1 β a0
    have polynomial_rings_le_lem_1128 := M.core_arithmetic_le_lem_4054 hC a0 (fun y hy => y.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 (det_eq_lem_190 y hy) (y.artin_galois_eq_lem_1500 hC.val_fld_270 _)) hx
    have polynomial_rings_le_lem_1056 := (x.core_arithmetic_eq_lem_11278 hC (det_eq_lem_190 x hx)).resolve_left a0
    rw [a1, a2, ite_self] at a3
    omega
  · rintro _ (rfl | rfl)
    exacts [⟨hu1, hu2⟩, two]

end Arithmetic2.CoreArithmeticNs3662.Local2
