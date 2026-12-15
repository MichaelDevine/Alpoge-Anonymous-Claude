import Proofs.MatrixLinear.PointBoundsFinrankStruct68
import Proofs.CoreArithmetic.ArtinGaloisNs1932CoreArithmeticEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds

open Module IntermediateField

namespace ArtinGaloisNs1932

theorem artin_galois_exists_lem_624 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
    {t : F} (h : IsAlgebraic Ω t) : ∃ c, algebraMap Ω F c = t := by
  have : Algebra.IsAlgebraic Ω Ω⟮t⟯ := isAlgebraic_adjoin_simple h.isIntegral
  have ht : t ∈ (⊥ : IntermediateField Ω F) :=
    eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮t⟯ ▸ mem_adjoin_simple_self Ω t
  exact mem_bot.1 ht

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

theorem artin_galois_le_lem_1498 (cl : LinearRecurrenceNs64) (X : Frame Ω F) {q₁ q₂ : F} (h₁ : q₁ ∈ matrixDef_200 Ω X.K)
    (h₂ : q₂ ∈ matrixDef_200 Ω X.K) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (core_arithmetic_eq_lem_300 Ω (q₂ / q₁)).artinGaloisDef_748 ≤ 2 * (genus Ω F : ℤ) - 2 := by
  classical
  rw [cl.val_fld_2362] at h₁ h₂
  have IsPolyCoeffNatDegLePred6 : (X.K + core_arithmetic_eq_lem_300 Ω q₁).deg_ne_lem = 2 * (genus Ω F : ℤ) - 2 := by
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, cl.val_fld_2456 Ω F X, cl.val_fld_6542 Ω F q₁ hq₁, add_zero]
  have ht : q₂ / q₁ ≠ 0 := div_ne_zero hq₂ hq₁
  have matrix_linear_exists_lem_288 : ∀ P : Place Ω F, max 0 (-(core_arithmetic_eq_lem_300 Ω (q₂ / q₁) P)) ≤ (X.K + core_arithmetic_eq_lem_300 Ω q₁) P := fun P => by
    have a₁ := (P.matrix_linear_iff_lem_570 hq₁).1 (h₁ P)
    have a₂ := (P.matrix_linear_iff_lem_570 hq₂).1 (h₂ P)
    rw [Finsupp.add_apply, supp_eq_lem cl.val_fld_6160 hq₁, supp_eq_lem cl.val_fld_6160 ht,
      P.sum_prod_ne_zero_lem_10 cl.val_eq_lem_308 hq₂ hq₁]
    omega
  rw [← IsPolyCoeffNatDegLePred6]
  unfold SchemesCurvesNs8.artinGaloisDef_748 SchemesCurvesNs8.deg_ne_lem
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => by simp,
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun _ _ => rfl]
  exact Finset.sum_le_sum fun P _ => matrix_linear_exists_lem_288 P

end ArtinGaloisNs1932

theorem artin_galois_eq_lem_9732 : IsConvexMeasureEqPred90 := by
  intro matrix_linear_eq_lem_7804 _ form g hg Ω F _ _ _ _ hG
  have := hG.polynomial_rings_mem_of_has_deriv_deriv_lem
  have := hG.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_182
  have cl := matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨-, h_mem_hyp_2074, -⟩ := form g hg Ω F hG
  obtain ⟨x, hxU, hxc⟩ : ∃ x ∈ mvpolyPolyDef_1390 Ω F, ∀ c : Ω, x ≠ algebraMap Ω F c := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, -⟩ := hG.polynomial_rings_mem_of_has_deriv_deriv_lem.prime_spectrum_abs_mem_lem
    have hle : Submodule.span Ω (mvpolyPolyDef_1390 Ω F : Set F) ≤ LinearMap.range (Algebra.linearMap Ω F) :=
      Submodule.span_le.2 fun u hu => by
        obtain ⟨c, hc⟩ := h u hu
        exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := hle (h_mem_hyp_2074 ▸ Submodule.mem_top : y ∈ Submodule.span Ω (mvpolyPolyDef_1390 Ω F : Set F))
    exact hy (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := cl.val_fld_2444 Ω F x hxc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have hst := ArtinGaloisNs1932.core_arithmetic_prop_lem_1446 cl X hxU
  have h_eq_hyp_2206 := cl.val_fld_1850 Ω F X 0
  rw [sub_zero, show (0 : SchemesCurvesNs8 Ω F).deg_ne_lem = 0 from Finsupp.sum_zero_index, hG.finrank_mem_lem_8] at h_eq_hyp_2206
  have hdim : 2 ≤ finrank Ω (matrixDef_200 Ω X.K) := by omega
  have := cl.val_fld_3990 Ω F X.K
  have coeff_ne_zero_of_val_lem : matrixDef_200 Ω X.K ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  obtain ⟨q₁, h_log_hyp_42, h_step_hyp_31960, h_le_hyp_978⟩ :=
    ArtinGaloisNs1932.matrix_linear_exists_of_submodule_lem_48 h_mem_hyp_2074 hst (W := ⊥) core_arithmetic_eq_lem_15176 (by rwa [Submodule.mem_bot])
  have h_ne_zero_hyp_1600 : q₁ ≠ 0 := by rwa [Submodule.mem_bot] at h_le_hyp_978
  obtain ⟨v', hv', h_mem_hyp_4088⟩ : ∃ v ∈ matrixDef_200 Ω X.K, v ∉ Submodule.span Ω {q₁} := by
    by_contra h
    push Not at h
    have := (Submodule.finrank_mono h).trans (finrank_span_singleton h_ne_zero_hyp_1600).le
    omega
  obtain ⟨q₂, h_log_hyp_164, h_step_hyp_35766, h_step_hyp_12528⟩ := ArtinGaloisNs1932.matrix_linear_exists_of_submodule_lem_48 h_mem_hyp_2074 hst hv' h_mem_hyp_4088
  have h_ne_zero_hyp_730 : q₂ ≠ 0 := fun h => h_step_hyp_12528 (h ▸ Submodule.zero_mem _)
  have hnc : ∀ c : Ω, q₂ / q₁ ≠ algebraMap Ω F c := fun c hc => by
    rw [div_eq_iff h_ne_zero_hyp_1600] at hc
    apply h_step_hyp_12528
    rw [hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨q₂ / q₁, div_mem h_log_hyp_164 h_log_hyp_42, fun halg => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := ArtinGaloisNs1932.artin_galois_exists_lem_624 halg
    exact hnc c hc.symm
  · have hb := ArtinGaloisNs1932.artin_galois_le_lem_1498 cl X h_step_hyp_31960 h_step_hyp_35766 h_ne_zero_hyp_1600 h_ne_zero_hyp_730
    rw [(cl.artinGaloisDef_748 Ω F _ hnc).2, hG.finrank_mem_lem_8] at hb
    omega

end Arithmetic2.CoreArithmeticNs3662.PointBounds
