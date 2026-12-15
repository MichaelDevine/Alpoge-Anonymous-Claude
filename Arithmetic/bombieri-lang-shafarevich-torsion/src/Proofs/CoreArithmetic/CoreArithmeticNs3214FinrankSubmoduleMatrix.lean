import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs42
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace SmoothHypersurfaces.CoreArithmeticNs3214
namespace BinaryPolynomial
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h : WittSubspaceLawsNs2 S)

theorem finrank_submodule_matrix_exists_lem (u : S) : h.H (h.H u) = h.H u := by
  have e : h.H * (h.H + (h.D * h.D' + h.D' * h.D) * h.G) = h.H * 1 := by rw [h.split]
  rw [mul_add, ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, h.HD, h.prop_fld_1340, zero_mul, zero_mul, add_zero, zero_mul, add_zero, mul_one] at e
  exact LinearMap.congr_fun e u

theorem le (u : S) : ‖h.H u‖ ≤ ‖u‖ := by
  have a := norm_inner_le_norm (𝕜 := ℂ) u (h.H (h.H u))
  rw [← h.val_fld_5090, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm, finrank_submodule_matrix_exists_lem] at a
  rcases (norm_nonneg (h.H u)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg u
  · exact le_of_mul_le_mul_right a z
end BinaryPolynomial

theorem core_arithmetic_eq_lem_13684 : WittSubspaceNs56 → MatrixLinearStruct110 := by
  intro polynomial_rings_eq_lem_2330 S _ _ h h₁ P P' x x' A A' δ N
  have := h₁.fin
  refine ⟨?_, fun u u1 u0 => ?_⟩
  · have ex : ∀ β, ∃ w ∈ (LinearMap.range h₁.H : Set S), ConvexMeasureNs1172 h h₁ A (h.H β) w := fun β =>
      cauchySeq_tendsto_of_isComplete (LinearMap.range h₁.H).complete_of_finiteDimensional (fun n => ⟨_, rfl⟩)
        (cauchySeq_of_le_geometric δ ‖h.H β‖ (by linarith [N.small]) fun n => by
          have b := ((polynomial_rings_eq_lem_2330 S h h₁ P P' x x' A A' δ N _ (BinaryPolynomial.finrank_submodule_matrix_exists_lem h β)).1 n).2.2.2
          rw [dist_comm, dist_eq_norm, ← map_sub, Finset.sum_range_succ, add_sub_cancel_left, mul_comm]
          refine (BinaryPolynomial.le h₁ _).trans (le_trans ?_ b)
          rw [normDef_18, add_assoc]
          exact le_add_of_nonneg_right (by positivity))
    choose w abelianHeightsDef_260 complexAnalyticDef_38 using ex
    refine ⟨linearMapOfTendsto (l := atTop) w (fun n => h₁.H ∘ₗ (∑ k ∈ Finset.range n, h.term A k) ∘ₗ h.H) (tendsto_pi_nhds.2 fun β => ?_), fun β hβ => ⟨?_, ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      exact complexAnalyticDef_38 β
    · have := complexAnalyticDef_38 β
      rwa [hβ] at this
    · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := abelianHeightsDef_260 β
      show h₁.H (w β) = w β
      rw [← core_arithmetic_eq_lem_15176, BinaryPolynomial.finrank_submodule_matrix_exists_lem]
  have d : h.D u + A u = 0 := by
    have := LinearMap.congr_fun h₁.prop_fld_668 u
    rwa [Module.End.mul_apply, u1, N.artin_galois_eq_lem_4724] at this
  have d' : h.D' u + A' u = 0 := by
    have := LinearMap.congr_fun h₁.prop_fld_1782 u
    rwa [Module.End.mul_apply, u1, N.prop_fld_198] at this
  have g := h.abelian_heights_eq_lem_3072 u
  have b := N.bound u
  have b' := N.bound' u
  rw [u0, sub_zero] at g
  rw [eq_neg_of_add_eq_zero_right d, norm_neg] at b
  rw [eq_neg_of_add_eq_zero_right d', norm_neg] at b'
  have p : 0 ≤ normDef_18 h.D h.D' u := by rw [normDef_18]; positivity
  have q := mul_le_mul_of_nonneg_right N.small p
  rw [normDef_18] at *
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg (h.D u), norm_nonneg (h.D' u)])
end SmoothHypersurfaces.CoreArithmeticNs3214
