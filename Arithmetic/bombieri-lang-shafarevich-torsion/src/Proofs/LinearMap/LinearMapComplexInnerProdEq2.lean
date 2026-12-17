import Proofs.Submodule.SubmoduleLinearMapComplex4
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace aux_sym_4033.aux_sym_8701
namespace aux_sym_3199
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h : aux_sym_3661 S)

theorem aux_decl_110 (u : S) : h.H (h.H u) = h.H u := by
  have e : h.H * (h.H + (h.D * h.D' + h.D' * h.D) * h.G) = h.H * 1 := by rw [h.split]
  rw [mul_add, ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, h.HD, h.fld_1705, zero_mul, zero_mul, add_zero, zero_mul, add_zero, mul_one] at e
  exact LinearMap.congr_fun e u

theorem le (u : S) : ‖h.H u‖ ≤ ‖u‖ := by
  have a := norm_inner_le_norm (𝕜 := ℂ) u (h.H (h.H u))
  rw [← h.fld_2243, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm, aux_decl_110] at a
  rcases (norm_nonneg (h.H u)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg u
  · exact le_of_mul_le_mul_right a z
end aux_sym_3199

theorem aux_lem_17696 : AuxNs347 → complexInnerProdNormDef_5 := by
  intro aux_sym_3644 S _ _ h h₁ P P' x x' A A' δ N
  have := h₁.fin
  refine ⟨?_, fun u u1 u0 => ?_⟩
  · have ex : ∀ β, ∃ w ∈ (LinearMap.range h₁.H : Set S), AuxNs3724 h h₁ A (h.H β) w := fun β =>
      cauchySeq_tendsto_of_isComplete (LinearMap.range h₁.H).complete_of_finiteDimensional (fun n => ⟨_, rfl⟩)
        (cauchySeq_of_le_geometric δ ‖h.H β‖ (by linarith [N.small]) fun n => by
          have b := ((aux_sym_3644 S h h₁ P P' x x' A A' δ N _ (aux_sym_3199.aux_decl_110 h β)).1 n).2.2.2
          rw [dist_comm, dist_eq_norm, ← map_sub, Finset.sum_range_succ, add_sub_cancel_left, mul_comm]
          refine (aux_sym_3199.le h₁ _).trans (le_trans ?_ b)
          rw [aux_sym_7789, add_assoc]
          exact le_add_of_nonneg_right (by positivity))
    choose w aux_sym_3055 aux_sym_2416 using ex
    refine ⟨linearMapOfTendsto (l := atTop) w (fun n => h₁.H ∘ₗ (∑ k ∈ Finset.range n, h.term A k) ∘ₗ h.H) (tendsto_pi_nhds.2 fun β => ?_), fun β hβ => ⟨?_, ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      exact aux_sym_2416 β
    · have := aux_sym_2416 β
      rwa [hβ] at this
    · obtain ⟨v, aux_sym_6589⟩ := aux_sym_3055 β
      show h₁.H (w β) = w β
      rw [← aux_sym_6589, aux_sym_3199.aux_decl_110]
  have d : h.D u + A u = 0 := by
    have := LinearMap.congr_fun h₁.aux_sym_3495 u
    rwa [Module.End.mul_apply, u1, N.aux_sym_5234] at this
  have d' : h.D' u + A' u = 0 := by
    have := LinearMap.congr_fun h₁.fld_2250 u
    rwa [Module.End.mul_apply, u1, N.fld_232] at this
  have g := h.aux_sym_10411 u
  have b := N.bound u
  have b' := N.bound' u
  rw [u0, sub_zero] at g
  rw [eq_neg_of_add_eq_zero_right d, norm_neg] at b
  rw [eq_neg_of_add_eq_zero_right d', norm_neg] at b'
  have p : 0 ≤ aux_sym_7789 h.D h.D' u := by rw [aux_sym_7789]; positivity
  have q := mul_le_mul_of_nonneg_right N.small p
  rw [aux_sym_7789] at *
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg (h.D u), norm_nonneg (h.D' u)])
end aux_sym_4033.aux_sym_8701
