import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.WittSubspace.WittSubspaceNs2WittSubspaceEqPart3

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceNs2 Module NumberField DynamicalSetting MvPolynomial

open WittSubspaceNs1114 in
theorem witt_subspace_eq_lem_1514 : IsWittSubspaceEqPred1228 := by
  rintro PolynomialRingsStruct220 ⟨c₁, t1, h_eq_hyp_244⟩ ⟨c₀, prod_eq_of_matrix_sum_lem, hE⟩
  have core_arithmetic_eq_lem_17194 : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ × ArtinGaloisNs2132 => expDef_4 (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1)) :=
    ArtinGaloisNs2378.core_arithmetic_eq_lem_22710 (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
  refine ⟨fun p => c₀ (c₁ (p.1, p.2.1), p.2.1, p.2.2.1, expDef_4 (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1))),
    prod_eq_of_matrix_sum_lem.comp (ArtinGaloisNs2378.mvpoly_poly_eq_lem_28 (by fun_prop) (ArtinGaloisNs2378.mvpoly_poly_eq_lem_28 (by fun_prop) (ArtinGaloisNs2378.mvpoly_poly_eq_lem_28 (by fun_prop) core_arithmetic_eq_lem_17194))),
    fun d s A ε hε a₀ hA => ?_⟩
  obtain ⟨D, h_step_hyp_3686, hD⟩ := h_eq_hyp_244 d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, h_diff_hyp, hZc, IsConvexMeasureExistsPred82⟩ := hE D s A (ε / (s * D + 1)) hε' a₀ hA
  refine ⟨Z, h_diff_hyp, by subst h_step_hyp_3686; exact hZc, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, h_le_hyp_2940, hFE, h_eq_hyp_6258, hγ⟩ := hD F hF b hb
  choose b' hb' using h_eq_hyp_6258
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have coeff_ne_zero_of_val_lem : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨val_fld_3716, val_fld_2744⟩, h_zmod_eq_hyp_14, h_le_hyp_3290, core_arithmetic_le_lem_4802⟩ := IsConvexMeasureExistsPred82 E b' h_le_hyp_2940 hinj coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_280 : 0 ≤ ht (fun i => up (b' i)) :=
    (PolynomialRingsStruct220.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (PolynomialRingsStruct220.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_2940) h_ne_zero_hyp_280
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v core_arithmetic_eq_lem_15176 p hp hvp => ?_⟩⟩
  · have h_deriv_hyp_28 : aeval b' p = 0 := (algebraMap E ArtinGaloisStruct462).injective (by rw [map_zero, ← h0]; exact (witt_subspace_eq_of_mvpoly_poly_lem_164 b' p).symm)
    have := val_fld_3716 a p hp h_deriv_hyp_28
    have hg : ∀ i, deriv_sum_eq_lem_42 (fun i => up (b' i)) p i = up (deriv_sum_eq_lem_42 b' p i) := fun i => witt_subspace_eq_of_mvpoly_poly_lem_164 b' (pderiv i p)
    calc ∑ i, up (u a i) * deriv_sum_eq_lem_42 (fun i => up (b' i)) p i = ∑ i, up (u a i * deriv_sum_eq_lem_42 b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * deriv_sum_eq_lem_42 b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E ArtinGaloisStruct462)
  · rcases val_fld_2744 n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := witt_subspace_eq_of_mvpoly_poly_lem_164 (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E ArtinGaloisStruct462))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := ArtinGaloisStruct462)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E ArtinGaloisStruct462).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← h_zmod_eq_hyp_14 φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := h_le_hyp_3290 (InfinitePlace.mk (σ.comp (algebraMap E ArtinGaloisStruct462))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E ArtinGaloisStruct462)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (convex_measure_le_lem_54 (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E ArtinGaloisStruct462)) (convex_measure_le_lem_54 b' (u a) π)‖ := by rw [witt_subspace_eq_lem_3450]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := PolynomialRingsStruct220.restrict E v core_arithmetic_eq_lem_15176 ⟨p, hp.ne_zero, hvp⟩
    have combinatorics_graph_ne_zero_lem_98 : l (p : E) < 1 := by
      have := (val_mem_lem ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact witt_subspace_eq_of_fin_place_lem_90 ht htv b' u p (core_arithmetic_le_lem_4802 l p hp combinatorics_graph_ne_zero_lem_98)

end Arithmetic2.EffectiveForm
