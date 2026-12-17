import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.NumberField.NumberFieldPlaceMvpolyEq28

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxNs9 Module NumberField AuxNs5946 MvPolynomial

open AuxNs6327 in
theorem aux_sym_4907 : auxDef_10988 := by
  rintro aux_sym_5374 ⟨c₁, t1, h_step_1523⟩ ⟨c₀, aux_sym_6077, hE⟩
  have aux_sym_7413 : AuxNs5212 fun p : ℕ × ℕ × ℕ × AuxNs4607 => aux_decl_401 (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1)) :=
    AuxNs5212.aux_lem_29364 (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
  refine ⟨fun p => c₀ (c₁ (p.1, p.2.1), p.2.1, p.2.2.1, aux_decl_401 (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1))),
    aux_sym_6077.comp (AuxNs5212.aux_sym_352 (by fun_prop) (AuxNs5212.aux_sym_352 (by fun_prop) (AuxNs5212.aux_sym_352 (by fun_prop) aux_sym_7413))),
    fun d s A ε hε a₀ hA => ?_⟩
  obtain ⟨D, h_step_3241, hD⟩ := h_step_1523 d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, h_step_1054, hZc, aux_sym_5944⟩ := hE D s A (ε / (s * D + 1)) hε' a₀ hA
  refine ⟨Z, h_step_1054, by subst h_step_3241; exact hZc, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, h_step_10826, hFE, h_step_36039, hγ⟩ := hD F hF b hb
  choose b' hb' using h_step_36039
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have aux_sym_8036 : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨aux_sym_6200, aux_sym_4620⟩, h_step_12015, h_step_12022, aux_sym_7774⟩ := aux_sym_5944 E b' h_step_10826 hinj aux_sym_8036
  have h_step_8519 : 0 ≤ ht (fun i => up (b' i)) :=
    (aux_sym_5374.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (aux_sym_5374.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_10826) h_step_8519
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v aux_sym_6589 p hp hvp => ?_⟩⟩
  · have h_step_51736 : aeval b' p = 0 := (algebraMap E aux_sym_7787).injective (by rw [map_zero, ← h0]; exact (aeval_eq_of_mvpoly_lem_89 b' p).symm)
    have := aux_sym_6200 a p hp h_step_51736
    have hg : ∀ i, aux_sym_5438 (fun i => up (b' i)) p i = up (aux_sym_5438 b' p i) := fun i => aeval_eq_of_mvpoly_lem_89 b' (pderiv i p)
    calc ∑ i, up (u a i) * aux_sym_5438 (fun i => up (b' i)) p i = ∑ i, up (u a i * aux_sym_5438 b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * aux_sym_5438 b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E aux_sym_7787)
  · rcases aux_sym_4620 n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := aeval_eq_of_mvpoly_lem_89 (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E aux_sym_7787))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := aux_sym_7787)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E aux_sym_7787).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← h_step_12015 φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := h_step_12022 (InfinitePlace.mk (σ.comp (algebraMap E aux_sym_7787))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E aux_sym_7787)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (aux_sym_326 (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E aux_sym_7787)) (aux_sym_326 b' (u a) π)‖ := by rw [aux_eq_lem_16050]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := aux_sym_5374.restrict E v aux_sym_6589 ⟨p, hp.ne_zero, hvp⟩
    have aux_sym_2101 : l (p : E) < 1 := by
      have := (aux_sym_158 ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact of_place_lem_21 ht htv b' u p (aux_sym_7774 l p hp aux_sym_2101)

end aux_sym_5167.aux_sym_7037
