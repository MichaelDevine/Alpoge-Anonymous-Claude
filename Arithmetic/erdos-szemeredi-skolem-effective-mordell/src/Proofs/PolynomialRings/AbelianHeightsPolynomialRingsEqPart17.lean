module

public import Proofs.ArtinGalois.AbelianHeightsMvpolyPoly572

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

namespace PolynomialRingsNs2026

variable {n : ℕ} (s : PolynomialRingsNs2026 n)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_790 (lam : Fin n → ℤ) (f : MvPolynomial (Fin n) ℤ) :
    mvpolyPolyDef_572 lam (rename Fin.castSucc f) = f := by
  unfold mvpolyPolyDef_572
  rw [aeval_rename]
  have : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext x
    simp
  rw [this, aeval_X_left_apply]

private theorem polynomial_rings_mem_lem_200 (h_mem_hyp_2802 : ∀ v ∈ s.leading.vars, s.IsArtinGaloisNePred16 v)
    (h_mem_hyp_3288 : ∀ v ∈ s.remainder.vars, s.IsMvpolyPolyNePred v) :
    ∀ v ∈ s.degDef_2.vars, s.IsMvpolyPolyNePred v := by
  classical
  intro v core_arithmetic_eq_lem_15176
  have hv' := vars_add_subset _ _ core_arithmetic_eq_lem_15176
  rcases Finset.mem_union.mp hv' with h1 | h1
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
    · exact (h_mem_hyp_2802 v h2).2
    · have h3 := vars_pow _ _ h2
      rw [vars_X] at h3
      rw [Finset.mem_singleton.mp h3]
      intro x _ hx
      exact (Fin.castSucc_lt_last x).ne' hx
  · exact h_mem_hyp_3288 v h1

end PolynomialRingsNs2026

theorem polynomial_rings_eq_lem_4516 : IsArtinGaloisEqPred1642 := by
  classical
  intro h_step_hyp_9506 h_step_hyp_56208 n P s hs f hf
  obtain ⟨⟨-, h_mem_hyp_2802, h_mem_hyp_3288, h_step_hyp_48774, h_step_hyp_27182, h_step_hyp_318, -, -⟩, hG, hO, -, -, -, artin_galois_exists_of_submodule_matrix_lem⟩ := hs
  set f' : MvPolynomial (Fin (n + 1)) ℤ := rename Fin.castSucc f with hf'
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℤ) := P.comap (mvpolyPolyDef_572 s.mvpolyPolyDef_320)
  have h_mem_hyp_2074 : Ideal.span s.equations ≤ J := by
    rw [Ideal.span_le]
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact hG
    · exact hO x hx
  have h_step_hyp_26212 : f' ∈ J := by
    change mvpolyPolyDef_572 s.mvpolyPolyDef_320 f' ∈ P
    rw [hf', PolynomialRingsNs2026.polynomial_rings_eq_of_mvpoly_poly_lem_790]
    exact hf
  let X' : Finset (Fin (n + 1)) := s.others.map Fin.castSuccEmb
  let h : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.lastCases 0 s.mvpolyPolyMvpolyDef_170
  have hX' : ∀ v, v ∈ X' ↔ ∃ x ∈ s.others, v = x.castSucc := by
    intro v
    simp only [X', Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩
  have hδ : ∀ v ∈ s.denominator.vars, v ∉ X' := by
    intro v core_arithmetic_eq_lem_15176 h_le_hyp_15368
    obtain ⟨x, hx, rfl⟩ := (hX' v).mp h_le_hyp_15368
    exact (h_step_hyp_27182 _ core_arithmetic_eq_lem_15176).2 x hx rfl
  have hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X' := by
    intro x hx v core_arithmetic_eq_lem_15176 h_le_hyp_15368
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    obtain ⟨y, hy, rfl⟩ := (hX' v).mp h_le_hyp_15368
    simp only [h, Fin.lastCases_castSucc] at core_arithmetic_eq_lem_15176
    exact h_step_hyp_318 x₀ hx₀ _ core_arithmetic_eq_lem_15176 y hy rfl
  set t : ℕ := s.denominator.totalDegree + ∑ x ∈ X', (h x).totalDegree
  obtain ⟨q₁, e, h_step_hyp_31960, -, -, hq₁⟩ := h_step_hyp_9506 (Fin (n + 1)) ℤ X' s.denominator h t hδ hh
    (Nat.le_add_right _ _)
    (fun x hx => le_add_left (Finset.single_le_sum (f := fun x => (h x).totalDegree)
      (fun _ _ => Nat.zero_le _) hx)) f'
  have hsum : ∑ x ∈ X', e x * (s.denominator * X x - h x) ∈ Ideal.span s.equations := by
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    apply Ideal.subset_span
    have : s.denominator * X x₀.castSucc - h x₀.castSucc = s.mvpolyPolyDef_740 x₀ := by
      simp [h, PolynomialRingsNs2026.mvpolyPolyDef_740]
    rw [this]
    exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx₀)
  set u : ℕ := s.leading.totalDegree + s.degDef_2.totalDegree
  obtain ⟨Q, r, log_height_le_lem_26, h_step_hyp_61260, -, -, -, h_step_hyp_27662⟩ := h_step_hyp_56208 (Fin (n + 1)) ℤ (Fin.last n) s.leading
    s.remainder s.degree u h_step_hyp_48774 (fun v core_arithmetic_eq_lem_15176 => (h_mem_hyp_2802 v core_arithmetic_eq_lem_15176).1) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) q₁
  have h_step_hyp_17858 : s.leading * X (Fin.last n) ^ s.degree + s.remainder = s.degDef_2 := rfl
  rw [h_step_hyp_17858] at log_height_le_lem_26 h_step_hyp_27662
  have h_step_hyp_61138 : s.degDef_2 ∈ Ideal.span s.equations :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h_mem_hyp_2672 : q₁ ∈ J := by
    have : q₁ = s.denominator ^ f'.totalDegree * f' -
        ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← hq₁]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ h_step_hyp_26212) (h_mem_hyp_2074 hsum)
  have h_mem_hyp_1882 : r ∈ J := by
    have : r = s.leading ^ (q₁.totalDegree + 1) * q₁ - Q * s.degDef_2 := by
      rw [log_height_le_lem_26]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ h_mem_hyp_2672) (J.mul_mem_left _ (h_mem_hyp_2074 h_step_hyp_61138))
  have hr0 : r = 0 := by
    refine artin_galois_exists_of_submodule_matrix_lem r ?_ h_step_hyp_61260 h_mem_hyp_1882
    intro v core_arithmetic_eq_lem_15176
    rcases h_step_hyp_27662 v core_arithmetic_eq_lem_15176 with h1 | h1
    · intro x hx hvx
      exact h_step_hyp_31960 v h1 ((hX' v).mpr ⟨x, hx, hvx⟩)
    · exact s.polynomial_rings_mem_lem_200 h_mem_hyp_2802 h_mem_hyp_3288 v h1
  rw [hr0, add_zero] at log_height_le_lem_26
  set k₁ : ℕ := q₁.totalDegree + 1
  set m : ℕ := f'.totalDegree
  have h_eq_hyp_1326 : s.leading ^ k₁ * s.denominator ^ m * f' ∈ Ideal.span s.equations := by
    have : s.leading ^ k₁ * s.denominator ^ m * f' = Q * s.degDef_2 +
        s.leading ^ k₁ * ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← log_height_le_lem_26, ← hq₁]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h_step_hyp_61138) (Ideal.mul_mem_left _ _ hsum)
  refine ⟨k₁ + m, ?_⟩
  have : (s.leading * s.denominator) ^ (k₁ + m) * f' =
      s.leading ^ m * s.denominator ^ k₁ * (s.leading ^ k₁ * s.denominator ^ m * f') := by
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ h_eq_hyp_1326

end Arithmetic2.AbelianHeights
