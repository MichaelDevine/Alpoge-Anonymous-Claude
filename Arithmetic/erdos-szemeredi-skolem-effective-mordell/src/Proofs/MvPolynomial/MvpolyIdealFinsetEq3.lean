module

public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly60

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

namespace AuxNs6050

variable {n : ℕ} (s : AuxNs6050 n)

private theorem eq_of_mvpoly_lem_181 (lam : Fin n → ℤ) (f : MvPolynomial (Fin n) ℤ) :
    mvpolyAlgHomAevalDef_12 lam (rename Fin.castSucc f) = f := by
  unfold mvpolyAlgHomAevalDef_12
  rw [aeval_rename]
  have : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext x
    simp
  rw [this, aeval_X_left_apply]

private theorem aux_sym_3446 (h_step_36271 : ∀ v ∈ s.leading.vars, s.auxDef_9500 v)
    (h_step_42704 : ∀ v ∈ s.remainder.vars, s.auxDef_509 v) :
    ∀ v ∈ s.auxDef_5703.vars, s.auxDef_509 v := by
  classical
  intro v aux_sym_6589
  have hv' := vars_add_subset _ _ aux_sym_6589
  rcases Finset.mem_union.mp hv' with h1 | h1
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
    · exact (h_step_36271 v h2).2
    · have h3 := vars_pow _ _ h2
      rw [vars_X] at h3
      rw [Finset.mem_singleton.mp h3]
      intro x _ hx
      exact (Fin.castSucc_lt_last x).ne' hx
  · exact h_step_42704 v h1

end AuxNs6050

theorem aux_lem_20491 : auxDef_10469 := by
  classical
  intro h_step_8352 h_step_49761 n P s hs f hf
  obtain ⟨⟨-, h_step_36271, h_step_42704, h_step_43170, h_step_24040, h_step_250, -, -⟩, hG, hO, -, -, -, aux_sym_2099⟩ := hs
  set f' : MvPolynomial (Fin (n + 1)) ℤ := rename Fin.castSucc f with hf'
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℤ) := P.comap (mvpolyAlgHomAevalDef_12 s.aux_sym_2463)
  have h_step_26873 : Ideal.span s.equations ≤ J := by
    rw [Ideal.span_le]
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact hG
    · exact hO x hx
  have h_step_23171 : f' ∈ J := by
    change mvpolyAlgHomAevalDef_12 s.aux_sym_2463 f' ∈ P
    rw [hf', AuxNs6050.eq_of_mvpoly_lem_181]
    exact hf
  let X' : Finset (Fin (n + 1)) := s.others.map Fin.castSuccEmb
  let h : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.lastCases 0 s.aux_sym_4433
  have hX' : ∀ v, v ∈ X' ↔ ∃ x ∈ s.others, v = x.castSucc := by
    intro v
    simp only [X', Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩
  have hδ : ∀ v ∈ s.denominator.vars, v ∉ X' := by
    intro v aux_sym_6589 h_step_55785
    obtain ⟨x, hx, rfl⟩ := (hX' v).mp h_step_55785
    exact (h_step_24040 _ aux_sym_6589).2 x hx rfl
  have hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X' := by
    intro x hx v aux_sym_6589 h_step_55785
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    obtain ⟨y, hy, rfl⟩ := (hX' v).mp h_step_55785
    simp only [h, Fin.lastCases_castSucc] at aux_sym_6589
    exact h_step_250 x₀ hx₀ _ aux_sym_6589 y hy rfl
  set t : ℕ := s.denominator.totalDegree + ∑ x ∈ X', (h x).totalDegree
  obtain ⟨q₁, e, h_step_28181, -, -, hq₁⟩ := h_step_8352 (Fin (n + 1)) ℤ X' s.denominator h t hδ hh
    (Nat.le_add_right _ _)
    (fun x hx => le_add_left (Finset.single_le_sum (f := fun x => (h x).totalDegree)
      (fun _ _ => Nat.zero_le _) hx)) f'
  have hsum : ∑ x ∈ X', e x * (s.denominator * X x - h x) ∈ Ideal.span s.equations := by
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    apply Ideal.subset_span
    have : s.denominator * X x₀.castSucc - h x₀.castSucc = s.mvpolyDef_168 x₀ := by
      simp [h, AuxNs6050.mvpolyDef_168]
    rw [this]
    exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx₀)
  set u : ℕ := s.leading.totalDegree + s.auxDef_5703.totalDegree
  obtain ⟨Q, r, aux_sym_2075, h_step_54200, -, -, -, h_step_24458⟩ := h_step_49761 (Fin (n + 1)) ℤ (Fin.last n) s.leading
    s.remainder s.degree u h_step_43170 (fun v aux_sym_6589 => (h_step_36271 v aux_sym_6589).1) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) q₁
  have h_step_15761 : s.leading * X (Fin.last n) ^ s.degree + s.remainder = s.auxDef_5703 := rfl
  rw [h_step_15761] at aux_sym_2075 h_step_24458
  have h_step_54096 : s.auxDef_5703 ∈ Ideal.span s.equations :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h_step_34388 : q₁ ∈ J := by
    have : q₁ = s.denominator ^ f'.totalDegree * f' -
        ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← hq₁]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ h_step_23171) (h_step_26873 hsum)
  have h_step_23810 : r ∈ J := by
    have : r = s.leading ^ (q₁.totalDegree + 1) * q₁ - Q * s.auxDef_5703 := by
      rw [aux_sym_2075]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ h_step_34388) (J.mul_mem_left _ (h_step_26873 h_step_54096))
  have hr0 : r = 0 := by
    refine aux_sym_2099 r ?_ h_step_54200 h_step_23810
    intro v aux_sym_6589
    rcases h_step_24458 v aux_sym_6589 with h1 | h1
    · intro x hx hvx
      exact h_step_28181 v h1 ((hX' v).mpr ⟨x, hx, hvx⟩)
    · exact s.aux_sym_3446 h_step_36271 h_step_42704 v h1
  rw [hr0, add_zero] at aux_sym_2075
  set k₁ : ℕ := q₁.totalDegree + 1
  set m : ℕ := f'.totalDegree
  have h_step_7688 : s.leading ^ k₁ * s.denominator ^ m * f' ∈ Ideal.span s.equations := by
    have : s.leading ^ k₁ * s.denominator ^ m * f' = Q * s.auxDef_5703 +
        s.leading ^ k₁ * ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← aux_sym_2075, ← hq₁]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h_step_54096) (Ideal.mul_mem_left _ _ hsum)
  refine ⟨k₁ + m, ?_⟩
  have : (s.leading * s.denominator) ^ (k₁ + m) * f' =
      s.leading ^ m * s.denominator ^ k₁ * (s.leading ^ k₁ * s.denominator ^ m * f') := by
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ h_step_7688

end aux_sym_5167.aux_sym_6953
