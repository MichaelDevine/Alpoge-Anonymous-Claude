module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs4518

namespace PolyFinsetNs2

theorem aux_eq_lem_77 (f : aux_sym_3199) (z : ℤ × ℤ) : val (-f) z = -val f z := by
  simp [val, ev]

theorem aux_lem_26899 {f : aux_sym_3199} {S : Set (ℚ × ℚ)} (h : auxDef_10555 f S) : auxDef_10555 (-f) S := by
  obtain ⟨H, δ, C, hH, hδ, hb⟩ := h
  refine ⟨H, δ, C, hH, hδ, fun N hN T hT => hb N hN T fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT z hz
  exact ⟨h1, h2, by simpa [aux_eq_lem_77] using h3⟩

end PolyFinsetNs2

open PolyFinsetNs2 in
theorem aux_sym_10472 : auxDef_3500 := by
  intro hW h_step_46992 h_step_23429 h_step_5373 h_step_34479 h_step_43054 h_step_35481 f hf
  obtain ⟨hmaps, hinj, hsurj⟩ := hf
  have hInj : Function.Injective (val f) := fun a b h => hinj (Set.mem_univ a) (Set.mem_univ b) h
  have hpre : ∀ m : ℤ, ∃ z, val f z = m := fun m => by
    obtain ⟨z, -, hz⟩ := hsurj ⟨m, rfl⟩
    exact ⟨z, hz⟩
  rcases hW f with hS | hL | hT | ⟨hQ, -⟩
  · obtain ⟨L, n₀, hL⟩ := h_step_46992 f Set.univ (Or.inr rfl) hS fun n => by
      obtain ⟨z, hz⟩ := hpre n
      exact ⟨z, Set.mem_univ _, by simpa using hz⟩
    obtain ⟨L', n₁, hL'⟩ := h_step_46992 (-f) Set.univ (Or.inr rfl) (aux_lem_26899 hS) fun n => by
      obtain ⟨z, hz⟩ := hpre (-n)
      exact ⟨z, Set.mem_univ _, by simp [aux_eq_lem_77, hz]⟩
    choose pt aux_sym_2202 using hpre
    obtain ⟨x, y, hxy⟩ := h_step_23429 (L ∪ L' ∪ (Finset.Ioo (-(n₁ : ℤ)) n₀).image
      fun m => (Polynomial.C ((pt m).1 : ℚ), Polynomial.C ((pt m).2 : ℚ)))
    obtain ⟨m, hm⟩ := hmaps (Set.mem_univ ((x : ℤ), (y : ℤ)))
    by_cases h0 : (n₀ : ℤ) ≤ m
    · obtain ⟨l, hl, z, -, hz, h_step_26775⟩ := hL m.toNat (by omega)
      have e : ((m.toNat : ℕ) : ℚ) = m := by
        rw [show ((m.toNat : ℕ) : ℚ) = ((m.toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
      have h_step_9658 : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst h_step_9658
      exact hxy l (by simp [hl]) _ (by simpa using h_step_26775)
    by_cases h1 : m ≤ -(n₁ : ℤ)
    · obtain ⟨l, hl, z, -, hz, h_step_26775⟩ := hL' (-m).toNat (by omega)
      have e : (((-m).toNat : ℕ) : ℚ) = -m := by
        rw [show (((-m).toNat : ℕ) : ℚ) = (((-m).toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      rw [aux_eq_lem_77] at hz
      have h_step_9658 : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst h_step_9658
      exact hxy l (by simp [hl]) _ (by simpa using h_step_26775)
    · have hp : pt m = ((x : ℤ), (y : ℤ)) := hInj (by rw [aux_sym_2202, hm])
      refine hxy _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)) 0 ?_
      simp [hp]
  · exact h_step_5373 f Set.univ hL fun a _ b _ h => hInj h
  · obtain ⟨n, hn⟩ := h_step_35481 f (h_step_43054 f hT)
    obtain ⟨z, hz⟩ := hpre n
    exact hn ⟨z, by simpa using hz⟩
  · exact h_step_34479 f hQ hInj

end aux_sym_5167.AuxNs288.AuxNs4518
