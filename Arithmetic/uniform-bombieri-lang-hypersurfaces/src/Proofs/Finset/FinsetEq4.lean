import Proofs.General.AuxLemmas772

namespace aux_sym_5167.aux_sym_7962.Order

open Equiv

variable {d : ℕ}

private lemma aux_eq_lem_3296 {π : Perm (Fin d)} {φ φ' : MulAut (aux_sym_348 d)} (h : AuxNs1031 π φ) (h' : AuxNs1031 π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

private lemma aux_lem_28803 : AuxNs1031 (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [aux_sym_160, aux_sym_133]

private lemma aux_lt_lem_533 {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (aux_sym_8036 : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem aux_lem_14145 : auxDef_12029 := by
  intro h_step_37475 h_step_45479 h_step_23585 d
  have hex : ∀ π : Perm (Fin d), ∃ φ : MulAut (aux_sym_348 d), AuxNs1031 π φ ∧ (∀ g, aux_decl_501 (φ g) = aux_decl_501 g) ∧
      ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
        φ (aux_sym_160 P) = aux_sym_160 (P.map π.toEmbedding) := by
    refine h_step_23585 d _ ⟨1, aux_lem_28803, fun g => rfl, fun P _ => ?_⟩ ?_
    · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
        ext x
        simp only [Finset.mem_map_equiv]
        exact Iff.rfl
      rw [hP]
      rfl
    · rintro π a b hab hlt ⟨ψ, hψ, h_step_41403, h_step_34678⟩
      obtain ⟨φ, hφ⟩ := (h_step_37475 d a b).1 hab
      refine ⟨φ * ψ, ((h_step_37475 d a b).2 φ hφ).2 π ψ hlt hψ, fun g => ?_, fun P hP => ?_⟩
      · rw [MulAut.mul_apply, h_step_45479 d a b φ hφ, h_step_41403]
      · have h_step_19531 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
          refine aux_lt_lem_533 hab (hP p hp q hq hqp) ?_
          rintro ⟨h1, h2⟩
          have e1 : q = π⁻¹ b := by rw [← h1]; simp
          have e2 : p = π⁻¹ a := by rw [← h2]; simp
          rw [e1, e2] at hqp
          exact lt_asymm hqp hlt
        have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
          intro hb
          rw [Finset.mem_map_equiv] at hb ⊢
          by_contra ha
          have := hP _ hb _ ha hlt
          simp [Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
        rw [MulAut.mul_apply, h_step_34678 P h_step_19531, ((h_step_37475 d a b).2 φ hφ).1 _ hba, Finset.map_map]
        rfl
  choose lift hlift h_step_11964 h_step_3480 using hex
  refine ⟨lift, ?_, h_step_11964, h_step_3480⟩
  have key : ∀ π' : Perm (Fin d), ∀ π, auxDef_8143 π π' → ∀ ψ, AuxNs1031 π ψ → AuxNs1031 (π' * π) (lift π' * ψ) := by
    refine h_step_23585 d (fun π' => ∀ π, auxDef_8143 π π' → ∀ ψ, AuxNs1031 π ψ → AuxNs1031 (π' * π) (lift π' * ψ)) ?_ ?_
    · intro π _ ψ hψ
      rw [aux_eq_lem_3296 (hlift 1) aux_lem_28803]
      simpa using hψ
    · rintro π' a b hab hlt IH π aux_sym_1264 ψ hψ
      obtain ⟨φ, hφ⟩ := (h_step_37475 d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        aux_eq_lem_3296 (hlift _) (((h_step_37475 d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have h_step_10283 : auxDef_8143 π π' := fun p q hpq hinv => by
        refine aux_lt_lem_533 hab (by simpa [Perm.mul_apply] using aux_sym_1264 p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := aux_sym_1264 _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((h_step_37475 d a b).2 φ hφ).2 _ _ hlt' (IH π h_step_10283 ψ hψ)
  intro π π' h
  exact aux_eq_lem_3296 (hlift _) (key π' π h (lift π) (hlift π))

end aux_sym_5167.aux_sym_7962.Order
