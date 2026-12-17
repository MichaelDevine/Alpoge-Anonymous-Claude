import Proofs.NumberField.NumberFieldMvpolyMatrix94

noncomputable section

namespace aux_sym_5167.AuxNs228

open MvPolynomial NumberField Height Module V.aux_sym_7037

def aux_decl_1020 (_ : Fin 1) : MvPolynomial (Fin 2) ℤ := X 0 * X 1 * (X 1 + -X 0)

theorem mvpoly_aeval_ne_zero_lem_12 (S : AuxNs2966 1) (pos : 0 < S.n) :
    ∃ q ≠ 0, ∀ i, S.AuxNs6166 aux_decl_1020 1 0 (aeval S.x (X i : MvPolynomial (Fin 2) ℤ) ^ 1 * q) := by
  have hT : ∀ i, S.T i = 1 := fun i => by
    by_contra h
    have := S.dual i i
    rw [show S.T i = 0 from (by decide : ∀ b : Fin 2, b ≠ 1 → b = 0) _ h, S.one] at this
    simp at this
  have : Subsingleton (Fin S.n) := ⟨fun i j => S.basis.1.injective (by simp [hT])⟩
  let o : Fin S.n := ⟨0, pos⟩
  have hD : S.D o (S.x 1) = 1 := by simpa [hT] using S.dual o o
  have x₀ : S.x 1 ≠ 0 := fun h => by simp [h] at hD
  have x₁ : S.x 1 - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at hD
  have aux_sym_10069 : ∀ a, S.aux_sym_219 (fun _ => a) = S.D o a / a := fun a => Matrix.det_eq_elem_of_subsingleton _ o
  have v₀ : S.aux_sym_219 (fun _ => 1 - (S.x 1)⁻¹) = (S.x 1 * (S.x 1 - 1))⁻¹ := by
    simp only [aux_sym_10069, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_inv, hD, smul_eq_mul]
    field_simp
    ring
  have v₁ : S.aux_sym_219 (fun _ => S.x 1 - 1) = (S.x 1 - 1)⁻¹ := by simp [aux_sym_10069, hD]
  refine ⟨(S.x 1 * (S.x 1 - 1))⁻¹, inv_ne_zero (mul_ne_zero x₀ x₁), fun i O b _ hb hx => ?_⟩
  have units : (∃ j, O.valuation (aeval (fun i => S.x i / S.x b) (aux_decl_1020 j)) = 1) →
      O.valuation (S.x 1) = 1 ∧ O.valuation (S.x 1 - 1) = 1 := by
    rintro ⟨j, h⟩
    have le := fun i => (O.valuation_le_one_iff _).2 (hx i)
    simp only [aux_decl_1020, map_mul, map_add, map_neg, aeval_X] at h
    have split : ∀ {a b : O.ValueGroup}, a ≤ 1 → b ≤ 1 → a * b = 1 → a = 1 ∧ b = 1 := fun ha hb h =>
      ⟨ha.antisymm (h.ge.trans (mul_le_of_le_one_right' hb)), hb.antisymm (h.ge.trans (mul_le_of_le_one_left' ha))⟩
    obtain ⟨h, h₃⟩ := split (mul_le_one' (le 0) (le 1))
      ((O.valuation_le_one_iff _).2 (add_mem (hx 1) (neg_mem (hx 0)))) h
    obtain ⟨h₁, h₂⟩ := split (le 0) (le 1) h
    rw [S.one, map_div₀, map_one, one_div, inv_eq_one] at h₁
    rw [← sub_eq_add_neg, ← sub_div, S.one] at h₃
    simpa [h₁] using And.intro h₂ h₃
  fin_cases i
  · refine ⟨fun _ => 1 - (S.x 1)⁻¹, v₀ ▸ inv_ne_zero (mul_ne_zero x₀ x₁), ?_, fun h _ => ?_⟩
    · simp [v₀, S.one, x₀, x₁]
    · rw [show 1 - (S.x 1)⁻¹ = (S.x 1 - 1) / S.x 1 by field_simp, map_div₀, (units h).1, (units h).2, div_one]
  · refine ⟨fun _ => S.x 1 - 1, v₁ ▸ inv_ne_zero x₁, ?_, fun h _ => (units h).2⟩
    convert one_mem O using 1
    simp only [v₁, aeval_X, Fin.mk_one]
    field_simp

theorem of_number_field_lem_92 {G : ℕ → ℕ} (h : numberFieldMvpolyFinrankDef_30 G) {g : ℕ} (hg : 4 ≤ g) (F : Type) [Field F] [NumberField F] (a : F)
    (h₀ : a ≠ 0) (h₁ : a ≠ 1) : logHeight ![1, a] ≤ aux_decl_297 aux_decl_1020 (fun _ => 3) ![1, a] + Real.log |(discr F : ℝ)| +
      1 / (g + 1) * logHeight ![1, a] + G (g + finrank ℚ F) := by
  have hom : ∀ i, (X i : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := isHomogeneous_X _
  simpa using h g 1 1 2 aux_decl_1020 (fun _ => 3) X 1 0
    ⟨hg, fun _ => ⟨((hom 0).mul (hom 1)).mul ((hom 1).add (hom 0).neg), aux_sym_6714 hg (aux_lem_8754
      (aux_lem_8754 (mvpoly_lem_226 0) (mvpoly_lem_226 1)) ((aux_lem_31905 _ Unit 1 1 _ _).2.2.2.2.2.1 (mvpoly_lem_226 1)
        ((aux_lem_31905 _ Unit 1 1 _ 0).2.2.2.2.1 (mvpoly_lem_226 0))))⟩, fun i => aux_sym_6714 (by omega) (mvpoly_lem_226 i)⟩
    zero_le_one le_rfl F ![1, a] rfl ⟨0, by simpa [aux_decl_1020, h₀, ← sub_eq_add_neg, sub_eq_zero] using h₁⟩
    fun S pos _ _ => (mvpoly_aeval_ne_zero_lem_12 S pos).elim fun q hq =>
      ⟨1, 1, 0, q, one_pos, by omega, by simp, by simp, hq⟩

end aux_sym_5167.AuxNs228
