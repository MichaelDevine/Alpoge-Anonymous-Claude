import Proofs.AbelianHeights.HeightTransferWittSubspaceMvpoly

noncomputable section

namespace Arithmetic2.HeightTransfer

open MvPolynomial NumberField Height Module V.EffectiveForm

def idealDef_306 (_ : Fin 1) : MvPolynomial (Fin 2) ℤ := X 0 * X 1 * (X 1 + -X 0)

theorem mvpoly_poly_exists_lem_56 (S : ConvexMeasureIncNs 1) (pos : 0 < S.n) :
    ∃ q ≠ 0, ∀ i, S.AbelianHeightsNs520 idealDef_306 1 0 (aeval S.x (X i : MvPolynomial (Fin 2) ℤ) ^ 1 * q) := by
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
  have convex_measure_eq_lem_7024 : ∀ a, S.combinatorics_graph_le_lem_16 (fun _ => a) = S.D o a / a := fun a => Matrix.det_eq_elem_of_subsingleton _ o
  have v₀ : S.combinatorics_graph_le_lem_16 (fun _ => 1 - (S.x 1)⁻¹) = (S.x 1 * (S.x 1 - 1))⁻¹ := by
    simp only [convex_measure_eq_lem_7024, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_inv, hD, smul_eq_mul]
    field_simp
    ring
  have v₁ : S.combinatorics_graph_le_lem_16 (fun _ => S.x 1 - 1) = (S.x 1 - 1)⁻¹ := by simp [convex_measure_eq_lem_7024, hD]
  refine ⟨(S.x 1 * (S.x 1 - 1))⁻¹, inv_ne_zero (mul_ne_zero x₀ x₁), fun i O b _ hb hx => ?_⟩
  have units : (∃ j, O.valuation (aeval (fun i => S.x i / S.x b) (idealDef_306 j)) = 1) →
      O.valuation (S.x 1) = 1 ∧ O.valuation (S.x 1 - 1) = 1 := by
    rintro ⟨j, h⟩
    have le := fun i => (O.valuation_le_one_iff _).2 (hx i)
    simp only [idealDef_306, map_mul, map_add, map_neg, aeval_X] at h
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

theorem log_height_discr_finrank_le_lem_6 {G : ℕ → ℕ} (h : IsMvpolyPolyExistsPred86 G) {g : ℕ} (hg : 4 ≤ g) (F : Type) [Field F] [NumberField F] (a : F)
    (h₀ : a ≠ 0) (h₁ : a ≠ 1) : logHeight ![1, a] ≤ count_2 idealDef_306 (fun _ => 3) ![1, a] + Real.log |(discr F : ℝ)| +
      1 / (g + 1) * logHeight ![1, a] + G (g + finrank ℚ F) := by
  have hom : ∀ i, (X i : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := isHomogeneous_X _
  simpa using h g 1 1 2 idealDef_306 (fun _ => 3) X 1 0
    ⟨hg, fun _ => ⟨((hom 0).mul (hom 1)).mul ((hom 1).add (hom 0).neg), witt_subspace_prop_of_mvpoly_poly_lem_190 hg (polynomial_rings_prop_of_mvpoly_poly_lem_300
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 0) (mvpoly_poly_inj_le_lem_8 1)) ((combinatorics_graph_eq_lem_6106 _ Unit 1 1 _ _).2.2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 1)
        ((combinatorics_graph_eq_lem_6106 _ Unit 1 1 _ 0).2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 0))))⟩, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 i)⟩
    zero_le_one le_rfl F ![1, a] rfl ⟨0, by simpa [idealDef_306, h₀, ← sub_eq_add_neg, sub_eq_zero] using h₁⟩
    fun S pos _ _ => (mvpoly_poly_exists_lem_56 S pos).elim fun q hq =>
      ⟨1, 1, 0, q, one_pos, by omega, by simp, by simp, hq⟩

end Arithmetic2.HeightTransfer
