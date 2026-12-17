module
public import Proofs.MvPolynomial.MvpolyPolyIdeal40

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6598

namespace AuxNs2975

theorem card_le_of_poly_finset_lem_5 {U : ℕ → ℕ} (hU : polyDef_204 U) {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    {P : Polynomial (Polynomial ℚ)} {t y : K} (hK : AuxNs3019.AuxNs6255.AuxNs699 ℚ K)
    (hg : 2 ≤ AuxNs3019.AuxNs6255.aux_sym_2928 ℚ K) (hM : AuxNs3019.AuxNs6255.AuxNs6188 P t y) (hD : AuxNs3019.AuxNs6255.auxDef_682 P n)
    (hP : P.IsPrimitive) (Z : Finset (ℚ × ℚ)) (aux_sym_5944 : ∀ p ∈ Z, P.evalEval p.1 p.2 = 0) : Z.card ≤ U n := by
  have hsub : (↑Z : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun p hp => aux_sym_5944 p hp
  have h := (Set.encard_le_encard hsub).trans (hU n K P t y hK hg hM hD hP)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

end AuxNs2975

theorem aux_lem_8979 : AuxNs2975 := by
  intro U m N S hU hS
  obtain ⟨K, _, _, P, t, y, φ, hK, hg, hM, hD, hP, aux_sym_6647, h_step_23817⟩ := hS
  have himage : (S.image φ).card ≤ U N :=
    AuxNs2975.card_le_of_poly_finset_lem_5 hU hK hg hM hD hP (S.image φ) (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact aux_sym_6647 x hx)
  calc S.card ≤ N * (S.image φ).card := Finset.card_le_mul_card_image (f := φ) S N (fun w _ => h_step_23817 w)
    _ ≤ N * U N := Nat.mul_le_mul_left N himage

end aux_sym_5167.AuxNs6785.AuxNs6598
