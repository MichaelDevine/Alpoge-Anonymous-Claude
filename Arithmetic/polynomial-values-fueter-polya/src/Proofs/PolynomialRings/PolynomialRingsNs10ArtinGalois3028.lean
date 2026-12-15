module
public import Proofs.MatrixLinear.PolynomialRingsNs10CardExistsPred126

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

namespace ArtinGaloisNs748

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hgg : g ≤ g')
    (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  exact ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6.trans hgg, hsum.trans (Nat.pow_le_pow_right two_pos hgg)⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

theorem artin_galois_prop_lem_1890 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {x : K} {g : ℕ} (h : AlgOfSize g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  by_contra hx
  have hind := (hy.option_iff_transcendental x).mpr hx
  have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    apply hind
    rw [map_zero, aeval_map_algebraMap]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (mvpoly_poly_coeff_eq_lem_106.trans (map_zero _).symm))

theorem card_le_lem_794 {τ ι K : Type} [Fintype τ] [Fintype ι] [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {z : ι → K} (hz : AlgebraicIndependent ℚ z)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z i)) : Fintype.card ι ≤ Fintype.card τ := by
  have hsub : Set.range z ⊆ (AlgebraicIndependent.matroid ℚ K).closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact halg i
  have hle := (AlgebraicIndependent.matroid_indep_iff.mpr hz.to_subtype_range).encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq, hz.injective.encard_range] at hle
  have hle' := hle.trans ((AlgebraicIndependent.matroid ℚ K).eRk_le_encard _)
  rw [hy.injective.encard_range, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at hle'
  exact_mod_cast hle'

end ArtinGaloisNs748

open ArtinGaloisNs748 in
theorem matrix_linear_eq_lem_12892 : PolynomialRingsNs720 := by
  intro G hG E g τ' _ y' x hcard sumDef_588 hx
  obtain ⟨hτ, hτ', hy'⟩ := sumDef_588
  refine hG E (g + 1) (Option τ') (fun o => o.elim x y') ⟨by omega, by simp; omega, ?_⟩ ?_
  · rintro (_ | i)
    · exact artin_galois_prop_lem_3028 (Nat.le_succ g) hx
    · exact artin_galois_prop_lem_3028 (Nat.le_succ g) (hy' i)
  · intro hind
    have h := card_le_lem_794 E.indep hind (by
      rintro (_ | i)
      · exact artin_galois_prop_lem_1890 E.indep hx
      · exact artin_galois_prop_lem_1890 E.indep (hy' i))
    simp only [Fintype.card_option] at h
    omega

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
