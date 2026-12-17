module
public import Proofs.MvPolynomial.MvpolySubmoduleLinIndep4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

namespace AuxNs1824

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hgg : g ≤ g')
    (h : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨aux_sym_8921, hsum⟩, aux_sym_398⟩ := h
  exact ⟨H, hH, ⟨aux_sym_8921.trans hgg, hsum.trans (Nat.pow_le_pow_right two_pos hgg)⟩, aux_sym_398⟩

theorem aux_sym_6781 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {x : K} {g : ℕ} (h : aux_sym_9536 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, aux_sym_398⟩ := h
  by_contra hx
  have hind := (hy.option_iff_transcendental x).mpr hx
  have aux_sym_5060 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    apply hind
    rw [map_zero, aeval_map_algebraMap]
    exact aux_sym_398
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (aux_sym_5060.trans (map_zero _).symm))

theorem card_le_lem_284 {τ ι K : Type} [Fintype τ] [Fintype ι] [Field K] [CharZero K] {y : τ → K}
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

end AuxNs1824

open AuxNs1824 in
theorem aux_sym_10121 : AuxNs2262 := by
  intro G hG E g τ' _ y' x hcard aux_sym_9871 hx
  obtain ⟨hτ, hτ', hy'⟩ := aux_sym_9871
  refine hG E (g + 1) (Option τ') (fun o => o.elim x y') ⟨by omega, by simp; omega, ?_⟩ ?_
  · rintro (_ | i)
    · exact aux_sym_10705 (Nat.le_succ g) hx
    · exact aux_sym_10705 (Nat.le_succ g) (hy' i)
  · intro hind
    have h := card_le_lem_284 E.indep hind (by
      rintro (_ | i)
      · exact aux_sym_6781 E.indep hx
      · exact aux_sym_6781 E.indep (hy' i))
    simp only [Fintype.card_option] at h
    omega

end aux_sym_5167.V.aux_sym_7037.AuxNs32
