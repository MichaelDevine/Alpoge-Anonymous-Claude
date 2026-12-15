import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionArtinGaloisExists
import Proofs.CoreArithmetic.DeductionCardEq182

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [IsGalois K L] in
open scoped Classical in
private lemma card_ne_lem_12 (hab : ∀ a b : Gal(L/K), a * b = b * a) (τ : Gal(L/K))
    (hτ : orderOf τ = 2) :
    ((card_sum_dvd_lem K L).filter (fun ψ => ψ τ ≠ 1)).card = Nat.card Gal(L/K) / 2 := by
  have hsum := card_sum_mem_lem_62 hab (Subgroup.zpowers τ) 1
  rw [Nat.card_zpowers, hτ] at hsum
  simp only [Subgroup.one_mem, ite_true] at hsum
  have hiff : ∀ ψ : Gal(L/K) →* ℂˣ, (∀ x ∈ Subgroup.zpowers τ, ψ x = 1) ↔ ψ τ = 1 := by
    intro ψ
    rw [Subgroup.forall_mem_zpowers]
    exact ⟨fun h => by simpa using h 1, fun h m => by rw [map_zpow, h, one_zpow]⟩
  have heq : ((card_sum_dvd_lem K L).filter (fun ψ => ψ τ = 1)).card = Nat.card Gal(L/K) / 2 := by
    have h2 : ∑ ψ ∈ card_sum_dvd_lem K L, (if ψ τ = 1 then (1 : ℂ) else 0) =
        ((Nat.card Gal(L/K) / 2 : ℕ) : ℂ) := by
      rw [← hsum]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      by_cases h : ψ τ = 1
      · simp [h, hiff]
      · simp [h, hiff]
    rw [Finset.sum_boole] at h2
    exact_mod_cast h2
  have h_le_hyp_7034 : (card_sum_dvd_lem K L).card = Nat.card Gal(L/K) := card_eq_lem_182 hab
  have hsplit : ((card_sum_dvd_lem K L).filter (fun ψ => ψ τ = 1)).card +
      ((card_sum_dvd_lem K L).filter (fun ψ => ψ τ ≠ 1)).card = (card_sum_dvd_lem K L).card := by
    convert Finset.card_filter_add_card_filter_not (s := card_sum_dvd_lem K L)
      (fun ψ : Gal(L/K) →* ℂˣ => ψ τ = 1)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : 2 ∣ Nat.card Gal(L/K) := hτ ▸ orderOf_dvd_natCard τ
  omega

theorem card_sum_mem_lem_44 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∑ ψ ∈ card_sum_dvd_lem K L, (artinGaloisDef_146 hr ψ).inf_place_fld.card + Nat.card Gal(L/K) * nrComplexPlaces K =
      nrComplexPlaces L := by
  classical
  choose φ τ hφ hτ using fun v : {v : InfinitePlace K // v.IsReal} =>
    artin_galois_exists_of_inf_place_lem (L := L) v
  have hU : ∀ v, τ v = 1 ↔ v.1.IsUnramifiedIn L := by
    intro v
    have hc : (InfinitePlace.mk (φ v)).comap (algebraMap K L) = v.1 := by
      rw [comap_mk, hφ v, mk_embedding]
    rw [← hc, isUnramifiedIn_comap, (hτ v).isUnramified_mk_iff]
  have h_card_hyp_132 : ∀ v, ((card_sum_dvd_lem K L).filter (fun ψ => ψ (τ v) ≠ 1)).card =
      if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2 := by
    intro v
    split_ifs with h
    · rw [← hU] at h
      simp [h]
    · rw [← hU] at h
      exact card_ne_lem_12 hab _ (ComplexEmbedding.orderOf_isConj_two_of_ne_one (hτ v) h)
  have h1 : ∀ ψ, (artinGaloisDef_146 hr ψ).inf_place_fld = Finset.univ.filter (fun v => ψ (τ v) ≠ 1) := by
    intro ψ
    ext v
    simp [artin_galois_iff_of_inf_place_lem hr ψ v (φ v) (τ v) (hφ v) (hτ v)]
  have hL : ∑ ψ ∈ card_sum_dvd_lem K L, (artinGaloisDef_146 hr ψ).inf_place_fld.card =
      (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card *
        (Nat.card Gal(L/K) / 2) := by
    calc ∑ ψ ∈ card_sum_dvd_lem K L, (artinGaloisDef_146 hr ψ).inf_place_fld.card
        = ∑ ψ ∈ card_sum_dvd_lem K L, ∑ v, (if ψ (τ v) ≠ 1 then 1 else 0) := by
          refine Finset.sum_congr rfl (fun ψ _ => ?_)
          rw [h1, Finset.card_filter]
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, ∑ ψ ∈ card_sum_dvd_lem K L, (if ψ (τ v) ≠ 1 then 1 else 0) := Finset.sum_comm
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, (if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [← Finset.card_filter, h_card_hyp_132]
      _ = _ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have h_eq_hyp_6764 : ∀ v : InfinitePlace K, ¬ v.IsUnramifiedIn L → v.IsReal := by
    intro v core_arithmetic_eq_lem_15176
    by_contra hc
    rw [not_isReal_iff_isComplex] at hc
    exact core_arithmetic_eq_lem_15176 (fun w hw => isUnramified_iff.mpr (Or.inr (by rw [hw]; exact hc)))
  have hB : (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card =
      (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card := by
    rw [Finset.compl_filter]
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      simpa using ha
    · intro a _ b _ h
      exact Subtype.ext h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨⟨b, h_eq_hyp_6764 b hb⟩, by simpa using hb, rfl⟩
  have CoreArithmeticNs3744 := card_eq_card_isUnramifiedIn K L
  have PolynomialRingsNs606 := Finset.card_add_card_compl ({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at CoreArithmeticNs3744 PolynomialRingsNs606
  have E2 := card_add_two_mul_card_eq_rank L
  rw [← Module.finrank_mul_finrank ℚ K L, ← card_add_two_mul_card_eq_rank K] at E2
  have submodule_le_lem_172 : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  rw [← submodule_le_lem_172] at CoreArithmeticNs3744 E2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = 0 ∨
      2 * (Nat.card Gal(L/K) / 2) = Nat.card Gal(L/K) := by
    rcases Nat.eq_zero_or_pos (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card
      with h | h
    · exact Or.inl h
    · right
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finset.card_pos.mp h
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at core_arithmetic_eq_lem_15176
      exact Nat.two_mul_div_two_of_even (even_card_aut_of_not_isUnramifiedIn core_arithmetic_eq_lem_15176)
  rw [hL, hB]
  generalize (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = B at CoreArithmeticNs3744 PolynomialRingsNs606 matrix_linear_eq_of_mvpoly_poly_lem_12 ⊢
  generalize ((Finset.univ.filter (fun v : InfinitePlace K => v.IsUnramifiedIn L))).card = U
    at CoreArithmeticNs3744 PolynomialRingsNs606
  generalize Nat.card Gal(L/K) / 2 = m at CoreArithmeticNs3744 matrix_linear_eq_of_mvpoly_poly_lem_12 ⊢
  generalize Nat.card Gal(L/K) = n at CoreArithmeticNs3744 E2 matrix_linear_eq_of_mvpoly_poly_lem_12 ⊢
  have CoreArithmeticNs2568 : B * n = 2 * (B * m) := by
    rcases matrix_linear_eq_of_mvpoly_poly_lem_12 with h | h
    · simp [h]
    · rw [← h]; ring
  zify at CoreArithmeticNs3744 E2 PolynomialRingsNs606 CoreArithmeticNs2568 ⊢
  linear_combination CoreArithmeticNs3744 - E2 + (n : ℤ) * PolynomialRingsNs606 - CoreArithmeticNs2568

end

end ArtinGaloisNs2122
end Deduction
