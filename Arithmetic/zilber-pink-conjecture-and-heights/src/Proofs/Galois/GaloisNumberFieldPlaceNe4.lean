import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldPlaceEq19
import Proofs.Complex.SubgroupComplexFinsetEq3

namespace AuxNs288
namespace AuxNs4586

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [IsGalois K L] in
open scoped Classical in
private lemma card_ne_lem (hab : ∀ a b : Gal(L/K), a * b = b * a) (τ : Gal(L/K))
    (hτ : orderOf τ = 2) :
    ((aux_decl_572 K L).filter (fun ψ => ψ τ ≠ 1)).card = Nat.card Gal(L/K) / 2 := by
  have hsum := complex_card_eq_of_subgroup_lem_7 hab (Subgroup.zpowers τ) 1
  rw [Nat.card_zpowers, hτ] at hsum
  simp only [Subgroup.one_mem, ite_true] at hsum
  have hiff : ∀ ψ : Gal(L/K) →* ℂˣ, (∀ x ∈ Subgroup.zpowers τ, ψ x = 1) ↔ ψ τ = 1 := by
    intro ψ
    rw [Subgroup.forall_mem_zpowers]
    exact ⟨fun h => by simpa using h 1, fun h m => by rw [map_zpow, h, one_zpow]⟩
  have heq : ((aux_decl_572 K L).filter (fun ψ => ψ τ = 1)).card = Nat.card Gal(L/K) / 2 := by
    have h2 : ∑ ψ ∈ aux_decl_572 K L, (if ψ τ = 1 then (1 : ℂ) else 0) =
        ((Nat.card Gal(L/K) / 2 : ℕ) : ℂ) := by
      rw [← hsum]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      by_cases h : ψ τ = 1
      · simp [h, hiff]
      · simp [h, hiff]
    rw [Finset.sum_boole] at h2
    exact_mod_cast h2
  have h_step_25190 : (aux_decl_572 K L).card = Nat.card Gal(L/K) := complex_card_eq_lem_4 hab
  have hsplit : ((aux_decl_572 K L).filter (fun ψ => ψ τ = 1)).card +
      ((aux_decl_572 K L).filter (fun ψ => ψ τ ≠ 1)).card = (aux_decl_572 K L).card := by
    convert Finset.card_filter_add_card_filter_not (s := aux_decl_572 K L)
      (fun ψ : Gal(L/K) →* ℂˣ => ψ τ = 1)
  have aux_sym_398 : 2 ∣ Nat.card Gal(L/K) := hτ ▸ orderOf_dvd_natCard τ
  omega

theorem card_sum_mem_lem (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∑ ψ ∈ aux_decl_572 K L, (aux_sym_857 hr ψ).aux_sym_4017.card + Nat.card Gal(L/K) * nrComplexPlaces K =
      nrComplexPlaces L := by
  classical
  choose φ τ hφ hτ using fun v : {v : InfinitePlace K // v.IsReal} =>
    ring_hom_alg_hom_eq_of_place_lem (L := L) v
  have hU : ∀ v, τ v = 1 ↔ v.1.IsUnramifiedIn L := by
    intro v
    have hc : (InfinitePlace.mk (φ v)).comap (algebraMap K L) = v.1 := by
      rw [comap_mk, hφ v, mk_embedding]
    rw [← hc, isUnramifiedIn_comap, (hτ v).isUnramified_mk_iff]
  have h_step_40890 : ∀ v, ((aux_decl_572 K L).filter (fun ψ => ψ (τ v) ≠ 1)).card =
      if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2 := by
    intro v
    split_ifs with h
    · rw [← hU] at h
      simp [h]
    · rw [← hU] at h
      exact card_ne_lem hab _ (ComplexEmbedding.orderOf_isConj_two_of_ne_one (hτ v) h)
  have h1 : ∀ ψ, (aux_sym_857 hr ψ).aux_sym_4017 = Finset.univ.filter (fun v => ψ (τ v) ≠ 1) := by
    intro ψ
    ext v
    simp [iff_of_place_ring_hom_lem hr ψ v (φ v) (τ v) (hφ v) (hτ v)]
  have hL : ∑ ψ ∈ aux_decl_572 K L, (aux_sym_857 hr ψ).aux_sym_4017.card =
      (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card *
        (Nat.card Gal(L/K) / 2) := by
    calc ∑ ψ ∈ aux_decl_572 K L, (aux_sym_857 hr ψ).aux_sym_4017.card
        = ∑ ψ ∈ aux_decl_572 K L, ∑ v, (if ψ (τ v) ≠ 1 then 1 else 0) := by
          refine Finset.sum_congr rfl (fun ψ _ => ?_)
          rw [h1, Finset.card_filter]
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, ∑ ψ ∈ aux_decl_572 K L, (if ψ (τ v) ≠ 1 then 1 else 0) := Finset.sum_comm
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, (if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [← Finset.card_filter, h_step_40890]
      _ = _ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have h_step_38824 : ∀ v : InfinitePlace K, ¬ v.IsUnramifiedIn L → v.IsReal := by
    intro v aux_sym_6589
    by_contra hc
    rw [not_isReal_iff_isComplex] at hc
    exact aux_sym_6589 (fun w hw => isUnramified_iff.mpr (Or.inr (by rw [hw]; exact hc)))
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
      exact ⟨⟨b, h_step_38824 b hb⟩, by simpa using hb, rfl⟩
  have aux_sym_10280 := card_eq_card_isUnramifiedIn K L
  have aux_sym_2639 := Finset.card_add_card_compl ({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at aux_sym_10280 aux_sym_2639
  have E2 := card_add_two_mul_card_eq_rank L
  rw [← Module.finrank_mul_finrank ℚ K L, ← card_add_two_mul_card_eq_rank K] at E2
  have aux_sym_6672 : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  rw [← aux_sym_6672] at aux_sym_10280 E2
  have aux_sym_398 : (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = 0 ∨
      2 * (Nat.card Gal(L/K) / 2) = Nat.card Gal(L/K) := by
    rcases Nat.eq_zero_or_pos (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card
      with h | h
    · exact Or.inl h
    · right
      obtain ⟨v, aux_sym_6589⟩ := Finset.card_pos.mp h
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at aux_sym_6589
      exact Nat.two_mul_div_two_of_even (even_card_aut_of_not_isUnramifiedIn aux_sym_6589)
  rw [hL, hB]
  generalize (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = B at aux_sym_10280 aux_sym_2639 aux_sym_398 ⊢
  generalize ((Finset.univ.filter (fun v : InfinitePlace K => v.IsUnramifiedIn L))).card = U
    at aux_sym_10280 aux_sym_2639
  generalize Nat.card Gal(L/K) / 2 = m at aux_sym_10280 aux_sym_398 ⊢
  generalize Nat.card Gal(L/K) = n at aux_sym_10280 E2 aux_sym_398 ⊢
  have aux_sym_6929 : B * n = 2 * (B * m) := by
    rcases aux_sym_398 with h | h
    · simp [h]
    · rw [← h]; ring
  zify at aux_sym_10280 E2 aux_sym_2639 aux_sym_6929 ⊢
  linear_combination aux_sym_10280 - E2 + (n : ℤ) * aux_sym_2639 - aux_sym_6929

end

end AuxNs4586
end AuxNs288
