module
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphValues
public import Proofs.CoreArithmetic.CurveReductionNcardLe114

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {s : ArtinGaloisNs502} {φ : Type} [Finite φ]
include hG

private theorem CoreArithmeticNs704.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem {κ : Type} {N : ℕ} {t : CoreArithmeticNs704 κ N S}
    (ht : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 S) (G^[i] b)) {R : Type} [CommRing R] {ν : IsSubadditiveTensorNorm R} {ρ : R →+* S}
    (h : ν.CombinatoricsGraphValuesNs ρ t.coeffDef_2) : ∃ t₀ : CoreArithmeticNs704 κ N R, t₀.schemesCurvesDef_528 ρ = t ∧ t₀.CoreArithmeticNs3446 ν (G^[i + 5] b) := by
  choose χ hχ hχs using fun c => (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩)).core_arithmetic_mem_lem_204
    hG (ht.eqn c)
  choose τ hτ h_mem_hyp_4058 using fun γ => (h.mono fun x hx => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩)).witt_poly_coeff_eq_lem_2
    hG (ht.trace γ)
  refine ⟨⟨χ, τ⟩, ?_, ⟨hχs, h_mem_hyp_4058⟩⟩
  cases t
  simp only [CoreArithmeticNs704.schemesCurvesDef_528, hχ, hτ]

theorem CoreArithmeticNs3828.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem {t : CoreArithmeticNs3828 s φ S} (ht : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 S) (G^[i] b))
    (hs : s.CoreArithmeticNs3446 (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : IsSubadditiveTensorNorm R) (ρ : R →+* S), ν.CombinatoricsGraphValuesNs ρ Z →
        ∃ t₀ : CoreArithmeticNs3828 s φ R, t₀.schemesCurvesDef_528 ρ = t ∧ t₀.CoreArithmeticNs3446 ν (G^[i + 5] b) := by
  refine ⟨(⋃ f, ⋃ η, (t.table f η).coeffDef_2) ∪ ⋃ f, Set.range (t.scale f), ?_, fun R _ ν ρ h => ?_⟩
  · have hη : Nat.card s.CoreArithmeticStruct60 ≤ G^[i + 15] b := hG.up (hs.card_le_lem_1110 hG) (by omega)
    have h1 : (⋃ f, ⋃ η, (t.table f η).coeffDef_2).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.ncard_le_of_card_lem_10 (hG.up hφ (by omega)) fun f =>
        hG.ncard_le_of_card_lem_10 hη fun η => (ht.table f η).ncard_le_lem_114 hG hs
    have h2 : (⋃ f, Set.range (t.scale f)).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.ncard_le_of_card_lem_10 (hG.up hφ (by omega)) fun f =>
        hG.ncard_le_lem_76 (hG.up (card_le_lem_760 hG hs.model.genus) (by omega)) _
    exact hG.ncard_le_lem_58 (hG.ncard_le_lem_2 h1 h2) (by omega)
  · choose sc mvpoly_poly_supp_mem_lem_114 h_step_hyp_40684 using fun f c =>
      h.lin_indep_matrix_det_exists_lem hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, c, rfl⟩))
    choose tb val_prod_le_lem_4 h_step_hyp_11596 using fun f η => CoreArithmeticNs704.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem hG (ht.table f η)
      (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
    refine ⟨⟨sc, tb⟩, ?_, ⟨h_step_hyp_40684, h_step_hyp_11596⟩⟩
    cases t
    simp only [CoreArithmeticNs3828.schemesCurvesDef_528, mvpoly_poly_supp_mem_lem_114, val_prod_le_lem_4]

theorem CoreArithmeticNs970.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem {t : CoreArithmeticNs970 s φ S} (ht : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 S) (G^[i] b))
    (hs : s.CoreArithmeticNs3446 (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : IsSubadditiveTensorNorm R) (ρ : R →+* S), ν.CombinatoricsGraphValuesNs ρ Z →
        ∃ t₀ : CoreArithmeticNs970 s φ R, t₀.schemesCurvesDef_528 ρ = t ∧ t₀.CoreArithmeticNs3446 ν (G^[i + 5] b) := by
  obtain ⟨MvpolyPolyStruct30, h_le_hyp_776, hb⟩ := CoreArithmeticNs1012.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem hG ht.base hs
  obtain ⟨MatrixLinearNs332, hZc, hc⟩ := CoreArithmeticNs3828.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem hG ht.classes hs hφ
  refine ⟨MvpolyPolyStruct30 ∪ MatrixLinearNs332 ∪ (⋃ f, Set.range (t.θ f)) ∪ ⋃ f, Set.range (t.M f), ?_, fun R _ ν ρ h => ?_⟩
  · have hd : Nat.card (Fin (coreArithmeticDef_1262 s.σ.g 4)) ≤ G^[i + 31] b := hG.card_le_lem_784 (hG.up
      (core_arithmetic_le_lem_6530 hG (i := i + 2) (hG.up hs.model.genus (by omega)) (hG.combinatorics_graph_le_lem_30 (by norm_num))) (by omega))
    have hφ' : Nat.card φ ≤ G^[i + 31] b := hG.up hφ (by omega)
    have hθ : (⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 32] b : ℕ) :=
      hG.ncard_le_of_card_lem_10 hφ' fun f => hG.ncard_le_lem_76 hd _
    have hM : (⋃ f, Set.range (t.M f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.ncard_le_lem_58 (hG.ncard_le_of_card_lem_10 hφ' fun f => hG.ncard_le_lem_76 hd _) (by omega)
    have hbc : (MvpolyPolyStruct30 ∪ MatrixLinearNs332 ∪ ⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.ncard_le_lem_2 (hG.ncard_le_lem_58 (hG.ncard_le_lem_2 h_le_hyp_776 hZc) (by omega)) hθ
    exact hG.ncard_le_lem_58 (hG.ncard_le_lem_2 hbc hM) (by omega)
  · obtain ⟨b₀, hb₀, h_step_hyp_58326⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl hx)))
    obtain ⟨c₀, hc₀, h_step_hyp_47194⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr hx)))
    choose θ hθ hθs using fun f a =>
      h.lin_indep_matrix_det_exists_lem hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩)))
    choose M hM hMs using fun f a =>
      h.lin_indep_matrix_det_exists_lem hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩))
    refine ⟨⟨b₀, c₀, θ, M⟩, ?_, ⟨h_step_hyp_58326, h_step_hyp_47194, hθs, hMs⟩⟩
    cases t
    simp only [CoreArithmeticNs970.schemesCurvesDef_528, hb₀, hc₀, hθ, hM]

end Arithmetic2.CurveReduction
