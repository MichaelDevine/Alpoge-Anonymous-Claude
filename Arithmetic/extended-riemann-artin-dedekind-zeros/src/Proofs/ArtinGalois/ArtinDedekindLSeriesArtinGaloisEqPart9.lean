module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmeticEqPart7
public import Proofs.CombinatoricsGraph.ArtinDedekindLSeriesInj2
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesConvexMeasureEq
public import Proofs.ArtinGalois.ArtinDedekindLSeriesSubmoduleRep
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisSurj
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmeticLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEqPart8
public import Proofs.ArtinGalois.ArtinDedekindLSeriesZmodEqPrime

@[expose] public section

namespace ArtinDedekindLSeries

open scoped Classical

open Module

private theorem artin_galois_eq_of_rep_lem_8 {H W : Type} [Group H] [AddCommGroup W]
    [Module ℂ W] [Subsingleton W] (τ : Representation ℂ H W) :
    τ.character = fun _ => 0 := by
  funext h
  have : τ h = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
  rw [Representation.character, this, map_zero]

private theorem convex_measure_eq_lem_30 (n : ℕ) : ∀ (H : Type) [Group H] [Fintype H], Nat.card H ≤ n →
    CoreArithmeticNs1184 H → ∀ (m : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ H W), finrank ℂ W ≤ m → CoreArithmeticNs3894 τ.character := by
  induction n with
  | zero =>
    intro H _ _ hc
    have := Nat.card_pos (α := H)
    omega
  | succ n ihn =>
    intro H _ _ hc hH m
    induction m with
    | zero =>
      intro W _ _ _ τ hm
      have : Subsingleton W := Module.finrank_zero_iff.mp (show finrank ℂ W = 0 by omega)
      rw [artin_galois_eq_of_rep_lem_8]
      exact core_arithmetic_eq_lem_10950
    | succ m h_eq_hyp_7134 =>
      intro W _ _ _ τ hm
      by_cases hW : Nontrivial W
      swap
      · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hW
        rw [artin_galois_eq_of_rep_lem_8]
        exact core_arithmetic_eq_lem_10950
      by_cases hirr : IsRepPropPred2 τ
      swap
      · obtain ⟨W₁, W₂, _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, hsum⟩ :=
          artin_galois_eq_of_rep_finrank_lem τ hW hirr
        have := (h_eq_hyp_7134 W₁ τ₁ (by omega)).add (h_eq_hyp_7134 W₂ τ₂ (by omega))
        convert this using 1
        funext h
        exact hsum h
      by_cases h_step_hyp_23158 : Function.Injective τ
      swap
      · obtain ⟨Q, _, _, π, τ', hπ, hQ, rfl⟩ := RepSurjCardStruct τ h_step_hyp_23158
        have h_nat_deg_hyp_20 : Nat.card Q ≤ n := by
          rw [Nat.card_eq_fintype_card] at hc ⊢
          omega
        have := ihn Q h_nat_deg_hyp_20 (hH.core_arithmetic_prop_of_surj_lem π hπ) (finrank ℂ W) W τ' le_rfl
        exact this.artin_galois_eq_of_surj_lem π hπ
      by_cases hc' : ∀ a b : H, a * b = b * a
      · obtain ⟨ψ, hψ⟩ := artin_galois_eq_of_rep_lem_2 τ hirr hc'
        rw [show τ.character = fun h => (ψ h : ℂ) from funext hψ]
        exact core_arithmetic_eq_lem_12284 ψ
      push_neg at hc'
      obtain ⟨A, hA, h_step_hyp_34548, hnc⟩ := core_arithmetic_le_lem_3956 hH hc'
      obtain ⟨S, W', _, _, _, τ', hS, hχ⟩ := artin_galois_eq_of_rep_inj_lem τ hirr h_step_hyp_23158 A hA h_step_hyp_34548 hnc
      have hSn : Nat.card S ≤ n := by
        have h1 : Nat.card S ≤ Nat.card H := Subgroup.card_le_card_group S
        have h2 : Nat.card S ≠ Nat.card H := fun h => hS (Subgroup.card_eq_iff_eq_top S |>.mp h)
        omega
      have := ihn S hSn (hH.convex_measure_eq_lem_4 S) (finrank ℂ W') W' τ' le_rfl
      rw [show τ.character = combinatorics_graph_prop_lem_596 S τ'.character from funext hχ]
      exact this.combinatorics_graph_prop_lem_596 S

theorem artin_galois_prop_of_rep_lem {H : Type} [Group H] [Fintype H] (hH : CoreArithmeticNs1184 H)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) : CoreArithmeticNs3894 τ.character :=
  convex_measure_eq_lem_30 _ H le_rfl hH _ W τ le_rfl

end ArtinDedekindLSeries
