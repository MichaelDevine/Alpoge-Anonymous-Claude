module

public import Proofs.Complex.SubgroupComplexFinset4
public import Proofs.Complex.SubgroupComplexFinset
public import Proofs.Prime.SubgroupCoprime
public import Proofs.Submodule.TraceFinrankSubmoduleExists
public import Proofs.Complex.SubgroupComplexFinsetEq4
public import Proofs.Prime.SubgroupPrimeLe
public import Proofs.Submodule.SubmoduleLinearMapSubgroupNe
public import Proofs.Submodule.TraceFinrankSubmoduleEq

@[expose] public section

namespace aux_sym_10207

open scoped Classical

open Module

private theorem eq_of_complex_lem_964 {H W : Type} [Group H] [AddCommGroup W]
    [Module ℂ W] [Subsingleton W] (τ : Representation ℂ H W) :
    τ.character = fun _ => 0 := by
  funext h
  have : τ h = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
  rw [Representation.character, this, map_zero]

private theorem aux_lem_72 (n : ℕ) : ∀ (H : Type) [Group H] [Fintype H], Nat.card H ≤ n →
    AuxNs2126 H → ∀ (m : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ H W), finrank ℂ W ≤ m → AuxNs6687 τ.character := by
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
      rw [eq_of_complex_lem_964]
      exact complex_lem_165
    | succ m h_step_41044 =>
      intro W _ _ _ τ hm
      by_cases hW : Nontrivial W
      swap
      · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hW
        rw [eq_of_complex_lem_964]
        exact complex_lem_165
      by_cases hirr : submoduleComplexDef_12 τ
      swap
      · obtain ⟨W₁, W₂, _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, hsum⟩ :=
          finrank_complex_lt_lem τ hW hirr
        have := (h_step_41044 W₁ τ₁ (by omega)).add (h_step_41044 W₂ τ₂ (by omega))
        convert this using 1
        funext h
        exact hsum h
      by_cases h_step_20500 : Function.Injective τ
      swap
      · obtain ⟨Q, _, _, π, τ', hπ, hQ, rfl⟩ := complex_card_lt_lem τ h_step_20500
        have h_step_22423 : Nat.card Q ≤ n := by
          rw [Nat.card_eq_fintype_card] at hc ⊢
          omega
        have := ihn Q h_step_22423 (hH.aux_lem_458 π hπ) (finrank ℂ W) W τ' le_rfl
        exact this.of_complex_lem_7 π hπ
      by_cases hc' : ∀ a b : H, a * b = b * a
      · obtain ⟨ψ, hψ⟩ := complex_eq_lem_360 τ hirr hc'
        rw [show τ.character = fun h => (ψ h : ℂ) from funext hψ]
        exact complex_lem_185 ψ
      push_neg at hc'
      obtain ⟨A, hA, h_step_30459, hnc⟩ := subgroup_le_lem hH hc'
      obtain ⟨S, W', _, _, _, τ', hS, hχ⟩ := subgroup_complex_ne_lem τ hirr h_step_20500 A hA h_step_30459 hnc
      have hSn : Nat.card S ≤ n := by
        have h1 : Nat.card S ≤ Nat.card H := Subgroup.card_le_card_group S
        have h2 : Nat.card S ≠ Nat.card H := fun h => hS (Subgroup.card_eq_iff_eq_top S |>.mp h)
        omega
      have := ihn S hSn (hH.aux_lem_20 S) (finrank ℂ W') W' τ' le_rfl
      rw [show τ.character = subgroup_complex_aux S τ'.character from funext hχ]
      exact this.subgroup_complex_aux S

theorem of_complex_lem_10 {H : Type} [Group H] [Fintype H] (hH : AuxNs2126 H)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) : AuxNs6687 τ.character :=
  aux_lem_72 _ H le_rfl hH _ W τ le_rfl

end aux_sym_10207
