import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

namespace MatrixLinearNs790

open Submodule

section CombinatoricsGraphNs214

variable {K T : Type} [Field K] {r : ℕ} (col : T → Fin r → K) (S : ℕ → Set T)

private def IsLinIndepAbsExistsPred2 {m : ℕ} (p : Fin m → T) (t : Fin m → ℕ) : Prop :=
  LinearIndependent K (fun j => col (p j)) ∧ (∀ j, p j ∈ S (t j)) ∧
    ∀ j n, t j = n + 1 → ∀ q ∈ S n, col q ∈ span K ((fun i => col (p i)) '' {i | i < j})

private lemma matrix_linear_exists_lem_418 (hS : span K (col '' ⋃ t, S t) = ⊤) {m : ℕ} (hm : m < r)
    (v : Fin m → Fin r → K) : ∃ t, ∃ q ∈ S t, col q ∉ span K (Set.range v) := by
  by_contra h
  push Not at h
  have hle : span K (col '' ⋃ t, S t) ≤ span K (Set.range v) := by
    rw [span_le]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hq
    exact h t q ht
  rw [hS, top_le_iff] at hle
  have hcard := finrank_range_le_card (R := K) v
  unfold Set.finrank at hcard
  rw [hle, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hcard
  omega

private lemma matrix_linear_exists_lem_242 (hS : span K (col '' ⋃ t, S t) = ⊤) :
    ∀ m ≤ r, ∃ (p : Fin m → T) (t : Fin m → ℕ), IsLinIndepAbsExistsPred2 col S p t := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, Fin.elim0, linearIndependent_empty_type, fun j => j.elim0, fun j => j.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨p, t, hli, hmem, artin_galois_exists_of_submodule_matrix_lem⟩ := ih (by omega)
    classical
    have hex := matrix_linear_exists_lem_418 col S hS (by omega : m < r) (fun i => col (p i))
    obtain ⟨q, hq, hqW⟩ := Nat.find_spec hex
    refine ⟨Fin.snoc p q, Fin.snoc t (Nat.find hex), ?_, ?_, ?_⟩
    · have h_eq_hyp_9734 : (fun j => col ((Fin.snoc p q : Fin (m + 1) → T) j)) =
          Fin.snoc (fun i => col (p i)) (col q) := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      rw [h_eq_hyp_9734, linearIndependent_finSnoc]
      exact ⟨hli, hqW⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hq
      · simpa using hmem i
    · intro j n
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro hn q' hq'
        simp only [Fin.snoc_last] at hn
        have polynomial_rings_le_of_mvpoly_poly_lem_152 := Nat.find_min hex (by omega : n < Nat.find hex)
        push Not at polynomial_rings_le_of_mvpoly_poly_lem_152
        refine span_mono ?_ (polynomial_rings_le_of_mvpoly_poly_lem_152 q' hq')
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp⟩
      · intro hn q' hq'
        simp only [Fin.snoc_castSucc] at hn
        refine span_mono ?_ (artin_galois_exists_of_submodule_matrix_lem i n hn q' hq')
        rintro _ ⟨k, hk, rfl⟩
        exact ⟨k.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hk, by simp⟩

end CombinatoricsGraphNs214

theorem matrix_linear_eq_lem_9426 : SchemesCurvesNs650 := by
  intro K T _ r col S hS
  exact matrix_linear_exists_lem_242 col S hS r le_rfl

end MatrixLinearNs790
