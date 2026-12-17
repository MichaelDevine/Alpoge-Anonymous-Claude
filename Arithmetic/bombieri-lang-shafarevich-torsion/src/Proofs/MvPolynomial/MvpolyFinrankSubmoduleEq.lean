module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.Measure.MeasureDerivationMvpolyEq2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 aux_sym_5167.AuxStruct51 aux_sym_5167.aux_sym_6953 Fintype
open scoped Nat

variable {g M : ℕ}

private lemma submodule_eq_lem_25 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (n : ℕ) :
    aux_sym_2433 B y n = Submodule.span B (Set.range (aux_sym_4545 y : (Fin n → ι) → K)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction n with
    | zero =>
      rw [aux_sym_2433, pow_zero, Submodule.one_eq_span]
      refine Submodule.span_mono ?_
      rintro _ rfl
      exact ⟨Fin.elim0, by simp [aux_sym_4545]⟩
    | succ n ih =>
      rw [aux_sym_2433, pow_succ]
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      have ha' : a ∈ Submodule.span B (Set.range (aux_sym_4545 y : (Fin n → ι) → K)) := ih ha
      have hmul : Submodule.span B (Set.range (aux_sym_4545 y : (Fin n → ι) → K)) *
          Submodule.span B (Set.range y) ≤
          Submodule.span B (Set.range (aux_sym_4545 y : (Fin (n + 1) → ι) → K)) := by
        rw [Submodule.span_mul_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨Fin.snoc β i, ?_⟩
        simp [aux_sym_4545, Fin.prod_univ_castSucc]
      exact hmul (Submodule.mul_mem_mul ha' hb)
  · rintro _ ⟨β, rfl⟩
    exact aux_sym_4486 B y β

theorem finrank_card_le_lem_9 {B K ι : Type} [CommRing B] [Nontrivial B] [Field K] [Algebra B K] [Fintype ι]
    (y : ι → K) (n : ℕ) : Module.finrank B (aux_sym_2433 B y n) ≤ Fintype.card ι ^ n := by
  rw [submodule_eq_lem_25]
  have h := finrank_range_le_card (R := B) (aux_sym_4545 y : (Fin n → ι) → K)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact h

end aux_sym_5167.aux_sym_6953.AuxNs5683
