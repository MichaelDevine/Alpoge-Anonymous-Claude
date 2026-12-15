module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.PolynomialRings.AbelianHeightsSumMemMvpoly

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Arithmetic2.PolynomialRingsNs260 Arithmetic2.AbelianHeights Fintype
open scoped Nat

variable {g M : ℕ}

private lemma submodule_eq_lem_202 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (n : ℕ) :
    abs_exists_lem_108 B y n = Submodule.span B (Set.range (prodDef_62 y : (Fin n → ι) → K)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction n with
    | zero =>
      rw [abs_exists_lem_108, pow_zero, Submodule.one_eq_span]
      refine Submodule.span_mono ?_
      rintro _ rfl
      exact ⟨Fin.elim0, by simp [prodDef_62]⟩
    | succ n ih =>
      rw [abs_exists_lem_108, pow_succ]
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      have ha' : a ∈ Submodule.span B (Set.range (prodDef_62 y : (Fin n → ι) → K)) := ih ha
      have hmul : Submodule.span B (Set.range (prodDef_62 y : (Fin n → ι) → K)) *
          Submodule.span B (Set.range y) ≤
          Submodule.span B (Set.range (prodDef_62 y : (Fin (n + 1) → ι) → K)) := by
        rw [Submodule.span_mul_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨Fin.snoc β i, ?_⟩
        simp [prodDef_62, Fin.prod_univ_castSucc]
      exact hmul (Submodule.mul_mem_mul ha' hb)
  · rintro _ ⟨β, rfl⟩
    exact matrix_linear_mem_lem_1108 B y β

theorem finrank_card_le_lem_56 {B K ι : Type} [CommRing B] [Nontrivial B] [Field K] [Algebra B K] [Fintype ι]
    (y : ι → K) (n : ℕ) : Module.finrank B (abs_exists_lem_108 B y n) ≤ Fintype.card ι ^ n := by
  rw [submodule_eq_lem_202]
  have h := finrank_range_le_card (R := B) (prodDef_62 y : (Fin n → ι) → K)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact h

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
