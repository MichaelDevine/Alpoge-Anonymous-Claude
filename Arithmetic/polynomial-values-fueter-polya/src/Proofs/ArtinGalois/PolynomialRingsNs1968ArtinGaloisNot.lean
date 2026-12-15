module
public import Proofs.PolynomialRings.PolynomialRingsNs1968MvpolyPoly318

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14

private theorem artin_galois_not_lem_60 {e : ℕ} {σ K : Type} [Field K] [CharZero K] {t : σ → K}
    (h : Exceptional e t) : ¬ AlgebraicIndependent ℚ t := by
  obtain ⟨H, hH, -, he⟩ := h
  intro hind
  have IsConvexMeasureExistsPred82 : AlgebraicIndependent ℤ t := hind.restrictScalars (Int.cast_injective (α := ℚ))
  exact hH (IsConvexMeasureExistsPred82 (by rw [he, map_zero]))

private theorem artin_galois_eq_lem_9254 (X : ComplexAnalyticNs64) (k : X.γ) :
    (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) =
      Sum.elim X.T (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) ∘
        fun o => o.elim (Sum.inr none) (Sum.elim (fun i => Sum.inr (some i)) Sum.inl) := by
  funext o
  rcases o with _ | _ | _ <;> rfl

theorem artin_galois_eq_lem_2150 : IsPolynomialRingsEqPred1280 := by
  intro X g hX k
  by_contra matrix_linear_mem_lem_1702
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hcj : AlgebraicIndependent ℚ (X.c ∘ X.j) := hy.comp Sum.inl Sum.inl_injective
  have h_step_hyp_2966 : Transcendental (Algebra.adjoin ℚ (Set.range (X.c ∘ X.j))) (X.c k) :=
    Transcendental.of_tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _) matrix_linear_mem_lem_1702
  have hu := (AlgebraicIndependent.option_iff (x := X.c ∘ X.j) (a := X.c k)).2 ⟨hcj, h_step_hyp_2966⟩
  have hmem : ∀ x ∈ Set.range (X.c ∘ X.j) ∪ {X.c k}, x ∈ X.κ := by
    rw [hX.base]
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    · rw [Set.mem_singleton_iff.1 h]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hrange : Set.range (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) ⊆
      Set.range (algebraMap X.κ X.K) := by
    rintro _ ⟨o, rfl⟩
    refine ⟨⟨_, hmem _ ?_⟩, rfl⟩
    rcases o with _ | i
    · exact Or.inr rfl
    · exact Or.inl ⟨i, rfl⟩
  have core_arithmetic_eq_lem_7230 := hu.sumElim_of_tower hrange X.basis.1
  have hH : AlgOfSize g X.y (X.c k) := hX.size.1 k
  apply artin_galois_not_lem_60 hH
  rw [artin_galois_eq_lem_9254]
  refine core_arithmetic_eq_lem_7230.comp _ ?_
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
