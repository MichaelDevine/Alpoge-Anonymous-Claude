import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesNs940

theorem schemes_curves_finite_lem_26 (κ E : Type) [Field κ] [PerfectField κ] [Field E] [Algebra κ E]
    (hE : Finite (E →ₐ[κ] AlgebraicClosure E)) :
    Algebra.IsAlgebraic κ E ∧ FiniteDimensional κ E := by
  have halg : Algebra.IsAlgebraic κ E := by
    by_contra hna
    have : Algebra.Transcendental κ E := Algebra.transcendental_iff_not_isAlgebraic.mpr hna
    have : Finite (Field.Emb κ E) := hE
    exact not_finite (Field.Emb κ E)
  refine ⟨halg, ?_⟩
  have : Finite (Field.Emb κ E) := hE
  have : Nonempty (Field.Emb κ E) := ⟨IsScalarTower.toAlgHom κ E (AlgebraicClosure E)⟩
  have hN : Field.finSepDegree κ E ≠ 0 := by
    unfold Field.finSepDegree
    exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hrank : Module.rank κ E ≤ (Field.finSepDegree κ E : Cardinal) := by
    refine rank_le fun s hs => ?_
    let L := IntermediateField.adjoin κ (s : Set E)
    have : FiniteDimensional κ L :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    have h_step_hyp_6498 := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic κ L E
    have hLE : Field.finSepDegree κ L ≤ Field.finSepDegree κ E := by
      rw [← h_step_hyp_6498]
      have h1 : Field.finSepDegree L E ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h_step_hyp_6498; exact hN h_step_hyp_6498.symm
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h1)
    rw [Field.finSepDegree_eq_finrank_of_isSeparable] at hLE
    let v : s → L := fun i => ⟨i, IntermediateField.subset_adjoin κ _ i.2⟩
    have core_arithmetic_eq_lem_15176 : LinearIndependent κ v := by
      apply LinearIndependent.of_comp (L.val.toLinearMap)
      exact hs
    have := core_arithmetic_eq_lem_15176.fintype_card_le_finrank
    simp only [Fintype.card_coe] at this
    omega
  exact Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0))

end SchemesCurvesNs940

theorem SchemesCurvesNs940 : IsSchemesCurvesEqPred154 := by
  intro κ Y _ _ k _ _ ν hcard h hli
  have h_le_hyp_2076 : ∀ (Ω : Type) [Field Ω] [Algebra κ Ω], Finite (Σ y, k y →ₐ[κ] Ω) := by
    intro Ω _ _
    by_contra hn
    rw [not_finite_iff_infinite] at hn
    have := hcard Ω
    rw [ENat.card_eq_top_of_infinite] at this
    exact absurd this (by simp)
  have hy : ∀ y, Algebra.IsAlgebraic κ (k y) ∧ FiniteDimensional κ (k y) := fun y =>
    SchemesCurvesNs940.schemes_curves_finite_lem_26 κ (k y)
      (@Finite.of_injective _ _ (h_le_hyp_2076 (AlgebraicClosure (k y)))
        (fun f => (⟨y, f⟩ : Σ y', k y' →ₐ[κ] AlgebraicClosure (k y)))
        fun _ _ hab => by simpa using hab)
  have : ∀ y, Algebra.IsAlgebraic κ (k y) := fun y => (hy y).1
  have : ∀ y, FiniteDimensional κ (k y) := fun y => (hy y).2
  let Ω := AlgebraicClosure κ
  have hS : Finite (Σ y, k y →ₐ[κ] Ω) := h_le_hyp_2076 Ω
  have : Finite Y := Finite.of_surjective (fun p : (Σ y, k y →ₐ[κ] Ω) => p.1) fun y =>
    ⟨⟨y, IsAlgClosed.lift⟩, rfl⟩
  let : Fintype Y := Fintype.ofFinite Y
  have h_step_hyp_35856 : Nat.card (Σ y, k y →ₐ[κ] Ω) = ∑ y, Module.finrank κ (k y) := by
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact AlgHom.natCard_of_splits κ (k y) Ω (fun _ => IsAlgClosed.splits _)
  have hle := hcard Ω
  rw [ENat.card_eq_coe_natCard, h_step_hyp_35856] at hle
  have h2 := hli.fintype_card_le_finrank
  rw [Module.finrank_pi_fintype, Fintype.card_fin] at h2
  have h3 : (∑ y, Module.finrank κ (k y) : ℕ) ≤ ν := by exact_mod_cast hle
  omega

end Arithmetic2.Parshin.Scheme
