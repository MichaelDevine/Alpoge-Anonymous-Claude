module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1402

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}

theorem convex_measure_eq_zero_lem_348 (hN : ArtinGaloisNs846.N = 0) : 0 ≤ ArtinGaloisNs846.D := by
  haveI : IsEmpty (Fin ArtinGaloisNs846.N) := by rw [hN]; infer_instance
  obtain ⟨y, hy, -⟩ := ArtinGaloisNs846.prop_fld_2356 (fun ν => isEmptyElim ν) (by
    refine ⟨⟨∅, ?_⟩, fun c => ?_⟩
    · intro x x' _
      exact Subsingleton.elim _ _
    · simp only [Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one, div_one]
      have hc : ∀ ω : towerBound, (fun ν : Fin ArtinGaloisNs846.N => (isEmptyElim ν : towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) ω) = c :=
        fun ω => Subsingleton.elim _ _
      simp only [hc, eq_self_iff_true, card_abs_prod_le_lem, Set.setOf_true]
      simp)
  exact (Ext.sum_le_lem_770 _ hy.fin).trans hy.ht

end ArtinDedekindLSeries.ArtinGaloisNs1402
