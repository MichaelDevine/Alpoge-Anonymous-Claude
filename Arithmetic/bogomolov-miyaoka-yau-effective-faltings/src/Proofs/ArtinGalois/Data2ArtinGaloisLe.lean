import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_le_lem_1310 : IsArtinGaloisEqPred852 := by
  intro _ _ convexMeasureDef_652 k K _ _ _ _ X s b hb L w M Q r f hw _ hQ _ v
  have h0 (ξ : k) : 0 ≤ (⨅ l, v (ξ - b l)) ^ w := pow_nonneg (Real.iInf_nonneg fun _ => v.nonneg _) w
  have h1 := ((convexMeasureDef_652 k _ r (val_prod_le_lem Q f)).2 v (wt v b (fun j => (Q j).val X.x) w) fun j => h0 _).2.1
  have h2 : 0 ≤ detProdDef v (val_prod_le_lem Q f) (wt v b (fun j => (Q j).val X.x) w) :=
    Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => h0 _)
  have h3 (Q' : {Q : Fin r → Place k K // ∀ j, IsWittSubspaceExistsPred130 X b L (Q j)}) :
      wittSubspaceDef_946 v X b w f Q'.1 ≤ detProdDef v (val_prod_le_lem Q f) (wt v b (fun j => (Q j).val X.x) w) := by
    obtain ⟨Q', hQ'⟩ := Q'
    by_cases h : ∀ j, (Q' j).val X.x ∉ Set.range b
    · choose σ hσ using fun j => (hQ.ge ⟨(hQ' j).1, h j, (hQ' j).2⟩ : Q' j ∈ Set.range Q)
      obtain rfl : Q' = fun j => Q (σ j) := funext fun j => (hσ j).symm
      exact h1 σ
    · obtain ⟨j, l, hl⟩ : ∃ j l, b l = (Q' j).val X.x := by simpa using h
      have : ⨅ l, v ((Q' j).val X.x - b l) = 0 := le_antisymm
        (ciInf_le_of_le (Finite.bddBelow_range _) l (by simp [hl])) (Real.iInf_nonneg fun _ => v.nonneg _)
      rw [wittSubspaceDef_946, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [this, zero_pow hw.ne']), mul_zero]
      exact h2
  refine le_antisymm (Real.iSup_le h3 h2) (Real.iSup_le (fun σ => ?_)
    (Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => h0 _)))
  have h4 (j) : Q j ∈ measurableDef_6 X b L := hQ.le ⟨j, rfl⟩
  exact le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr h3⟩ ⟨fun j => Q (σ j), fun j => ⟨(h4 _).1, (h4 _).2.2⟩⟩ le_rfl

end Arithmetic2.Parshin.Data2
