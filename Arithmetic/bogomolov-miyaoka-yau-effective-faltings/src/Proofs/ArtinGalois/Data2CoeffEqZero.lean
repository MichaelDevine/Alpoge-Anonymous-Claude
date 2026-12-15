import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2WittSubspaceLe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem coeff_eq_zero_of_mvpoly_poly_lem_50 (hp : WittSubspaceNs2.WittSubspaceNs188) (Z : Finset ArtinGaloisStruct462) : ∃ (E : Type) (_ : Field E) (_ : NumberField E)
    (_ : Algebra E ArtinGaloisStruct462) (_ : Ext E), (0 : ℝ) < finrank ℚ E ∧ ∀ a ∈ Z, ArtinGaloisNs846 E a := by
  obtain ⟨E, _, _, _, -, h⟩ := (hp.plain ℚ).2.1 Z
  obtain ⟨T, -⟩ := hp.ext E
  exact ⟨E, _, inferInstance, _, T, by exact_mod_cast finrank_pos, h⟩

theorem log_le_lem_118 {κ : Type} [Fintype κ] (x : κ → ℝ) :
    Real.log (max 1 (⨆ t, x t)) ≤ ∑ t, Real.log (max 1 (x t)) := by
  have h0 (t) : 0 ≤ Real.log (max 1 (x t)) := Real.log_nonneg (le_max_left _ _)
  cases isEmpty_or_nonempty κ
  · simp
  · obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := x)
    rw [← ht]
    exact Finset.single_le_sum (fun t _ => h0 t) (Finset.mem_univ t)

theorem finrank_log_eq_lem_2 (hp : WittSubspaceNs2.WittSubspaceNs188) {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] (T : Ext E) {c : ArtinGaloisStruct462}
    (hc : ArtinGaloisNs846 E c) : mvpolyPolyDef_48 T (fun v => Real.log (max 1 (v c))) ∧
      T.matrix_linear_eq_lem_60 (fun v => Real.log (max 1 (v c))) = finrank ℚ E * ht ![c] := by
  simpa [mvpolyPolyDef_48] using (hp.sum E T (Fin 1) ![c] fun i => by simpa using hc).2

theorem artin_galois_eq_lem_3102 : IsArtinGaloisEqPred354 := by
  intro hp mvpoly_poly_ideal_mem_lem_34 κ _ a h ha
  obtain ⟨E, _, _, _, T, hE, IsConvexMeasureExistsPred82⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 hp (Finset.univ.image a)
  have hi (t) : ArtinGaloisNs846 E (a t) := IsConvexMeasureExistsPred82 _ (Finset.mem_image_of_mem a (Finset.mem_univ t))
  obtain ⟨-, s1, -, s2, -⟩ := mvpoly_poly_ideal_mem_lem_34 E T
  obtain ⟨a1, a2⟩ := (hp.sum E T κ a hi).2
  replace a1 : mvpolyPolyDef_48 T fun v => Real.log (max 1 (⨆ i, v (a i))) := a1
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := s2 κ _ fun t => (finrank_log_eq_lem_2 hp T (hi t)).1
  have := (s1 _ _ a1 mvpoly_poly_eq_lem_1986).2.2 0 (fun v => by simpa using log_le_lem_118 _) fun v => log_le_lem_118 _
  rw [a2, polynomial_rings_eq_lem_4406, mul_zero, add_zero, Finset.sum_congr rfl fun t _ => (finrank_log_eq_lem_2 hp T (hi t)).2, ← Finset.mul_sum] at this
  refine (le_of_mul_le_mul_left this hE).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ h fun t _ => ha t

end Arithmetic2.Parshin.Data2
