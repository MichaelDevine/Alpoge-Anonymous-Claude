module

public import Proofs.ArtinGalois.MatrixLinearNs2048InjMatrix10
public import Proofs.ArtinGalois.ArtinGaloisNs1058ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

namespace ArtinGaloisNs514

theorem convex_measure_eq_lem_4956 {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) (A : ℝ≥0) : h.ConvexMeasureReductionNs2 (y.convex_measure_le_lem_8 A) := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · rw [FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs
    · exact CoreArithmeticNs170.ConvexMeasureNs104.top _
    · exact hy.2 a
    · exact CoreArithmeticNs170.ConvexMeasureNs104.bot _

theorem polynomial_rings_exists_of_prime_lem_8 : h.ConvexMeasureReductionNs2 (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs
    · exact CoreArithmeticNs170.ConvexMeasureNs104.top _
    · exact CoreArithmeticNs170.ConvexMeasureNs104.bot _

theorem artin_galois_le_lem_516 {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.ConvexMeasureReductionNs2 (z v)) (b : ℕ) : h.W.ConvexMeasureNs104 (primeDef_2 h z b) :=
  ArtinGaloisLatticeNs2.artin_galois_prop_lem_552 h.toExt _ fun p => (hf p.1).2 _

theorem fin_place_log_le_lem : 0 ≤ h.W.M.mass_2 := by
  have h1 : ConvexMeasureNs826.matrixLinearDef_900 (⊥ : h.W.M.Sub Unit) ≤ ConvexMeasureNs826.matrixLinearDef_900 (⊤ : h.W.M.Sub Unit) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone bot_le
  rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h1
  exact h1

theorem card_le_lem_574 {ι : Type} [Fintype ι] (S T : h.W.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ T) ≤ Fintype.card ι * h.W.M.mass_2 := by
  have h0 : ConvexMeasureNs826.matrixLinearDef_900 (⊥ : h.W.M.Sub ι) ≤ ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ T) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone bot_le
  have h1 : ConvexMeasureNs826.matrixLinearDef_900 S ≤ ConvexMeasureNs826.matrixLinearDef_900 (⊤ : h.W.M.Sub ι) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top
  rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h0
  rw [ConvexMeasureNs826.card_eq_lem_38] at h1
  linarith

end ArtinGaloisNs514

open ArtinGaloisNs514 in
theorem artin_galois_le_lem_2910 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.ArtinGaloisNs1830 k), E.H ≤ H → E.MatrixLinearNs2764 (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.ConvexMeasureReductionNs2 (z v)) → -C ≤ matrixDef_2 h E (artinGaloisDef_522 h z 1) 1 := by
  obtain ⟨C₁, hC₁, core_arithmetic_exists_lem_630⟩ := log_le_lem_462 h k H
  set K : ℝ := (Fintype.card (Fin k × Fin (2 * 1)) : ℝ) * h.W.M.mass_2 with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (fin_place_log_le_lem h)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C₁ * (2 * K) + C₁ * Real.log 2, add_nonneg (mul_nonneg hC₁ (by linarith)) (mul_nonneg hC₁ polynomial_rings_mem_of_mvpoly_poly_lem_170), ?_⟩
  intro E hE h₀ z hz
  have deriv_card_coeff_prop_lem : ∀ v, h.ConvexMeasureReductionNs2 (artinGaloisDef_522 h z 1 v) := fun v => convex_measure_eq_lem_4956 h (hz v) _
  have h3 := core_arithmetic_exists_lem_630 E hE h₀ 1 le_rfl (artinGaloisDef_522 h z 1) (fun _ => (0 : h.W.M.F)) (artin_galois_le_lem_516 h _ deriv_card_coeff_prop_lem 1)
    (artin_galois_le_lem_516 h _ (fun _ => polynomial_rings_exists_of_prime_lem_8 h) 1)
  rw [ArtinGaloisNs1058.artin_galois_eq_zero_lem_250 h E h₀] at h3
  have hA := card_le_lem_574 h (primeDef_2 h (artinGaloisDef_522 h z 1) 1) (primeDef_2 h (fun _ => (0 : h.W.M.F)) 1)
  have hB := card_le_lem_574 h (primeDef_2 h (fun _ => (0 : h.W.M.F)) 1) (primeDef_2 h (artinGaloisDef_522 h z 1) 1)
  rw [inf_comm] at hB
  simp only [Nat.cast_one, mul_one] at h3
  have hsum : C₁ * ((ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h (artinGaloisDef_522 h z 1) 1) - ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h (artinGaloisDef_522 h z 1) 1 ⊓ primeDef_2 h (fun _ => (0 : h.W.M.F)) 1)) +
      (ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h (fun _ => (0 : h.W.M.F)) 1) -
        ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h (artinGaloisDef_522 h z 1) 1 ⊓ primeDef_2 h (fun _ => (0 : h.W.M.F)) 1))) ≤ C₁ * (2 * K) :=
    mul_le_mul_of_nonneg_left (by rw [hK]; linarith) hC₁
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
