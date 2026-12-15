import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CombinatoricsGraphNs660
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem combinatorics_graph_eq_lem_2168 : IsCoreArithmeticEqPred818 := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_6654, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r IsConvexMeasureExistsPred82 hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y (⌈(a x : ℝ) * S.val_fld_2806⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.galoisPrimeDef_2) ∧
      ∀ P ∈ S.W, ∀ E, IsZmodZmodExistsPred4 ((P : ℕ) ^ n) Z E p →
        dist (A.primeDef_126 P y) (S.ζ P E (Pi.single x (a x))) ≤
            a x * (S.eL + S.coreArithmeticDef_620 (S.val_fld_44 + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (IsConvexMeasureExistsPred82 x.1).1 (IsConvexMeasureExistsPred82 x.1).2 hπ
  choose y polynomial_rings_eq_lem_7266 ly CoreArithmeticNs834 ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.CombinatoricsGraphNs470 := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, primeZmodDef_6, hY⟩ := card_exists_lem_64 d y S.hA (r := r) S.one_le polynomial_rings_eq_lem_7266
      (fun x => (ly x).core_arithmetic_le_lem_78 (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at primeZmodDef_6
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) ≤ cardSumDef_10 S z a := by
    rw [Finset.card_univ, cardSumDef_10]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => CoreArithmeticNs834 x
    linarith
  have h_mem_hyp_2608 := d.convex_measure_eq_zero_lem_348 hY.fin
  have hM := h_step_hyp_6654 S err (cardSumDef_10 S z a) S.η hY.convex_measure_le_lem_1566 S.val_fld_6058 fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, primeZmodDef_6, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, h_step_hyp_58940⟩ := hM
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  have h_sum_hyp_8 := h_step_hyp_58940 P hP h_le_hyp_15198
  have hz := S.convex_measure_prop_lem_1608 P hP
  have linear_recurrence_eq_lem_96 : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) linear_recurrence_eq_lem_96
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have h_abs_hyp_36 : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
      dist (A.primeDef_126 P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.coreArithmeticDef_620 (S.val_fld_44 + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.CombinatoricsGraphNs470 : ℝ) * err P) ≤ S.mvpoly_poly_eq_lem_4 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_sum_hyp_8 (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq
      (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have tensor_liouville_exists_lem_58 : dist (A.primeDef_126 P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
          dist (A.primeDef_126 P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.CombinatoricsGraphNs470 : ℝ) * err P) := red
  rw [Finset.card_univ] at tensor_liouville_exists_lem_58
  calc dist (A.primeDef_126 P Y) (S.ζ P E a) ≤ _ := tensor_liouville_exists_lem_58
    _ ≤ _ := add_le_add h_abs_hyp_36 hcs
    _ = _ := by ring

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CombinatoricsGraphNs660
