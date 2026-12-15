import Proofs.CoreArithmetic.CoreArithmeticNs808PrimeEventuallyPred4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 Arithmetic2.AllDegreesForm CoreArithmeticNs3666

theorem witt_subspace_lt_lem_98 : IsCoreArithmeticEqPred2354 := by
  intro h_step_hyp_51610 h_mem_hyp_1340 h_step_hyp_48474 h_eq_hyp_244 h_step_hyp_33342 p _ _ W n ζ ξ κ l ι _ _ dep E s hp h_lin_indep_not_hyp hC hE
  have hj : ∀ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, artinGaloisDef_1574 dep β < n := fun β => lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1)
  obtain ⟨b, hb⟩ := hC.action (artinGaloisDef_1574 dep) hj E hE
  let d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => h_step_hyp_51610 p (b.X β) (b.matrixLinearDef_900 β) hp
  let absDef_436 : (ι → WittSubspaceNs46 p) → ι → WittSubspaceNs46 p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : WittSubspaceNs1048.ConvexMeasureNs106 dep × s => hb q.1 (absDef_436 q.2.1 q.1.1.1)
  obtain ⟨C, h_step_hyp_9860⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (h_step_hyp_9860 ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (h_step_hyp_9860 ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D h_le_hyp_11480 h_le_hyp_440
  choose u hu using h_le_hyp_11480
  let u' : ∀ β, WittSubspaceOverNs (d.convexMeasureDef_42 β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := h_mem_hyp_1340 p W n ζ κ (artinGaloisDef_1574 dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := h_eq_hyp_244 p W n ζ ξ κ dep E (absDef_436 y) hj hC.IsAbsExistsPred204 hE (h_step_hyp_48474 p dep (absDef_436 y))
  have h_nat_deg_hyp : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, HasHasseSchmidtDerivationKernel ((u' β).U (x β)).1 (d.convexMeasureDef_42 β 0).up
      (ξ E (matrixDef_474 β (absDef_436 y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (convex_measure_iff_lem_54.1 (h_le_hyp_440 ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) h_nat_deg_hyp.le)
  have h_cont_hyp_126 := h_step_hyp_33342 p W n ζ κ (artinGaloisDef_1574 dep) E d D _ u' x _ (zmodDef_118 ξ E (absDef_436 y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := h_cont_hyp_126.mono hcard a
  rw [hw x]
  simp only [matrixDef_172, mul_one]
  exact key

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
