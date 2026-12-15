module
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

variable {Pl h_step_hyp_49496 σ : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {N Q : σ → ℕ}

theorem convex_measure_le_lem_4360 [Fintype σ] [DecidableEq σ] [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {B' : towerBound → Box Q}
    {Z : towerBound → Box N} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z)) {T : ℝ} (hT : 0 < T) (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (π : Pl) :
    card_abs_prod_le_lem (fun o => IsConvexMeasureLePred116 e (B' o) (Z o) π = true) ≤ (T ^ 8)⁻¹ := by
  classical
  let f : Box Q × Box N →+ ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) :=
    { toFun := fun p => (p.1 (e.lo π), p.2 (e.lo π)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(Pi.single (e.lo π) x, Pi.single (e.lo π) y), by simp [f]⟩
  have hU : MatrixLinearNs1134 (⇑f ∘ mvpoly_poly_eq_lem_28 B' Z) := h.comp (convex_measure_prop_of_surj_lem_8 f hf)
  have h2 := CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hU
    (fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) => Q (e.lo π) ≤ p.1.val + p.2.val)
  have h3 : card_abs_prod_le_lem (fun o => IsConvexMeasureLePred116 e (B' o) (Z o) π = true) =
      PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) => Q (e.lo π) ≤ p.1.val + p.2.val) := by
    rw [← h2]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => by simp [IsConvexMeasureLePred116, f]
  have key : ∀ (inst : DecidablePred fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
      Q (e.lo π) ≤ p.1.val + p.2.val),
      ((Finset.univ.filter fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
        Q (e.lo π) ≤ p.1.val + p.2.val).card : ℝ) ≤ N (e.lo π) * N (e.lo π) := by
    intro inst
    have hS : (Finset.univ.filter fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
        Q (e.lo π) ≤ p.1.val + p.2.val) ⊆
        (Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val) ×ˢ Finset.univ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_product, Finset.mem_filter]
      have h4 := ZMod.val_lt p.2
      have h5 := hp.2
      exact ⟨⟨Finset.mem_univ _, by omega⟩, Finset.mem_univ _⟩
    have hX : (Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val).card ≤
        N (e.lo π) := by
      have h1 := Finset.card_le_card_of_injOn (fun x : ZMod (Q (e.lo π)) => x.val)
        (s := Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val)
        (t := Finset.Ico (Q (e.lo π) - N (e.lo π)) (Q (e.lo π)))
        (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_ofPred_eq,
            Finset.mem_univ, true_and, Finset.mem_Ico] at hx ⊢
          exact ⟨hx, ZMod.val_lt x⟩)
        (fun x _ y _ hxy => ZMod.val_injective _ hxy)
      rw [Nat.card_Ico] at h1
      omega
    have h7 : ((Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val) ×ˢ
        (Finset.univ : Finset (ZMod (N (e.lo π))))).card ≤ N (e.lo π) * N (e.lo π) := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card]
      exact Nat.mul_le_mul_right _ hX
    have core_arithmetic_eq_lem_23628 := (Finset.card_le_card hS).trans h7
    exact_mod_cast core_arithmetic_eq_lem_23628
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have val_fld_4070 : (0 : ℝ) < N (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_eq_hyp_7790 : 0 < T ^ 8 := by positivity
  rw [h3]
  unfold PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, div_le_iff₀ (mul_pos h_ne_zero_hyp_604 val_fld_4070)]
  refine (key _).trans ?_
  rw [inv_mul_eq_div, le_div_iff₀ h_eq_hyp_7790]
  nlinarith [mul_le_mul_of_nonneg_right (hQ (e.lo π)) val_fld_4070.le]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756
