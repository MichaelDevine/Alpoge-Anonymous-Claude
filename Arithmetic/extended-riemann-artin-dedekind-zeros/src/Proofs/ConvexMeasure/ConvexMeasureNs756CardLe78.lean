module
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

variable {Pl h_step_hyp_49496 σ : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {N Q : σ → ℕ}

private theorem card_le_lem_78 (n : ℕ) (c : ℤ) :
    ((Finset.range n).filter (fun k : ℕ => (k : ℤ) + c < 0 ∨ (n : ℤ) ≤ k + c)).card ≤ c.natAbs := by
  rcases le_or_gt 0 c with hc | hc
  · have hca : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc
    calc _ ≤ (Finset.Ico (n - c.natAbs) n).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_Ico]
          omega
      _ ≤ c.natAbs := by simp; omega
  · have hca : (c.natAbs : ℤ) = -c := by rw [Int.ofNat_natAbs_of_nonpos hc.le]
    calc _ ≤ (Finset.range c.natAbs).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_range]
          omega
      _ = c.natAbs := Finset.card_range _

private theorem sum_zmod_mem_lem_10 (n : ℕ) [NeZero n] (f : ℕ → ℕ) :
    ∑ a : ZMod n, f a.val = ∑ k ∈ Finset.range n, f k := by
  obtain _ | k := n
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range (fun i => f i) (k + 1)

private theorem card_abs_zmod_ne_lem (n m : ℕ) [NeZero n] [NeZero m] (u : ℤ) :
    (Finset.univ.filter (fun p : ZMod n × ZMod m =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (n : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ)))).card ≤
      m * (u.natAbs * m) := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  calc _ ≤ ∑ _b : ZMod m, u.natAbs * m := by
        apply Finset.sum_le_sum
        intro b _
        have h1 := sum_zmod_mem_lem_10 n (fun k => if ((k : ℤ) + u * (b.val : ℤ) < 0 ∨
          (n : ℤ) ≤ (k : ℤ) + u * (b.val : ℤ)) then 1 else 0)
        rw [h1, ← Finset.card_filter]
        refine (card_le_lem_78 n _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ (ZMod.val_lt b).le
    _ = m * (u.natAbs * m) := by simp [ZMod.card]


theorem convex_measure_le_of_abs_lem_30 [Fintype σ] [DecidableEq σ] [∀ α, NeZero (N α)] (u : ℤ) {Z : towerBound → Box N} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    {CoreArithmeticNs2996 : ℝ} (matrix_eq_zero_lem_168 : 0 < CoreArithmeticNs2996) (val_fld_2332 : IsConvexMeasureLePred28 e N (|u| * CoreArithmeticNs2996) 1) (π : Pl) :
    card_abs_prod_le_lem (fun o => IsConvexMeasureLePred126 e u (Z o) π = true) ≤ 1 / CoreArithmeticNs2996 := by
  classical
  have hab : e.up π ≠ e.lo π := by
    intro h
    have := e.injective h
    simp at this
  let f : Box N →+ ZMod (N (e.up π)) × ZMod (N (e.lo π)) :=
    { toFun := fun z => (z (e.up π), z (e.lo π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    refine ⟨Pi.single (e.up π) x + Pi.single (e.lo π) y, ?_⟩
    simp [f, hab, hab.symm]
  have hU : MatrixLinearNs1134 (fun o => f (Z o)) := IsConvexMeasureExistsPred82.comp (convex_measure_prop_of_surj_lem_8 f hf)
  have hpr : card_abs_prod_le_lem (fun o => IsConvexMeasureLePred126 e u (Z o) π = true) = card_abs_prod_le_lem (fun o => (fun p : ZMod (N (e.up π)) × ZMod (N (e.lo π)) =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (N (e.up π) : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ))) (f (Z o))) :=
    CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => by simp [IsConvexMeasureLePred126, f]
  rw [hpr]
  refine (le_of_eq (CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hU (fun p : ZMod (N (e.up π)) × ZMod (N (e.lo π)) =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (N (e.up π) : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ))))).trans ?_
  rw [ComplexAnalyticNs196.card_abs_prod_le_lem]
  have hcard := card_abs_zmod_ne_lem (N (e.up π)) (N (e.lo π)) u
  have hn : (0 : ℝ) < N (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : (0 : ℝ) < N (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hg := val_fld_2332 π
  have hu : ((|u| : ℤ) : ℝ) = (u.natAbs : ℝ) := (Nat.cast_natAbs u).symm
  rw [hu, mul_one] at hg
  rw [Fintype.card_prod, ZMod.card, ZMod.card, div_le_div_iff₀ (by rw [Nat.cast_mul]; exact mul_pos hn hm) matrix_eq_zero_lem_168]
  have hc := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Finset.filter_congr_decidable]
  push_cast at hc ⊢
  nlinarith [mul_le_mul_of_nonneg_right hc matrix_eq_zero_lem_168.le, mul_le_mul_of_nonneg_left hg hm.le]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756
