module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure404

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.Order
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem measurable_sum_mem_lem {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨convex_measure_le_of_measurable_lem_50 hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [polynomial_rings_ne_zero_lem_460, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (convex_measure_le_lem_4042 f μ).trans (hB μ)

theorem convex_measure_prop_of_measurable_lem_60 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 n (a 0)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact ha.1 0
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact hB 0 μ
    · exact zero_le
  · unfold IsPrimeZmodLtPred4; split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · unfold IsPrimeZmodLtPred4; simp [show ¬ m < n by omega]

theorem zmod_eq_lem_436 {v w : ZMod p} (h : v ≠ w) : IsUnit ((w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))) := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · set x : ZMod (p ^ n) := (w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n)) with hx
    have h_step_hyp_6472 : ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) x = w - v := by
      rw [hx, map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have zmodDef_48 : ((x.val : ℕ) : ZMod p) = w - v := by
      rw [← h_step_hyp_6472, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hnd : ¬ p ∣ x.val := fun hd =>
      (sub_ne_zero.2 h.symm) (by rw [← zmodDef_48]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd)
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm

theorem zmod_exists_lem_32 {E₁ E₂ : towerBound → ZMod (p ^ n)} {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    ∃ (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)),
      absZmodDef_14 E₁ E₂ w = fun ω => β * absZmodDef_26 E₁ E₂ v ω + χ * absZmodDef_14 E₁ E₂ v ω := by
  rcases v with _ | v <;> rcases w with _ | w
  · exact absurd rfl hvw
  · exact ⟨1, (w.val : ZMod (p ^ n)), by funext ω; simp [absZmodDef_14, absZmodDef_26]⟩
  · exact ⟨1, 0, by funext ω; simp [absZmodDef_14, absZmodDef_26]⟩
  · have coeff_ne_zero_of_val_lem : v ≠ w := fun h => hvw (h ▸ rfl)
    refine ⟨(zmod_eq_lem_436 (n := n) coeff_ne_zero_of_val_lem).unit, 1, ?_⟩
    funext ω
    simp only [absZmodDef_14, absZmodDef_26, IsUnit.unit_spec]
    ring

end AnalyticZeroFree.Cone.Order
