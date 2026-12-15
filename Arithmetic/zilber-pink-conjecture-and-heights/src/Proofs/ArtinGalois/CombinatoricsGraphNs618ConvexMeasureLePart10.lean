module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_le_lem_586 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} (hω : w.ArtinGaloisNs846 ω) {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε τ' h : ℝ} (J : w.ArtinGaloisNs814 ω β q n a R B e τ ε) (ha : ConvexMeasureNs1910 n a)
    (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1) (hτ : τ ≤ τ') (hτ' : 2 * τ' ≤ 1) (hq : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n / q ≤ τ)
    (hh : ∀ P ∈ ω.S, n * Real.log P ≤ h) :
    ∃ J' : w.ArtinGaloisNs814 ω β q n a R B (e + 4 * artinGaloisDef_72 (2 * τ') h) τ' ε, J'.Y = J.Y := by
  have hκ : ∀ t s, 0 ≤ artinGaloisDef_72 t s := fun _ _ => Real.sqrt_nonneg _
  refine ⟨⟨J.Y, J.eqv, J.coreArithmeticDef_824, J.fix,
    fun X hX => CombinatoricsGraphNs232.ConvexMeasureNs14.mono w (J.approx X hX) le_rfl le_rfl
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hκ (2 * τ') h))),
    fun X hX => ?_⟩, rfl⟩
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (J.names X hX) le_rfl ?_
  intro P hP matrix_eq_zero_lem_168 E hE
  have h_le_hyp_8702 : 0 ≤ τ := le_trans (by positivity) (hq P hP)
  obtain ⟨E₀, h_step_hyp_40588⟩ := prime_exists_lem_16 w (hω hP) (n := n) (β := β) hX
  have h_det_hyp_4 : w.ConvexMeasureNs1418 P n τ E₀ (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) := h_step_hyp_40588.mono (by push_cast; exact hq P hP)
  have coeff_ne_zero_of_val_lem : card_abs_prod_le_lem (fun o => E o ≠ E₀ o) ≤ 2 * τ' := by linarith [hE.convex_measure_eq_zero_lem_774 h_det_hyp_4]
  have hU : ∀ F : towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 F → MatrixLinearNs1134 fun o (_ : Unit) => F o := fun F hF => by
    have h' := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hF (Equiv.funUnique Unit (ZMod ((P : ℕ) ^ n))).symm
    convert h' using 1
    funext o u
    simp
  have hd := w.combinatoricsGraphDef_32.log_card_le_of_prime_zmod_lem P (a := fun _ => a) (fun _ => ha) (ϱ := 1) (fun _ m μ => by exact_mod_cast polynomial_rings_lt_lem_106 m μ)
    (E := fun _ => E) (E' := fun _ => E₀) (hU E hE.deriv_norm_eventually_lem) (hU E₀ h_step_hyp_40588.deriv_norm_eventually_lem) (by linarith) hτ' (fun _ => coeff_ne_zero_of_val_lem)
  have h_ncard_lt_hyp : ∀ F : Unit → towerBound → ZMod ((P : ℕ) ^ n),
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun _ => a) F = w.combinatoricsGraphDef_32.cone_2 P n a (F ()) := by
    intro F
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, Finset.univ_unique]
    exact convex_measure_mem_lem_64 _ _
  rw [h_ncard_lt_hyp, h_ncard_lt_hyp] at hd
  have hk : artinGaloisDef_72 (2 * τ') (n * Real.log P) ≤ artinGaloisDef_72 (2 * τ') h := by
    unfold artinGaloisDef_72
    gcongr
    · linarith
    · exact hh P hP
  calc dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P n a E)
      ≤ dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P n a E₀) + dist (w.combinatoricsGraphDef_32.cone_2 P n a E₀) (w.combinatoricsGraphDef_32.cone_2 P n a E) :=
        dist_triangle _ _ _
    _ ≤ e + 4 * artinGaloisDef_72 (2 * τ') h := by
      rw [dist_comm (w.combinatoricsGraphDef_32.cone_2 P n a E₀)]
      have := matrix_eq_zero_lem_168 E₀ h_det_hyp_4
      simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hd
      linarith

end AnalyticZeroFree.Field.Quantitative
