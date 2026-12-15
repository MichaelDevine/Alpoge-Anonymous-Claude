module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeZmodZmod64
public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeZmodLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1984

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem abs_le_of_log_card_lem {Γ : Type} [Fintype Γ] {q d s : ℕ} [NeZero q] [NeZero d] [NeZero s] (h_diff_hyp_96 : d ≤ q)
    (hs : s = q / d) {B : towerBound → Γ} {X : towerBound → ZMod q} (hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X)) :
    ∃ X' : towerBound → ZMod (d * s), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X') ∧ card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 X o ≠ core_arithmetic_iff_lem_206 X' o) ≤ (d : ℝ) / q := by
  classical
  have h_le_hyp_7908 : d * s ≤ q := by rw [hs]; exact Nat.mul_div_le q d
  have h_eq_hyp_310 : q - d * s ≤ d := by
    rw [hs]
    have h1 := Nat.div_add_mod q d
    have h2 := Nat.mod_lt q (Nat.pos_of_ne_zero (NeZero.ne d))
    have h3 : d * (q / d) ≤ q := Nat.mul_div_le q d
    omega
  let φ : ZMod q × ZMod (d * s) → ZMod (d * s) × ZMod q := fun p =>
    if p.1.val < d * s then (((p.1.val : ℕ) : ZMod (d * s)), ((p.2.val : ℕ) : ZMod q)) else (p.2, p.1)
  have hinj : Function.Injective φ := by
    rintro ⟨x1, e1⟩ ⟨core_arithmetic_le_lem_5742, e2⟩ h
    have he1 : e1.val < q := lt_of_lt_of_le (ZMod.val_lt e1) h_le_hyp_7908
    have matrix_linear_eq_lem_6442 : e2.val < q := lt_of_lt_of_le (ZMod.val_lt e2) h_le_hyp_7908
    simp only [φ] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      have ha' := congrArg ZMod.val ha
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at ha'
      rw [ZMod.val_natCast_of_lt he1, ZMod.val_natCast_of_lt matrix_linear_eq_lem_6442] at hb'
      exact Prod.ext (ZMod.val_injective q ha') (ZMod.val_injective _ hb')
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt he1] at hb'
      have := ZMod.val_lt e1
      omega
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt matrix_linear_eq_lem_6442] at hb'
      have := ZMod.val_lt e2
      omega
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext hb ha
  have hcard : Fintype.card (ZMod q × ZMod (d * s)) = Fintype.card (ZMod (d * s) × ZMod q) := by
    simp only [Fintype.card_prod, ZMod.card, mul_comm]
  let h_step_hyp_60618 := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩)
  obtain ⟨E, hE, h_lt_hyp_2190⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (d * s)) (Z := mvpoly_poly_eq_lem_28 B X) hBX.1
  have h_lt_hyp_20 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B X) E) := convex_measure_iff_lem_102.2 ⟨hBX, hE, h_lt_hyp_2190.symm⟩
  let Ψ : (Γ × ZMod q) × ZMod (d * s) ≃ (Γ × ZMod (d * s)) × ZMod q :=
    ((Equiv.prodAssoc Γ (ZMod q) (ZMod (d * s))).trans (Equiv.prodCongr (Equiv.refl Γ) h_step_hyp_60618)).trans
      (Equiv.prodAssoc Γ (ZMod (d * s)) (ZMod q)).symm
  have hΨ := convex_measure_eq_lem_4042 h_lt_hyp_20 Ψ
  refine ⟨fun o => (φ (X o, E o)).1, ?_, ?_⟩
  · have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) := by
      have heq : (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) =
          fun ω => Ψ (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B X) E ω) := by
        funext ω
        first | rfl | simp [pair, Ψ, h_step_hyp_60618]
      rw [heq]; exact hΨ
    exact convex_measure_eq_lem_6298 h2
  · have himp : ∀ o, core_arithmetic_iff_lem_206 X o ≠ core_arithmetic_iff_lem_206 (fun o => (φ (X o, E o)).1) o → d * s ≤ (X o).val := by
      intro o h
      by_contra hlt
      push_neg at hlt
      apply h
      simp only [core_arithmetic_iff_lem_206, φ, if_pos hlt]
      rw [ZMod.val_natCast_of_lt hlt]
    refine le_trans (AnalyticZeroFree.prime_zmod_le_lem_10 himp) ?_
    have h_det_hyp_82 := convex_measure_eq_lem_7358 hBX
    have hc := AnalyticZeroFree.ConvexMeasureNs540.card_le_lem_816 h_det_hyp_82 (fun x : ZMod q => d * s ≤ x.val) d (by
      intro _
      calc (Finset.univ.filter fun x : ZMod q => d * s ≤ x.val).card
          ≤ (Finset.Ico (d * s) q).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_)
              (fun b _ b' _ h => ZMod.val_injective q h)
            have hb' := (Finset.mem_filter.1 hb).2
            have hlt := ZMod.val_lt b
            simp only [Finset.coe_Ico, Set.mem_Ico]
            omega
        _ = q - d * s := Nat.card_Ico _ _
        _ ≤ d := h_eq_hyp_310)
    rwa [ZMod.card] at hc

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1984
