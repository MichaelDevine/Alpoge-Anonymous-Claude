module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1760
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogCardSum

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3164
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field

theorem artin_galois_le_of_abs_zmod_lem {q : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {s : towerBound → ℤ} {a : ℝ} (ha : 0 ≤ a)
    {Q : ℕ} (hQ : 0 < Q) (hs : ∀ o, (|s o| : ℝ) ≤ a) :
    card_abs_prod_le_lem (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((q / Q * Q : ℕ) : ℤ))) ≤
      (2 * a + Q) / q := by
  classical
  set M := q / Q * Q
  set c := ⌈a⌉₊
  set f := ⌊a⌋₊
  have hfl : ((f : ℕ) : ℤ) = ⌊a⌋ := Int.natCast_floor_eq_floor ha
  have hsub : ∀ o, ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < (M : ℤ)) →
      (X o).val < c ∨ M ≤ (X o).val + f := by
    intro o h
    have hso := hs o
    have h1 : (s o : ℝ) ≤ a := le_trans (le_abs_self _) hso
    have h2 : -(s o : ℝ) ≤ a := le_trans (neg_le_abs _) hso
    by_cases h0 : 0 ≤ ((X o).val : ℤ) + s o
    · right
      have hlt : ¬ (((X o).val : ℤ) + s o < (M : ℤ)) := fun hh => h ⟨h0, hh⟩
      have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : s o ≤ ⌊a⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      rw [← hfl] at polynomial_rings_eq_of_mvpoly_poly_lem_1140
      omega
    · left
      have hneg : (((X o).val : ℤ) : ℝ) + (s o : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h0)
      have hx : ((X o).val : ℝ) < a := by push_cast at hneg; linarith
      exact Nat.lt_ceil.mpr hx
  have hA : card_abs_prod_le_lem (fun o => (X o).val < c) ≤ (c : ℝ) / q := by
    rw [AnalyticZeroFree.ConvexMeasureNs1740.core_arithmetic_mem_of_zmod_lem_6 hX (· < c)]
    gcongr
    calc ((Finset.range q).filter (· < c)).card ≤ (Finset.range c).card :=
          Finset.card_le_card (fun v core_arithmetic_eq_lem_15176 => by simp only [Finset.mem_filter] at core_arithmetic_eq_lem_15176; simpa using core_arithmetic_eq_lem_15176.2)
      _ = c := by simp
  have hB : card_abs_prod_le_lem (fun o => M ≤ (X o).val + f) ≤ ((q - (M - f) : ℕ) : ℝ) / q := by
    rw [AnalyticZeroFree.ConvexMeasureNs1740.core_arithmetic_mem_of_zmod_lem_6 hX (fun v => M ≤ v + f)]
    gcongr
    calc ((Finset.range q).filter (fun v => M ≤ v + f)).card ≤ (Finset.Ico (M - f) q).card :=
          Finset.card_le_card (fun v core_arithmetic_eq_lem_15176 => by
            simp only [Finset.mem_filter, Finset.mem_range] at core_arithmetic_eq_lem_15176
            simp only [Finset.mem_Ico]
            omega)
      _ = q - (M - f) := by simp
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have absDef_164 : q % Q + M = q := Nat.mod_add_div' q Q
  have hmodlt : q % Q < Q := Nat.mod_lt q hQ
  have h_card_hyp_132 : ((q - (M - f) : ℕ) : ℝ) ≤ (Q : ℝ) - 1 + f := by
    have : q - (M - f) ≤ Q - 1 + f := by omega
    calc ((q - (M - f) : ℕ) : ℝ) ≤ ((Q - 1 + f : ℕ) : ℝ) := by exact_mod_cast this
      _ = (Q : ℝ) - 1 + f := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
          simp
  have polynomial_rings_eq_lem_148 : (c : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have matrix_eq_lem_2288 : (f : ℝ) ≤ a := Nat.floor_le ha
  calc card_abs_prod_le_lem (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((M : ℕ) : ℤ)))
      ≤ card_abs_prod_le_lem (fun o => (X o).val < c ∨ M ≤ (X o).val + f) := by
        unfold card_abs_prod_le_lem
        exact measureReal_mono (fun o ho => hsub o ho)
    _ ≤ card_abs_prod_le_lem (fun o => (X o).val < c) + card_abs_prod_le_lem (fun o => M ≤ (X o).val + f) := by
        unfold card_abs_prod_le_lem
        rw [Set.setOf_or]
        exact measureReal_union_le _ _
    _ ≤ (c : ℝ) / q + ((q - (M - f) : ℕ) : ℝ) / q := add_le_add hA hB
    _ ≤ (2 * a + Q) / q := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hq.le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}

theorem artin_galois_le_of_abs_lem_4 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {Q : ℕ} (hQ : 0 < Q) (hQq : Q ≤ Y * N') {t : ℝ} {u u' : 𝓞 L}
    (hb : ∀ o j, (|(w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (u * T.IsArtinGaloisLtPred22 β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N') ∧
      (|(w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (u' * T.IsArtinGaloisLtPred22 β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N')) :
    card_abs_prod_le_lem (fun o => ¬ ∀ j, (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j ∧
             (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
      (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j ∧
        (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
      2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
  classical
  have h_lt_hyp_2004 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_le_hyp_1950 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hq : (0 : ℝ) < (Y : ℝ) * N' := mul_pos h_lt_hyp_2004 h_le_hyp_1950
  rcases lt_or_ge t 0 with ht | ht
  · by_cases hD : IsEmpty w.D
    · have h0 : card_abs_prod_le_lem (fun o => ¬ ∀ j, (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j ∧
          (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
          (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j ∧
          (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) = 0 := by
        unfold card_abs_prod_le_lem
        simp [IsEmpty.forall_iff]
      rw [h0, Fintype.card_eq_zero]
      simp
    · exfalso
      obtain ⟨j⟩ := not_isEmpty_iff.mp hD
      obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure (CoreArithmeticInjNs2)
      have h1 := (hb o j).1
      have h2 : t * ((Y : ℝ) * N') < 0 := mul_neg_of_neg_of_pos ht hq
      linarith [abs_nonneg ((((w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (u * T.IsArtinGaloisLtPred22 β N' o) j : ℤ)) : ℝ)]
  · set a := t * ((Y : ℝ) * N') with h_step_hyp_7092
    have ha : 0 ≤ a := mul_nonneg ht hq.le
    have h_step_hyp_56642 : ∀ o j, (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j =
        ((T.artinGaloisDef_634 β N' o j).val : ℤ) + (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (u * T.IsArtinGaloisLtPred22 β N' o) j := by
      intro o j
      change (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.artinGaloisDef_634 β N' o) + u * T.IsArtinGaloisLtPred22 β N' o) j = _
      rw [map_add, Finsupp.add_apply, artin_galois_eq_lem_6138]
    have h_step_hyp_24944 : ∀ o j, (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j =
        ((T.artinGaloisDef_460 β N' o j).val : ℤ) + (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (u' * T.IsArtinGaloisLtPred22 β N' o) j := by
      intro o j
      change (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.artinGaloisDef_460 β N' o) + u' * T.IsArtinGaloisLtPred22 β N' o) j = _
      rw [map_add, Finsupp.add_apply, artin_galois_eq_lem_6138]
    have hcast : (((Y * N' : ℕ) : ℝ)) = (Y : ℝ) * N' := by push_cast; ring
    have h_step_hyp_1378 : ∀ j, card_abs_prod_le_lem (fun o => ¬ (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j ∧
        (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [h_step_hyp_56642]
      have hX : MatrixLinearNs1134 (fun o => T.artinGaloisDef_634 β N' o j) :=
        AnalyticZeroFree.convex_measure_prop_of_zmod_lem_218 (E := fun j o => T.artinGaloisDef_634 β N' o j) (T.artin_galois_prop_lem_1760 β hY hN) j
      have := artin_galois_le_of_abs_zmod_lem (q := Y * N') hX (s := fun o => (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (u * T.IsArtinGaloisLtPred22 β N' o) j) ha hQ
        (fun o => (hb o j).1)
      rwa [hcast] at this
    have h_step_hyp_39306 : ∀ j, card_abs_prod_le_lem (fun o => ¬ (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j ∧
        (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [h_step_hyp_24944]
      have hX : MatrixLinearNs1134 (fun o => T.artinGaloisDef_460 β N' o j) :=
        AnalyticZeroFree.convex_measure_prop_of_zmod_lem_218 (E := fun j o => T.artinGaloisDef_460 β N' o j) (T.artin_galois_prop_lem_3030 β hY hN) j
      have := artin_galois_le_of_abs_zmod_lem (q := Y * N') hX (s := fun o => (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (u' * T.IsArtinGaloisLtPred22 β N' o) j) ha hQ
        (fun o => (hb o j).2)
      rwa [hcast] at this
    calc _ ≤ card_abs_prod_le_lem (fun o => ∃ j ∈ (Finset.univ : Finset w.D),
          (¬ (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j ∧
            (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j ∧
            (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold card_abs_prod_le_lem
          refine measureReal_mono (fun o ho => ?_)
          obtain ⟨j, hj⟩ := not_forall.mp ho
          exact ⟨j, Finset.mem_univ _, not_and_or.mp hj⟩
      _ ≤ ∑ j ∈ (Finset.univ : Finset w.D), card_abs_prod_le_lem (fun o =>
          (¬ (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j ∧
            (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j ∧
            (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.IsFinrankExistsPred28 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold card_abs_prod_le_lem
          refine (measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
          obtain ⟨j, hj, hB⟩ := ho
          exact Set.mem_biUnion hj hB
      _ ≤ ∑ _j ∈ (Finset.univ : Finset w.D), 2 * ((2 * a + Q) / ((Y : ℝ) * N')) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have matrix_eq_of_mvpoly_poly_lem_14 : ∀ A B : towerBound → Prop, card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
            intro A B
            unfold card_abs_prod_le_lem
            rw [Set.setOf_or]
            exact measureReal_union_le _ _
          refine (matrix_eq_of_mvpoly_poly_lem_14 _ _).trans ?_
          linarith [h_step_hyp_1378 j, h_step_hyp_39306 j]
      _ = 2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_hyp_7092]
          field_simp

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3164
