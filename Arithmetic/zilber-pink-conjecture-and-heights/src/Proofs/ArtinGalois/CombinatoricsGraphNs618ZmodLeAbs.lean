module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Mono
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_le_of_abs_lem (w : CombinatoricsGraphNs232 L) {q : ℕ} [NeZero q] {β : L ≃ₐ[ℚ] L} {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X)
    {Δ : Type} {Z : towerBound → Δ} (hXZ : Indep X Z) (inf_place_fld_8 : Δ → 𝓞 L) {b : ℝ}
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * (coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (inf_place_fld_8 c) : ℝ) ≤ b) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E : towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 E ∧ Indep E Z ∧
      card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      card_abs_prod_le_lem (fun o => E o + w.matrix_linear_exists_lem_470 P n (inf_place_fld_8 (Z o)) ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β (w.zmodDef_188 β X (inf_place_fld_8 ∘ Z)) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + b / q := by
  obtain ⟨E₀, h_step_hyp_40588⟩ := CombinatoricsGraphNs232.prime_exists_lem_16 w hP (n := n) (β := β) hX
  obtain ⟨E, h_step_hyp_57612, h_lt_hyp_2190, h_step_hyp_29080⟩ := ConvexMeasureNs506.convex_measure_ne_lem_66 (V := fun o => w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β X o)) hXZ
    (fun ω ω' h => by simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h]) h_step_hyp_40588.1
  have h_step_hyp_30520 : Indep E Z := ConvexMeasureNs72.convex_measure_eq_lem_6492 (Y := E) h_lt_hyp_2190 (fun ω ω' h => congrArg Prod.fst h)
  have hE : card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans h_step_hyp_29080 h_step_hyp_40588.2
  refine ⟨E, h_step_hyp_57612, h_step_hyp_30520, hE, ?_⟩
  obtain ⟨h_eq_hyp_7248⟩ : Nonempty towerBound := inferInstance
  have hd : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_lt_lem
  have hb : 0 ≤ b := le_trans (by positivity) (hκ (Z h_eq_hyp_7248))
  have hB : ∀ o, coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem β) ((inf_place_fld_8 ∘ Z) o) ≤ ⌊b / Fintype.card w.D⌋₊ := fun o =>
    Nat.le_floor (by rw [le_div_iff₀ hd, mul_comm]; exact hκ (Z o))
  have h_step_hyp_38314 : (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ b := by
    have h1 := Nat.floor_le (div_nonneg hb hd.le)
    calc (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ Fintype.card w.D * (b / Fintype.card w.D) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = b := by field_simp
  have hw := card_ne_lem_10 (w.matrix_linear_eq_of_mvpoly_poly_lem β) hX (t := inf_place_fld_8 ∘ Z)
    (ConvexMeasureNs72.convex_measure_eq_lem_5114 (Y := inf_place_fld_8 ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h])) hB
  have hw' := le_trans hw (div_le_div_of_nonneg_right h_step_hyp_38314 (Nat.cast_nonneg q))
  refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β X o))
    (C := fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o) ((inf_place_fld_8 ∘ Z) o)) ≠ core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o) + (inf_place_fld_8 ∘ Z) o) ?_)
    (add_le_add hE hw')
  intro o hB' hC hA
  apply hA
  push_neg at hB' hC
  simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, CombinatoricsGraphNs232.zmodDef_188, Function.comp_apply] at hB' hC ⊢
  rw [hC, hB']
  simp only [w.matrix_eq_lem_658 hP, map_add]

theorem zmod_ne_lem_20 (w : CombinatoricsGraphNs232 L) {q q' : ℕ} [NeZero q] [NeZero q'] {β : L ≃ₐ[ℚ] L}
    {X : towerBound → convexMeasureDef_696 w.D q} {Y' : towerBound → convexMeasureDef_696 w.D q'} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y')) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E h_zmod_hyp_14 : towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E h_zmod_hyp_14) ∧
      card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      card_abs_prod_le_lem (fun o => h_zmod_hyp_14 o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' ∧
      card_abs_prod_le_lem (fun o => E o + h_zmod_hyp_14 o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β (w.zmodDef_188 β X (w.artinGaloisDef_1058 β Y')) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q := by
  obtain ⟨hX, hY, h_step_hyp_136⟩ := convex_measure_iff_lem_102.1 hXY
  obtain ⟨F₀, hF₀⟩ := CombinatoricsGraphNs232.prime_exists_lem_16 w hP (n := n) (β := β) hY
  obtain ⟨h_zmod_hyp_14, h_step_hyp_34078, h_step_hyp_18450, h_step_hyp_23446⟩ := ConvexMeasureNs506.convex_measure_ne_lem_66 (V := fun o => w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β Y' o))
    h_step_hyp_136.symm (fun ω ω' h => by simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h]) hF₀.1
  obtain ⟨E₀, h_step_hyp_40588⟩ := CombinatoricsGraphNs232.prime_exists_lem_16 w hP (n := n) (β := β) hX
  obtain ⟨E, h_step_hyp_57612, h_lt_hyp_2190, h_step_hyp_29080⟩ := ConvexMeasureNs506.convex_measure_ne_lem_66 (V := fun o => w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β X o))
    h_step_hyp_18450.symm (fun ω ω' h => by simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h]) h_step_hyp_40588.1
  have hind : Indep E h_zmod_hyp_14 :=
    ConvexMeasureNs72.convex_measure_eq_lem_5114 (Y := h_zmod_hyp_14) (ConvexMeasureNs72.convex_measure_eq_lem_6492 (Y := E) h_lt_hyp_2190 (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans h_step_hyp_29080 h_step_hyp_40588.2
  have h_step_hyp_43178 : card_abs_prod_le_lem (fun o => h_zmod_hyp_14 o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' :=
    le_trans h_step_hyp_23446 hF₀.2
  refine ⟨E, h_zmod_hyp_14, convex_measure_iff_lem_102.2 ⟨h_step_hyp_57612, h_step_hyp_34078, hind⟩, hE, h_step_hyp_43178, ?_⟩
  have hw := card_ne_lem_10 (w.matrix_linear_eq_of_mvpoly_poly_lem β) hX (t := w.artinGaloisDef_1058 β Y')
    (ConvexMeasureNs72.convex_measure_eq_lem_5114 (Y := w.artinGaloisDef_1058 β Y') h_step_hyp_136 (fun ω ω' h => by simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h]))
    (B := q') (fun o => w.zmod_le_lem_8 β (Y' o))
  have h2 : card_abs_prod_le_lem (fun o => h_zmod_hyp_14 o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β Y' o) ∨
      core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o) (w.artinGaloisDef_1058 β Y' o)) ≠ core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o) + w.artinGaloisDef_1058 β Y' o) ≤
      (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q :=
    le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (fun o h1 h2 h => h.elim h1 h2)) (add_le_add h_step_hyp_43178 hw)
  refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β X o))
    (C := fun o => h_zmod_hyp_14 o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β Y' o) ∨
      core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o) (w.artinGaloisDef_1058 β Y' o)) ≠ core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o) + w.artinGaloisDef_1058 β Y' o) ?_) ?_
  · intro o hB hC hA
    apply hA
    push_neg at hB hC
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, CombinatoricsGraphNs232.zmodDef_188] at hB hC ⊢
    rw [hC.2, hB, hC.1]
    simp only [w.matrix_eq_lem_658 hP, map_add]
  · linarith

end AnalyticZeroFree.Field.Quantitative
