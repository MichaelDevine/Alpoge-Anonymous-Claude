module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum290
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1760
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLe
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs2032
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}
  (T : w.ArtinGaloisNs2816 ω Y ζ)


theorem artin_galois_eq_lem_786 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (w.sumDef_290 β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  rw [CombinatoricsGraphNs232.sumDef_290, Module.Basis.repr_sum_self]

theorem card_le_lem_56 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.artinGaloisDef_1328) :
    NumberField.house ((w.sumDef_290 β j : 𝓞 L) : L) ≤ w.artinGaloisDef_1328 * (Fintype.card w.D * H') := by
  refine (w.val_fld_6436.house β (w.sumDef_290 β j)).2.trans ?_
  gcongr
  calc ∑ c, (|((w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (w.sumDef_290 β j) c : ℝ)|) ≤ ∑ _c : w.D, (H' : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [artin_galois_eq_lem_786]
        have hj : (j c : ℕ) + 1 ≤ H' := (j c).isLt
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hj
    _ = Fintype.card w.D * H' := by simp

theorem artin_galois_le_of_card_lem_26 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.artinGaloisDef_1328)
    (hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328) :
    NumberField.house ((T.m₀ : L) * (w.sumDef_290 β j : L)) ≤ w.artinGaloisDef_1328 ^ 3 * H' := by
  rw [NumberField.house_nat_mul]
  have hu := card_le_lem_56 (w := w) β j hc
  have hH : (0 : ℝ) ≤ H' := Nat.cast_nonneg _
  calc (T.m₀ : ℝ) * NumberField.house ((w.sumDef_290 β j : 𝓞 L) : L)
        ≤ w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 * (Fintype.card w.D * H')) := mul_le_mul T.prop_fld_100 hu (NumberField.house_nonneg _) hc
    _ ≤ w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 * H')) := by gcongr
    _ = w.artinGaloisDef_1328 ^ 3 * H' := by ring

theorem artin_galois_le_lem_2466 : NumberField.house ((T.H : 𝓞 L) : L) ≤ w.artinGaloisDef_1328 * w.cardDef_120 Y := by
  unfold NumberField.house
  exact (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ => (T.emb φ).2

theorem artin_galois_eq_lem_1852 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (b : Bool × (w.D → Fin H')) :
    ((T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) : 𝓞 L) : L) =
      (if b.1 then (T.H : L) else 0) + (T.m₀ : L) * (w.sumDef_290 β b.2 : L) := by
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b
  cases mvpoly_poly_eq_lem_1986 <;> simp [CombinatoricsGraphNs232.ArtinGaloisNs2816.coreArithmeticDef_22, CombinatoricsGraphNs232.IsAbsEventuallyPred10]

theorem artin_galois_le_of_card_lem_12 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.artinGaloisDef_1328) (hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S ≤ w.cardDef_120 Y)
    (h2 : 2 * w.artinGaloisDef_1328 * w.cardDef_120 Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.artinGaloisDef_842 Y S))) :
    NumberField.house ((T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  have hc : 0 ≤ w.artinGaloisDef_1328 := by linarith
  have hr : 0 ≤ w.cardDef_120 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h_step_hyp_41694 : 0 ≤ w.artinGaloisDef_1328 * w.cardDef_120 Y := mul_nonneg hc hr
  have hm := artin_galois_le_of_card_lem_26 T β b.2 hc hd
  have h_eq_hyp_9622 : w.artinGaloisDef_1328 * (3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S) ≤ w.artinGaloisDef_1328 * w.cardDef_120 Y := mul_le_mul_of_nonneg_left h3 hc
  have hm' : w.artinGaloisDef_1328 ^ 3 * (w.artinGaloisDef_842 Y S : ℝ) ≤ w.artinGaloisDef_1328 * w.cardDef_120 Y / 3 := by nlinarith
  rw [artin_galois_eq_lem_1852]
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b
  cases mvpoly_poly_eq_lem_1986
  · simp only [Bool.false_eq_true, if_false, zero_add]
    linarith
  · simp only [if_true]
    have hH := artin_galois_le_lem_2466 T
    have matrix_linear_le_lem_250 := NumberField.house_add_le ((T.H : 𝓞 L) : L) ((T.m₀ : L) * (w.sumDef_290 β polynomial_rings_eq_lem_4406 : L))
    linarith

theorem artin_galois_ne_zero_of_card_lem_2 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.artinGaloisDef_1328) (hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328)
    (hS : 100 ≤ S) (hc : w.artinGaloisDef_1328 ^ 10 ≤ S) (h3 : 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S ≤ w.cardDef_120 Y)
    (b : Bool × (w.D → Fin (w.artinGaloisDef_842 Y S))) :
    T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) ≠ 0 := by
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b
  obtain ⟨c0⟩ := (w.matrix_linear_eq_of_mvpoly_poly_lem β).index_nonempty
  have hn : 1 ≤ w.artinGaloisDef_842 Y S := by
    have := (polynomial_rings_eq_lem_4406 c0).isLt
    omega
  have hu0 : w.sumDef_290 β polynomial_rings_eq_lem_4406 ≠ 0 := by
    intro h
    have h' := artin_galois_eq_lem_786 β polynomial_rings_eq_lem_4406 c0
    rw [h, map_zero, Finsupp.zero_apply] at h'
    omega
  have hm0 : (T.m₀ : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 T.val_fld_2620.ne'
  cases mvpoly_poly_eq_lem_1986
  · simpa [CombinatoricsGraphNs232.ArtinGaloisNs2816.coreArithmeticDef_22, CombinatoricsGraphNs232.IsAbsEventuallyPred10] using mul_ne_zero hm0 hu0
  · intro h0
    have hz := congrArg (fun x : 𝓞 L => (x : L)) h0
    rw [artin_galois_eq_lem_1852] at hz
    have h_step_hyp_21172 : (T.H : L) + (T.m₀ : L) * (w.sumDef_290 β polynomial_rings_eq_lem_4406 : L) = 0 := by simpa using hz
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    have h_le_hyp_6318 : (T.H : L) = -((T.m₀ : L) * (w.sumDef_290 β polynomial_rings_eq_lem_4406 : L)) := by linear_combination h_step_hyp_21172
    have h1 := (T.emb φ).1
    have h2 : ‖φ (T.H : L)‖ ≤ w.artinGaloisDef_1328 ^ 3 * w.artinGaloisDef_842 Y S := by
      rw [h_le_hyp_6318, map_neg, norm_neg]
      exact (NumberField.norm_embedding_le_house _ φ).trans (artin_galois_le_of_card_lem_26 T β polynomial_rings_eq_lem_4406 hc0 hd)
    have hr : 0 ≤ w.cardDef_120 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnl : (w.artinGaloisDef_842 Y S : ℝ) ≤ w.cardDef_120 Y * S⁻¹ ^ 200 :=
      Nat.floor_le (mul_nonneg hr (pow_nonneg (inv_nonneg.2 (by linarith)) _))
    have hn' : (1 : ℝ) ≤ w.artinGaloisDef_842 Y S := by exact_mod_cast hn
    have h_finrank_lt_hyp_28 : 0 < w.cardDef_120 Y := by nlinarith
    have h_lt_hyp_2038 : 0 < S := by linarith
    have matrix_linear_exists_lem_1318 : 0 ≤ S⁻¹ := inv_nonneg.2 h_lt_hyp_2038.le
    have ht : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hp : S⁻¹ ^ 200 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318 ht (by norm_num)
    have h_eq_hyp_1426 : w.artinGaloisDef_1328 ^ 4 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hc
    have hSt : S * S⁻¹ ^ 2 = S⁻¹ := by field_simp
    have hinv : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hq : w.artinGaloisDef_1328 ^ 4 * S⁻¹ ^ 200 < 1 := by
      calc w.artinGaloisDef_1328 ^ 4 * S⁻¹ ^ 200 ≤ S * S⁻¹ ^ 2 := by gcongr
        _ = S⁻¹ := hSt
        _ < 1 := hinv
    have e1 : w.artinGaloisDef_1328 * ‖φ (T.H : L)‖ ≤ w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 ^ 3 * w.artinGaloisDef_842 Y S) := mul_le_mul_of_nonneg_left h2 hc0
    have e2 : w.artinGaloisDef_1328 ^ 4 * (w.artinGaloisDef_842 Y S : ℝ) ≤ w.artinGaloisDef_1328 ^ 4 * (w.cardDef_120 Y * S⁻¹ ^ 200) :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have matrix_linear_eq_lem_9940 : w.artinGaloisDef_1328 ^ 4 * S⁻¹ ^ 200 * w.cardDef_120 Y < 1 * w.cardDef_120 Y := mul_lt_mul_of_pos_right hq h_finrank_lt_hyp_28
    have matrix_linear_eq_lem_662 : w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 ^ 3 * w.artinGaloisDef_842 Y S) = w.artinGaloisDef_1328 ^ 4 * (w.artinGaloisDef_842 Y S : ℝ) := by ring
    have matrix_linear_eq_lem_8308 : w.artinGaloisDef_1328 ^ 4 * (w.cardDef_120 Y * S⁻¹ ^ 200) = w.artinGaloisDef_1328 ^ 4 * S⁻¹ ^ 200 * w.cardDef_120 Y := by ring
    linarith

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs2032
