module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleWittSubspace454
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart21

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs2276
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem core_arithmetic_eq_lem_12726 (h₀ : A.ConvexMeasureNs104 S₀) (hU : A.ConvexMeasureNs104 U) : A.ConvexMeasureNs104 (S₀ ⊓ U.tensorLiouvilleDef_10 t) :=
  convex_measure_eq_lem_690 h₀ (matrix_eq_lem_860 t hU)
theorem log_card_abs_le_lem_10 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    (S₀ ⊓ U.tensorLiouvilleDef_10 t).map t = U := by
  rw [submodule_matrix_eq_lem_14, ht, top_inf_eq]
theorem log_card_abs_le_lem_12 (h₀ : A.ConvexMeasureNs104 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.ConvexMeasureNs104 U)
    {q : ℚ} (hq : 0 < q)
    (hn : IsAbsMatrixLePred t q) : |d.matrixDef_590 S₀ t U - (d.matrixDef_868 S₀ t - d.matrixDef_868 (matrix_linear_prop_lem_1388 S₀ U) (fromCols t (q • 1)) +
      ConvexMeasureNs826.matrixLinearDef_900 U * Real.log q)| ≤ 3 * coreArithmeticDef_2634 (2 * Fintype.card ι + 1) := by
  classical
  unfold ConvexMeasureNs62.matrixDef_590
  have hq₀ := hq.ne'
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hc : (-q⁻¹ : ℚ) ≠ 0 := by simp [hq₀]
  set K := matrix_linear_prop_lem_1388 S₀ U ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥
  have h_mem_hyp_996 := core_arithmetic_eq_lem_12726 (t := t) h₀ hU
  have hV₁ : ((S₀ ⊓ U.tensorLiouvilleDef_10 t).map ((-q⁻¹) • t) : A.M.Sub Unit) = U := by
    rw [matrix_linear_eq_of_matrix_lem_842 hc.isUnit, log_card_abs_le_lem_10 ht]
  have ker : ∀ x ∈ K.1, arithmeticAction A.M.W t (fun i => x (.inl i)) = -(q • fun k => x (.inr k)) :=
    fun x hx => eq_neg_of_add_eq_zero_left (by simpa [matrix_eq_lem_122, convex_measure_eq_lem_5700] using hx.2)
  have hK₁ : (K.map (fromCols (0 : Matrix Unit ι ℚ) 1) : A.M.Sub Unit) = U := by
    refine le_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [matrix_eq_lem_122, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, zero_add]; exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -(q • u) ∈ (S₀.map t).1 := ht ▸ submodule_iff_lem_4 _
      exact ⟨Sum.elim x u, ⟨⟨hx, hu⟩, submodule_iff_lem_2.2 (by simp [matrix_eq_lem_122, convex_measure_eq_lem_5700, e])⟩,
        by simp [matrix_eq_lem_122]⟩
  have m₁ := card_le_of_matrix_lem_18 d h_mem_hyp_996 (matrix_eq_lem_688 (convex_measure_eq_lem_7706 h₀ hU) _) (t := (-q⁻¹) • t)
    (t' := fromCols (0 : Matrix Unit ι ℚ) 1) (g := fromCols 1 0)
    (fun k j => by rcases j with i | _; exacts [by simpa using matrix_abs_lt_lem_80 k i, by simp])
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero]
      exact ⟨hx.1.1, matrix_linear_iff_of_matrix_lem.2 (by rw [ker x hx]; exact U.1.neg_mem (U.1.smul_mem q hx.1.2))⟩)
    (fun x hx => submodule_iff_lem_2.2 (by
      simp only [matrix_eq_lem_788, core_arithmetic_eq_lem_24950, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero, zero_add, convex_measure_eq_lem_5700]
      rw [ker x hx]; simp [smul_smul, hq₀]))
    (hK₁.trans hV₁.symm)
  have m₂ := card_le_of_matrix_lem_18 d (matrix_eq_lem_688 (convex_measure_eq_lem_7706 h₀ hU) _) h_mem_hyp_996 (t := fromCols (0 : Matrix Unit ι ℚ) 1)
    (t' := (-q⁻¹) • t) (g := fromRows 1 ((-q⁻¹) • t))
    (fun j i => by
      rcases j with k | u
      · simpa using matrix_abs_lt_lem_80 k i
      · simpa [abs_mul, abs_of_pos hq', inv_mul_le_iff₀ hq'] using hn u i)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [matrix_eq_lem_2080, core_arithmetic_eq_lem_248, convex_measure_eq_lem_5700]
      refine ⟨⟨hx.1, U.1.smul_mem _ hx.2⟩, matrix_linear_iff_of_matrix_lem.2 (submodule_iff_lem_2.2 ?_)⟩
      rw [matrix_eq_lem_122, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
      change arithmeticAction A.M.W t x + q • ((-q⁻¹) • arithmeticAction A.M.W t x) = 0
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hq₀, neg_one_smul, add_neg_cancel])
    (fun x _ => submodule_iff_lem_2.2 (by simp [Matrix.fromCols_mul_fromRows]))
    (hV₁.trans hK₁.symm)
  have matrix_linear_le_lem_2338 := d.matrix_linear_eq_of_matrix_lem_562 h_mem_hyp_996 t hc
  rw [log_card_abs_le_lem_10 ht, Rat.cast_neg, Rat.cast_inv, abs_neg, abs_inv, abs_of_pos hq', Real.log_inv] at matrix_linear_le_lem_2338
  have := d.matrix_eq_lem_1176 h₀ hU t (q • (1 : Matrix Unit Unit ℚ)) (ht ▸ le_top)
  have := combinatorics_graph_le_lem_294 (2 * Fintype.card ι + 1)
  rw [Fintype.card_sum, Fintype.card_unit] at m₁ m₂
  ring_nf at m₁ m₂ ⊢
  rw [abs_le]
  constructor <;> linarith
theorem core_arithmetic_le_of_matrix_lem_50 (h₀ : A.ConvexMeasureNs104 S₀) (hS' : A.ConvexMeasureNs104 S') {t' : Matrix Unit ι' ℚ}
    {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : IsAbsMatrixLePred g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀)
    (h₂ : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - q • (t * g)) ⊥) :
    d.matrixDef_868 S' t' ≤ d.matrixDef_590 S₀ t (S'.map t') + ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') := by
  unfold ConvexMeasureNs62.matrixDef_590
  set V : A.M.Sub Unit := S'.map t'
  have h_mem_hyp_996 : A.ConvexMeasureNs104 (S₀ ⊓ V.tensorLiouvilleDef_10 t) := core_arithmetic_eq_lem_12726 h₀ (matrix_eq_lem_2464 t' hS')
  have e : ∀ b ∈ S'.1, arithmeticAction A.M.W t' b = q • arithmeticAction A.M.W t (arithmeticAction A.M.W g b) := fun b hb => by
    have := submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 (h₂ hb))
    rwa [matrix_eq_lem_788, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_24950, sub_eq_zero] at this
  have h₁' : (S'.map g : A.M.Sub ι) ≤ S₀ ⊓ V.tensorLiouvilleDef_10 t := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨h₁ ⟨b, hb, rfl⟩, matrix_linear_iff_of_matrix_lem.2 (by
      simpa [e b hb, smul_smul, hq] using V.1.smul_mem q⁻¹ ⟨b, hb, rfl⟩)⟩
  have h₂' : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - (q • t) * g) ⊥ := by rwa [Matrix.smul_mul]
  have h₃ : V = (S₀ ⊓ V.tensorLiouvilleDef_10 t).map (q • t) := by
    rw [matrix_linear_eq_of_matrix_lem_842 hq.isUnit, submodule_matrix_eq_lem_14]
    refine (inf_eq_right.2 ?_).symm
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨q • arithmeticAction A.M.W g b, S₀.1.smul_mem q (h₁ ⟨b, hb, rfl⟩), by rw [map_smul, e b hb]⟩
  have m := card_le_of_matrix_lem_18 d h_mem_hyp_996 hS' hg h₁' h₂' h₃
  rw [d.matrix_linear_eq_of_matrix_lem_562 h_mem_hyp_996 t hq, ← matrix_linear_eq_of_matrix_lem_842 hq.isUnit, ← h₃] at m
  linarith [combinatorics_graph_le_lem_294 (Fintype.card ι + Fintype.card ι')]

theorem matrix_eq_of_prime_lem_4 [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 X X') =
      (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (X ⊔ X')) (A.IsPolynomialRingsExistsPred102 ℓ X ⊔ A.IsPolynomialRingsExistsPred102 ℓ X') := by
  have hc : matrixMatrixDef_262 ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) =
      fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ) := by
    ext i (j | j) <;> simp [matrixMatrixDef_262, Matrix.one_apply]
  unfold matrixMatrixPrimeDef
  rw [hc, matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem, A.prop_fld_1888, matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem,
    CoreArithmeticNs170.Sub.matrix_eq_lem]
private theorem matrix_linear_le_lem_200 {x₁ x₂ u w v X₁ X₂ Y₂ Y₃ : ℝ≥0∞} (h₁ : x₁ + x₂ = u + w)
    (h₂ : v + u = X₁ + X₂) (h₃ : X₂ ≤ Y₃) (h₄ : w ≤ Y₂) : x₁ + x₂ + v ≤ X₁ + Y₂ + Y₃ := by
  rw [h₁, add_right_comm, add_comm u, h₂, add_right_comm]
  exact add_le_add (add_le_add le_rfl h₄) h₃
theorem matrix_le_of_prime_lem_8 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ)
    {X X' : A.M.Sub ι}
    (h : IsAbsExistsPred156 s (X ⊓ X') = IsAbsExistsPred156 s X ⊓ IsAbsExistsPred156 s X') :
    A.matrixMatrixPrimeDef ℓ s X + A.matrixMatrixPrimeDef ℓ s X' +
        A.matrixMatrixPrimeDef ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (matrix_linear_prop_lem_1388 (IsAbsExistsPred156 s X) (IsAbsExistsPred156 s X')) ≤
      A.matrixMatrixPrimeDef ℓ s (X ⊔ X') + A.matrixMatrixPrimeDef ℓ s (X ⊓ X') +
        A.matrixMatrixPrimeDef ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 X X') := by
  rw [matrix_eq_of_prime_lem_4, matrix_eq_of_prime_lem_4]
  unfold matrixMatrixPrimeDef
  have hA := A.convex_measure_eq_of_matrix_lem_88 ℓ s X
  have hB := A.convex_measure_eq_of_matrix_lem_88 ℓ s X'
  have htop : CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ s) (X ⊔ X') = IsAbsExistsPred156 s X ⊔ IsAbsExistsPred156 s X' := CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _
  have e₂ := (A.pl ℓ).T.rel_add (matrix_le_lem_6 s ((A.IsPolynomialRingsExistsPred102 ℓ).monotone.le_map_sup X X'))
    (A.convex_measure_eq_of_matrix_lem_88 ℓ s (X ⊔ X'))
  have e₃ := (A.pl ℓ).T.convex_measure_le_of_mono_lem s (A.IsPolynomialRingsExistsPred102 ℓ (X ⊔ X')) (A.IsPolynomialRingsExistsPred102 ℓ X ⊔ A.IsPolynomialRingsExistsPred102 ℓ X')
  rw [htop] at e₂
  rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 s (A.IsPolynomialRingsExistsPred102 ℓ X)] at e₂ e₃
  rw [htop]
  refine matrix_linear_le_lem_200 ((A.pl ℓ).T.core_arithmetic_eq_lem_17832 hA hB)
    (((A.pl ℓ).T.rel_add (sup_le_sup hA hB) ((A.IsPolynomialRingsExistsPred102 ℓ).monotone.le_map_sup _ _)).symm.trans e₂)
    e₃ ?_
  rw [show CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ s) (X ⊓ X') = _ from h, matrix_eq_lem_1782]
  exact (A.pl ℓ).T.convex_measure_le_lem_3936 _ (le_inf (matrix_le_lem_6 s ((A.IsPolynomialRingsExistsPred102 ℓ).monotone inf_le_left))
    (matrix_le_lem_6 s ((A.IsPolynomialRingsExistsPred102 ℓ).monotone inf_le_right)))
include d in
theorem log_prime_prop_of_matrix_lem [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (hX : A.ConvexMeasureNs104 X)
    (hX' : A.ConvexMeasureNs104 X') (h : IsAbsExistsPred156 s (X ⊓ X') = IsAbsExistsPred156 s X ⊓ IsAbsExistsPred156 s X') :
    A.tau_2 s X + A.tau_2 s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ (IsAbsExistsPred156 s X) (IsAbsExistsPred156 s X') ≤
      A.tau_2 s (X ⊔ X') + A.tau_2 s (X ⊓ X') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ X X' := by
  have n₁ := d.summable s X hX
  have n₂ := d.summable s X' hX'
  have n₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) _
    (convex_measure_eq_lem_7706 (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ s) hX) (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ s) hX'))
  have n₄ := d.summable s _ (convex_measure_eq_lem_6516 hX hX')
  have h_le_hyp_5288 := d.summable s _ (convex_measure_eq_lem_690 hX hX')
  have h_le_hyp_4538 := d.summable (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) _ (convex_measure_eq_lem_7706 hX hX')
  simp only [matrix_eq_lem_808]
  unfold MatrixLinearNs110.tau_2
  refine hasSum_le (fun ℓ => ?_)
    (((log_prime_eq_of_matrix_lem n₁).hasSum.add (log_prime_eq_of_matrix_lem n₂).hasSum).add (log_prime_eq_of_matrix_lem n₃).hasSum)
    (((log_prime_eq_of_matrix_lem n₄).hasSum.add (log_prime_eq_of_matrix_lem h_le_hyp_5288).hasSum).add (log_prime_eq_of_matrix_lem h_le_hyp_4538).hasSum)
  have r := ENNReal.toReal_mono (by simp [log_ne_zero_of_matrix_lem, n₄, h_le_hyp_5288, h_le_hyp_4538]) (matrix_le_of_prime_lem_8 ℓ s h)
  simp [ENNReal.toReal_add, log_ne_zero_of_matrix_lem, n₁, n₂, n₃, n₄, h_le_hyp_5288, h_le_hyp_4538] at r
  simp only [matrix_ne_lem_22]
  nlinarith [mul_le_mul_of_nonneg_left r (Real.log_natCast_nonneg ℓ)]
theorem log_eq_of_matrix_lem_2 (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : IsAbsExistsPred156 (matrixMatrixDef_140 t) X = X.map t := by
  have h : (matrixProdMatrixDef_6 t : ℚ) ≠ 0 := by exact_mod_cast (matrix_lt_lem_60 t).ne'
  rw [IsAbsExistsPred156, matrix_linear_eq_of_matrix_lem_1218, matrix_linear_eq_of_matrix_lem_842 h.isUnit]
theorem log_eq_lem_24 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.matrixDef_590 S₀ t U + d.deg U = d.deg (S₀ ⊓ U.tensorLiouvilleDef_10 t) - d.deg (S₀ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) +
      A.tau_2 (matrixMatrixDef_140 t) (S₀ ⊓ U.tensorLiouvilleDef_10 t) - ConvexMeasureNs826.matrixLinearDef_900 U * Real.log (matrixProdMatrixDef_6 t) := by
  have h : (matrixProdMatrixDef_6 t : ℚ) ≠ 0 := by exact_mod_cast (matrix_lt_lem_60 t).ne'
  have det_exists_lem_30 : card_eq_lem_12 (matrixMatrixDef_140 t) (S₀ ⊓ U.tensorLiouvilleDef_10 t) = S₀ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ := by
    rw [card_eq_lem_12, matrix_linear_eq_of_matrix_lem_1218, matrix_linear_eq_of_matrix_lem_1384 h.isUnit, inf_assoc, ← matrix_eq_lem_32,
      inf_eq_right.2 bot_le]
  unfold ConvexMeasureNs62.matrixDef_590 ConvexMeasureNs62.matrixDef_868 ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [det_exists_lem_30, log_eq_of_matrix_lem_2, log_card_abs_le_lem_10 ht]
  ring
theorem log_prime_le_of_sum_lem_2 (h₀ : A.ConvexMeasureNs104 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    (hU : A.ConvexMeasureNs104 U) (hU' : A.ConvexMeasureNs104 U') :
    (d.matrixDef_590 S₀ t U + d.deg U) + (d.matrixDef_590 S₀ t U' + d.deg U') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' - 4 * Fintype.card ι ≤
      (d.matrixDef_590 S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.matrixDef_590 S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have h_eq_hyp_9278 := core_arithmetic_eq_lem_12726 (t := t) h₀ hU
  have h_eq_hyp_5300 := core_arithmetic_eq_lem_12726 (t := t) h₀ hU'
  have hsup : S₀ ⊓ (U ⊔ U').tensorLiouvilleDef_10 t = (S₀ ⊓ U.tensorLiouvilleDef_10 t) ⊔ (S₀ ⊓ U'.tensorLiouvilleDef_10 t) := by
    refine le_antisymm (fun x hx => ?_)
      (_root_.sup_le (inf_le_inf_left _ (matrix_le_lem_8 _ le_sup_left))
        (inf_le_inf_left _ (matrix_le_lem_8 _ le_sup_right)))
    obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨y, hy, mvpolyPolyMvpolyDef_202⟩ : u ∈ (S₀.map t).1 := ht ▸ submodule_iff_lem_4 u
    refine Submodule.mem_sup.2 ⟨y, ⟨hy, ?_⟩, x - y, ⟨S₀.1.sub_mem hx.1 hy, ?_⟩, add_sub_cancel y x⟩
    · refine matrix_linear_iff_of_matrix_lem.2 ?_
      rw [mvpolyPolyMvpolyDef_202]; exact hu
    · refine matrix_linear_iff_of_matrix_lem.2 ?_
      rw [map_sub, mvpolyPolyMvpolyDef_202, ← e, add_sub_cancel_left]; exact hu'
  have hinf : S₀ ⊓ (U ⊓ U').tensorLiouvilleDef_10 t = (S₀ ⊓ U.tensorLiouvilleDef_10 t) ⊓ (S₀ ⊓ U'.tensorLiouvilleDef_10 t) := by
    rw [matrix_eq_lem_32, inf_inf_distrib_left]
  have iX : ∀ V, IsAbsExistsPred156 (matrixMatrixDef_140 t) (S₀ ⊓ V.tensorLiouvilleDef_10 t) = V := fun V => by rw [log_eq_of_matrix_lem_2, log_card_abs_le_lem_10 ht]
  have tm := log_prime_prop_of_matrix_lem d (matrixMatrixDef_140 t) h_eq_hyp_9278 h_eq_hyp_5300 (by rw [← hinf, iX, iX, iX])
  rw [iX, iX] at tm
  have sl := d.matrix_card_le_lem_2 h_eq_hyp_9278 h_eq_hyp_5300
  have matrixLinearDef_900 := congrArg (· * Real.log (matrixProdMatrixDef_6 t)) (ConvexMeasureNs826.convex_measure_eq_lem_6674 U U')
  simp only [log_eq_lem_24 d ht, hsup, hinf]
  nlinarith
end CoreArithmeticNs2276
end PlacedTensorLiouville
