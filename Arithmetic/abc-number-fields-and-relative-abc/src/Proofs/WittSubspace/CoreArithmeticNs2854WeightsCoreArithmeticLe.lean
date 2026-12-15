import Proofs.WittSubspace.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmeticEqPart7
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart33
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspaceNs18
import Proofs.ConvexMeasure.HeightsCoreArithmeticNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs142
theorem core_arithmetic_le_lem_1752 {L : Type*} [CoreArithmeticExtendNs4 L] (u w : FilteredRingGrading L) : (u ⊞₂ w).matrix_linear_eq_lem_3254 = u.matrix_linear_eq_lem_3254 ⊞₂ w.matrix_linear_eq_lem_3254 := by
  symm
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

theorem core_arithmetic_le_lem_534 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by
  nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)
theorem core_arithmetic_le_lem_6298 {x x' : FilteredRingGrading 𝔏} {c : ℝ} (h : v.b x' (v.nu_2 x) - tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 ≤ c)
    (h' : v.b x (v.nu_2 x') - tensorLiouvilleDef_126 x'.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ≤ c) :
    dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 ^ 2 - 6 * c - 4 * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * √c) ≤ dist (v.nu_2 x) (v.nu_2 x') ^ 2 := by
  have short : ∀ y z, dist (v.nu_2 y) (v.nu_2 z) ≤ dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 := fun y z => (v.abs_eq_zero_lem_218 y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 ⊞₂ (2 : ℝ≥0) • x'.matrix_linear_eq_lem_3254 := by
    rw [core_arithmetic_le_lem_1752, FilteredRingGrading.abs_eq_lem_792]
  have h_le_hyp_13004 : tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 + 2 * norm_integral_eq_of_measurable_lem x'.matrix_linear_eq_lem_3254 ^ 2 ≤ tensorLiouvilleDef_126 x'.matrix_linear_eq_lem_3254 (x.matrix_linear_eq_lem_3254 ⊞₂ (2 : ℝ≥0) • x'.matrix_linear_eq_lem_3254) := by
    have := convex_measure_le_lem_3684 x'.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ((2 : ℝ≥0) • x'.matrix_linear_eq_lem_3254)
    rwa [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.nu_2 (x ⊞₂ x')) (v.nu_2 x) ≤ norm_integral_eq_of_measurable_lem x'.matrix_linear_eq_lem_3254 := E.PolynomialRingsNs34.core_arithmetic_le_lem_3248 v x x'
  have d₁₂ : dist (v.nu_2 (x ⊞₂ x')) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x')) ≤ norm_integral_eq_of_measurable_lem x'.matrix_linear_eq_lem_3254 := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.matrix_linear_eq_lem_3254 = x'.matrix_linear_eq_lem_3254 ⊞₂ x'.matrix_linear_eq_lem_3254 := by
      simpa only [one_smul, one_add_one_eq_two] using (convex_measure_mem_lem_142 1 1 x'.matrix_linear_eq_lem_3254).symm
    rw [two, core_arithmetic_le_lem_1752, e]
    simpa only [dist_self, zero_add, convex_measure_le_lem_3588] using convex_measure_eq_lem_7224 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254
        (x'.matrix_linear_eq_lem_3254 ⊞₂ x'.matrix_linear_eq_lem_3254)
  have h_step_hyp_16392 : norm_integral_eq_of_measurable_lem x'.matrix_linear_eq_lem_3254 ^ 2 - 2 * (c / 2) ≤
      (dist (v.nu_2 x) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine core_arithmetic_le_lem_534 ?_
    have IsSumZmodLePred8 := (abs_le.1 (E.PolynomialRingsNs34.abs_le_lem_1416 v x' (v.nu_2 x) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.convex_measure_eq_zero_lem_526 x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have sum_ne_zero_of_abs_lem : dist (v.nu_2 (x ⊞₂ x')) (mid (v.nu_2 x) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((tendsto_le_lem_12 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have log_eventually_lem_8 : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 - 2 * (c + norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * √c) ≤
      dist (v.nu_2 x') (mid (v.nu_2 x) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine core_arithmetic_le_lem_534 ?_
    have IsSumZmodLePred8 := (abs_le.1 (E.PolynomialRingsNs34.abs_le_lem_1416 v x (v.nu_2 x') (v.nu_2 (x ⊞₂ x')))).1
    have low := (v.convex_measure_eq_zero_lem_526 x (x ⊞₂ x')).1
    have sup := convex_measure_le_lem_3684 x.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254
    have det_eq_lem_342 := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.nu_2 x') (v.nu_2 (x ⊞₂ x')) _).trans
      (add_le_add le_rfl sum_ne_zero_of_abs_lem)) (convex_measure_eq_zero_lem_728 x.matrix_linear_eq_lem_3254)
    rw [core_arithmetic_le_lem_1752] at low
    rw [convex_measure_eq_zero_lem_266] at sup
    rw [convex_measure_eq_lem_500] at h'
    linarith
  have side : dist (v.nu_2 x') (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤
      norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 + norm_integral_eq_of_measurable_lem x'.matrix_linear_eq_lem_3254 ^ 2 + 2 * tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, NNReal.coe_ofNat]
    linarith
  have cn := tendsto_le_lem_12 (v.nu_2 x) (v.nu_2 (x ⊞₂ (2 : ℝ≥0) • x')) (v.nu_2 x')
  rw [abs_le_lem_16, dist_comm]
  linarith
end CoreArithmeticNs142

theorem core_arithmetic_le_lem_1788 : IsCoreArithmeticEqPred2442 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.convex_measure_eq_zero_lem_526 x x').1)
      (convex_measure_eq_lem_500 x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).matrix_linear_eq_lem_3254 = mid x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 := by
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs142.core_arithmetic_le_lem_1752, convex_measure_le_lem_1232, one_div]
  have det_eq_lem_278 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.nu_2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nu_2 x) ≤ 1 / 2 * dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 := by
    refine (v.abs_eq_zero_lem_218 _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, convex_measure_mem_lem_296 _ _ det_eq_lem_278]
  have d₂ : dist (v.nu_2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nu_2 x') ≤ (1 - 1 / 2) * dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 := by
    refine (v.abs_eq_zero_lem_218 _ _).1.trans_eq ?_
    rw [mean, mid, convex_measure_eq_lem_434 _ _ det_eq_lem_278]
  have sum_ne_zero_of_abs_lem : dist (v.nu_2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nu_2 x) (v.nu_2 x')) ≤
      √(2 * c + norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * √c) := by
    refine Real.le_sqrt_of_sq_le ((tendsto_le_lem_12 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := CoreArithmeticNs142.core_arithmetic_le_lem_6298 v h h'
    linarith
  have core_arithmetic_prop_lem_402 := v.abs_le_lem_368 T (v.nu_2 x) (v.nu_2 x') _ det_eq_lem_278
  have IsSumZmodLePred8 := (abs_le.1 (E.PolynomialRingsNs34.abs_le_lem_1416 v T (v.nu_2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))
      (mid (v.nu_2 x) (v.nu_2 x')))).1
  have := mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (convex_measure_eq_zero_lem_728 T.matrix_linear_eq_lem_3254)
  rw [mid] at IsSumZmodLePred8 this
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)

namespace CoreArithmeticNs2028

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem combinatorics_graph_eq_lem_2310 {τ : Type} (Z : τ → convexMeasureDef_52) : MatrixLinearNs2764 Z Z 0 := by
  simp [MatrixLinearNs2764, MatrixLinearNs370.card_abs_prod_le_lem]

theorem core_arithmetic_eq_lem_9634 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    IsCoreArithmeticPropPred62 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (absDef_190 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_190]

theorem core_arithmetic_eq_lem_16926 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    IsCoreArithmeticPropPred62 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (absDef_190 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_190]

theorem core_arithmetic_prop_lem_3040 {A : ConvexMeasureReductionNs} (P : A.CoreArithmeticInjNs2) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜' → A.CoreArithmeticNs16)
    (hw : ConvexMeasureNs2250 P w) (hw' : ConvexMeasureNs2250 P w') : ConvexMeasureNs2250 P (absDef_190 w w') := by
  unfold ConvexMeasureNs2250 IsFrame at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (MatrixLinearNs370.AlgClosureLoc6 (P.1 : ℕ))
    (MatrixLinearNs370.AlgClosureLoc6 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, absDef_190]

end CoreArithmeticNs2028

theorem core_arithmetic_eq_lem_19394 : IsCoreArithmeticEqPred2400 := by
  intro val_fld_4502 val_fld_6316 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP IsConvexMeasureExistsPred82 hZ' h
    h' ht
  have hF := CoreArithmeticNs2028.core_arithmetic_prop_lem_3040 P w w' h.1 h'.1
  have matrix_linear_exists_of_finrank_matrix_lem : ∀ {τ : Type} [Fintype τ] (X : τ → convexMeasureDef_52), convexMeasureDef_90 1 X = X :=
    fun X => funext fun _ => MatrixLinearNs370.ConvexMeasureNs182.combinatorics_graph_eq_lem_4530 _
  have hl : S.AbelianHeightsLogDerivNs P (Sum.elim Z Z') (absDef_190 w w' ∘ Sum.inl) a y e p := by
    have := (val_fld_6316 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 IsConvexMeasureExistsPred82
      (by rw [matrix_linear_exists_of_finrank_matrix_lem]; exact CoreArithmeticNs2028.combinatorics_graph_eq_lem_2310 Z) (CoreArithmeticNs2028.core_arithmetic_eq_lem_9634 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.AbelianHeightsLogDerivNs P (Sum.elim Z Z') (absDef_190 w w' ∘ Sum.inr) a' y' e' p := by
    have := (val_fld_6316 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [matrix_linear_exists_of_finrank_matrix_lem]; exact CoreArithmeticNs2028.combinatorics_graph_eq_lem_2310 Z') (CoreArithmeticNs2028.core_arithmetic_eq_lem_16926 w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.AbelianHeightsLogDerivNs P (Sum.elim Z Z') (absDef_190 w w') (absDef_178 a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((val_fld_4502 S P (absDef_190 w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.AbelianHeightsLogDerivNs P (Sum.elim Z Z') (absDef_190 w w') (absDef_178 (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((val_fld_4502 S P (absDef_190 w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (val_fld_6316 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : absDef_178 a (0 : σ' × Fin n → ℝ≥0) + absDef_178 0 a' = absDef_178 a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [absDef_178]
  rwa [hw] at hsum

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

private theorem log_le_lem_1460 {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ∧
      z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ≤ z / 2 + Real.log 2 := by
  have hm : CoreArithmeticGeneratorsNs.sumDef_10 z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ CoreArithmeticGeneratorsNs.sumDef_10 z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have h_step_hyp_32508 : (CoreArithmeticGeneratorsNs.sumDef_10 z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have h_step_hyp_56996 : Real.exp (z / 2) < CoreArithmeticGeneratorsNs.sumDef_10 z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have diff_on_diff_exists_lem_8 : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) h_step_hyp_32508
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ CoreArithmeticGeneratorsNs.sumDef_10 z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem combinatorics_graph_le_of_card_abs_lem (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 x p z).card ≤ 2 ^ p
  | 0, z => by simp [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652]
  | p + 1, z => by
    simp only [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (combinatorics_graph_le_of_card_abs_lem x p _) (combinatorics_graph_le_of_card_abs_lem x p _))

private theorem combinatorics_graph_le_lem_2228 {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := log_le_lem_1460 hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem combinatorics_graph_eq_lem_368 : IsCoreArithmeticEqPred316 := by
  intro x p z hx hz
  refine ⟨combinatorics_graph_le_of_card_abs_lem x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := combinatorics_graph_le_lem_2228 hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

section

open NumberField Module
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

private theorem padic_val_log_le_of_prime_lem_6 (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'

theorem witt_subspace_eq_lem_268 : IsCoreArithmeticEqPred2608 := by
  intro h_step_hyp_9836 A n S₀ ξ witt_subspace_eq_of_mvpoly_poly_lem_350 hκ cont
  obtain ⟨-, h_card_hyp_132, -⟩ := h_step_hyp_9836 A.F
  choose s hs using h_card_hyp_132
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      witt_subspace_eq_of_mvpoly_poly_lem_350 := witt_subspace_eq_of_mvpoly_poly_lem_350
      W := S₀.W.sigma s
      pmin := S₀.pmin
      artinGaloisDef_1300 := S₀.artinGaloisDef_1300
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      prop_fld_2326 := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      CombinatoricsGraphNs470 := S₀.CombinatoricsGraphNs470
      AbelianHeightsNs490 := S₀.AbelianHeightsNs490
      η := S₀.η
      one_le := S₀.one_le
      val_fld_6058 := S₀.val_fld_6058 },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) :=
          Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have core_arithmetic_eq_lem_15176 := padic_val_log_le_of_prime_lem_6 S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have abs_sum_le_lem_246 : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [CoreArithmeticNs106.card, ConvexMeasureReductionNs.dim, discrFinrankLogDef_4]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs2532
section Weights
variable {n : ℕ} (j : Fin n)
theorem sum_le_lem_1164 (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [core_arithmetic_eq_of_matrix_lem_476, Finset.sum_eq_single j (fun i _ h => by simp [wittSubspaceDef_758, h]) (by simp)]
  simp [wittSubspaceDef_758]
theorem core_arithmetic_lt_of_sum_lem_8 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)
        (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem core_arithmetic_le_lem_618 (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (true, i)) l = if l + 1 ≤
    j then 1 else 0 := by
  rw [core_arithmetic_eq_of_matrix_lem_476, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
      j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [wittSubspaceDef_758, if_true]; split_ifs <;> rfl, core_arithmetic_lt_of_sum_lem_8 j fun i => if l ≤
                    i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem abs_lt_lem_508 : IsConvexMeasureLePred8 (fun i => wittSubspaceDef_758 j (false, i)) fun i =>
    wittSubspaceDef_758 j (true, i) := fun l => by
  simp only [sum_le_lem_1164, core_arithmetic_le_lem_618]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem card_lt_lem_30 (κ : ℝ) :
    Heights.mass_2 n κ (fun i => wittSubspaceDef_758 j (false, i)) - Heights.mass_2 n κ
        (fun i => wittSubspaceDef_758 j (true, i)) = κ := by
  rw [Heights.mass_2, Heights.mass_2, Finset.sum_eq_single j (fun i _ h => by simp [wittSubspaceDef_758, h])
      (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
        j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [wittSubspaceDef_758, if_true]; split_ifs <;> simp, core_arithmetic_lt_of_sum_lem_8 j fun i =>
                      ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [wittSubspaceDef_758]
    ring
  · simp [wittSubspaceDef_758, Nat.eq_zero_of_not_pos h]
theorem sum_le_lem_820 {A : ConvexMeasureReductionNs} (S : CoreArithmeticNs106 A n) :
    S.κ ≤ tac_step_4 S (wittSubspaceDef_758 j) 0 ^ 2 ∧ tac_step_4 S (wittSubspaceDef_758 j) 0 ^ 2 ≤
        n * S.κ * (∑ q, (wittSubspaceDef_758 j q : ℝ)) ^ 2 := by
  have linear_recurrence_eq_lem_476 := S.prop_fld_2326
  have matrixLinearDef_936 : ∀ x y, 0 ≤ matrixMatrixDef_4 Bool n S.κ x y := fun x y => by unfold matrixMatrixDef_4; split_ifs <;> positivity
  have g1 : ∀ x y, matrixMatrixDef_4 Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold matrixMatrixDef_4
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ linear_recurrence_eq_lem_476
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (wittSubspaceDef_758 j x : ℝ) * matrixMatrixDef_4 Bool n S.κ x y * wittSubspaceDef_758 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (matrixLinearDef_936 x y)) (NNReal.coe_nonneg _)
  simp only [tac_step_4, polynomialRingsDef_1168, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y)
        (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y,
          (wittSubspaceDef_758 j x : ℝ) * matrixMatrixDef_4 Bool n S.κ x y * wittSubspaceDef_758 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [wittSubspaceDef_758, matrixMatrixDef_4, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul,
        mul_one, min_self]
    exact le_mul_of_one_le_left linear_recurrence_eq_lem_476 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y)
        (mul_nonneg (wittSubspaceDef_758 j x).coe_nonneg (wittSubspaceDef_758 j y).coe_nonneg)
    linarith
end Weights

def CombinatoricsGraphNs350 {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def tendstoCardNcardDef {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem core_arithmetic_eq_lem_20326 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    IsCoreArithmeticPropPred62 (fun v => v + shift N v) (CombinatoricsGraphNs350 w 0) (CombinatoricsGraphNs350 w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩,
      fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [sum_eq_lem_32, CombinatoricsGraphNs350, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
        mul_left_comm, mul_assoc]
theorem matrix_eq_lem_558 {A : ConvexMeasureReductionNs} {𝒜 : Type} (P : A.CoreArithmeticInjNs2) (w : 𝒜 → A.CoreArithmeticNs16) (s : A.CoreArithmeticNs16) :
    (Matrix.of fun α l => P.2 (CombinatoricsGraphNs350 w s α l)) =
      matrixMatrixDef_234 (fun _ : Unit => false) (fun _ => true) (P.2 s)
          (Matrix.of fun α l => P.2 (CombinatoricsGraphNs350 w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [CombinatoricsGraphNs350, matrixMatrixDef_234]
theorem sum_lt_lem_108 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) =
    2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem core_arithmetic_eq_of_sum_lem_70 (K : ℕ) : ∑ v : Fin (K + 2), (tendstoCardNcardDef v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold tendstoCardNcardDef; split_ifs <;> simp, sum_lt_lem_108]
  ring
theorem sum_le_lem_434 (det_eq_lem_278 : CoreArithmeticStruct148) {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {K : ℕ}
    {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (abelianHeightsDef_526 : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, norm_integral_eq_of_measurable_lem (z v) = r) (hy : ∀ v, norm_integral_eq_of_measurable_lem (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (tendstoCardNcardDef v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sum_lt_lem_108]
    field_simp
    ring
  · have det_eq_lem_342 := dist_triangle (u v) (tendstoCardNcardDef v • y v) (z v)
    have hu := hu v
    unfold tendstoCardNcardDef at det_eq_lem_342 hu
    split_ifs at det_eq_lem_342 hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at det_eq_lem_342 hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) abelianHeightsDef_526.le
    · have := det_eq_lem_278 (y v) (z v) r e (hz v) (hd v) abelianHeightsDef_526 he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) abelianHeightsDef_526.le
theorem combinatorics_graph_le_lem_3074 {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (linear_recurrence_eq_lem_476 : 0 ≤ k) (e0 : 0 ≤ e) (artin_galois_eq_lem_1644 : 0 < lam)
    (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (MatrixLinearNs1222 : 0 ≤ G) (CoreArithmeticNs3954 : G ≤ lam ^ 2 / 2)
    (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg linear_recurrence_eq_lem_476 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d])
        (half_pos artin_galois_eq_lem_1644)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) linear_recurrence_eq_lem_476
end CoreArithmeticNs2532

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end
