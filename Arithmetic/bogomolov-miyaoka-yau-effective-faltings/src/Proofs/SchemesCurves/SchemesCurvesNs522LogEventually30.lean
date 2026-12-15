import Proofs.SchemesCurves.SchemesCurvesNs522MatrixLinearEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

namespace SchemesCurvesNs916

theorem log_eventually_lem_30 {L : Type} [Field L] {n n' k : ℕ} {A a : Fin n → L} {B b : Fin n' → L} {γ : L} {U : ValuationSubring L}
    (h0 : γ ≠ 0) (e : ∀ i j, A i * b j = γ ^ k * a i * B j) (ha : ∀ i, a i ∈ U) (hb : ∀ j, b j ∈ U) {i₀ j₀}
    (u : U.valuation (a i₀) = 1) (u' : U.valuation (b j₀) = 1) : ConvexMeasureNs764 U k A B γ := by
  have v : ∀ i j, U.valuation (A i) * U.valuation (b j) = U.valuation γ ^ k * U.valuation (B j) * U.valuation (a i) :=
    fun i j => by rw [← map_mul, e, map_mul, map_mul, map_pow, mul_right_comm]
  have w : U.valuation (A i₀) = U.valuation γ ^ k * U.valuation (B j₀) := by simpa [u, u'] using v i₀ j₀
  refine ⟨h0, i₀, j₀, fun i => ?_, fun j => ?_, w⟩
  · have := v i j₀
    rw [u', mul_one, ← w] at this
    rw [this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (ha i))
  · have := v i₀ j
    rw [u, mul_one, w, mul_assoc, mul_right_inj' (pow_ne_zero _ (by simpa using h0))] at this
    rw [← this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (hb j))

end SchemesCurvesNs916
open SchemesCurvesNs916

theorem sum_prod_eq_lem_152 (_h : SchemesCurvesStruct18) : GeneralPosition := by
  classical
  intro K L _ _ _ _ Φ d S
  obtain ⟨f₀, m₀, e₀, s₀, u₀⟩ := schemes_curves_exists_lem S
  obtain ⟨t, ht⟩ := ex m₀
  have co := (witt_subspace_eq_of_mvpoly_poly_lem_350 Φ.toAbelianHeightsNs544).2.1
  have ne := val_ne_zero_lem_28 co
  have : ∀ y, ∃ w, sum_eq_lem_44 S.q ⤳ y → w ≠ 0 ∧ Value2 S.q (e₀ * (Φ.log_eq_lem_2 y / Φ.log_eq_lem_2 (sum_eq_lem_44 S.q))⁻¹) w := fun y => by
    by_cases h : sum_eq_lem_44 S.q ⤳ y
    · have u := schemes_curves_eq_lem_16 u₀ (val_ne_zero_lem_50 (schemes_curves_ne_zero_lem_2 co h))
      obtain ⟨w, hw⟩ := ex u.2.1
      exact ⟨w, fun _ => ⟨(mvpoly_poly_iff_lem hw).2 u, hw⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose w hw using this
  refine ⟨fun y => d t / w y, fun y h => ?_⟩
  obtain ⟨u, ⟨fs, i₀, us⟩, fr, j₀, galois_mem_lem⟩ := Φ.presentation y
  choose a ha using fun i => ex (le h (fs i))
  choose b hb using fun j => ex (le h (fr j))
  have a0 := (mvpoly_poly_iff_lem (ha i₀)).2 (val_mem_lem_76 h us)
  have matrix_linear_eq_lem_4104 := (mvpoly_poly_iff_lem (hb j₀)).2 (val_mem_lem_76 h galois_mem_lem)
  have key : ∀ f e f' e', Φ.WittSubspaceWeightsNs (Φ.log_eq_lem_2 y) f e → Value2 S.q f f' → Value2 S.q e e' → ∀ i j,
      S.A i * (e' ^ Φ.k * b j) = d f' ^ Φ.k * a i * S.B j := fun f e f' e' s v v' i j => by
    refine S.cross u f (e * Φ.log_eq_lem_2 y) f' _ _ i j s v (ha i) ?_
    convert mul (pow v' Φ.k) (hb j) using 1
    ring
  have k₀ := key f₀ _ t _ (s₀.trans (by rw [inv_div, mul_assoc, div_mul_cancel₀ _ (ne y)])) ht (hw y h).2
  have polynomial_rings_lt_lem_158 := (hw y h).1
  have k₁ : ∀ i j, S.A i * b j = (d t / w y) ^ Φ.k * a i * S.B j := fun i j => by
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← k₀, eq_div_iff (pow_ne_zero _ polynomial_rings_lt_lem_158)]
    ring
  have matrixLinearDef_936 : d t / w y ≠ 0 := fun z => S.val_fld_2588 (funext fun i => by
    have := k₁ i j₀
    rw [z, zero_pow Φ.pos.ne', zero_mul, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right matrix_linear_eq_lem_4104)
  have t0 : d t ≠ 0 := fun z => matrixLinearDef_936 (by rw [z, zero_div])
  refine ⟨matrixLinearDef_936, fun z h' => ?_, fun f e f' e' s v v' => ?_, insert (u * Φ.s i₀)⁻¹ (insert (u * Φ.log_eq_lem_2 y ^ Φ.k * Φ.r j₀)⁻¹
    (Finset.univ.image (fun i => u * Φ.s i) ∪ Finset.univ.image fun j => u * Φ.log_eq_lem_2 y ^ Φ.k * Φ.r j)),
    ?_, fun U m => ?_⟩
  · have := (hw z h').1
    have := u₀.1
    have := ne y
    have := ne z
    have := ne (sum_eq_lem_44 S.q)
    convert mul (hw z h').2 (core_arithmetic_eq_lem_90 (hw y h).2 polynomial_rings_lt_lem_158) using 1 <;> field_simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 S.val_fld_1772
    refine mul_right_cancel₀ a0 (mul_right_cancel₀ hj ?_)
    rw [← key f e f' e' s v v', mul_left_comm, k₁, mul_pow]
    ring
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rintro _ (rfl | rfl | ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩)
    exacts [us.2.2, galois_mem_lem.2.2, fs i, fr j]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at m
    have matrix_eq_lem_2602 := fun i => coeff_mem_of_mvpoly_poly_lem (m _ (.inr (.inr (.inl ⟨i, Finset.mem_univ _, rfl⟩)))) (ha i)
    have coreArithmeticDef_2492 := fun j => coeff_mem_of_mvpoly_poly_lem (m _ (.inr (.inr (.inr ⟨j, Finset.mem_univ _, rfl⟩)))) (hb j)
    exact log_eventually_lem_30 matrixLinearDef_936 k₁ matrix_eq_lem_2602 coreArithmeticDef_2492 (tensor_liouville_eq_zero_lem_2 a0 (matrix_eq_lem_2602 _) (coeff_mem_of_mvpoly_poly_lem (m _ (.inl rfl)) (core_arithmetic_eq_lem_90 (ha _) a0)))
      (tensor_liouville_eq_zero_lem_2 matrix_linear_eq_lem_4104 (coreArithmeticDef_2492 _) (coeff_mem_of_mvpoly_poly_lem (m _ (.inr (.inl rfl))) (core_arithmetic_eq_lem_90 (hb _) matrix_linear_eq_lem_4104)))

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
