import Proofs.ArtinGalois.UMatrixZmodEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
open NumberField

theorem artin_galois_eq_lem_7100 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {y} (h : y ∈ D.X) (O : ValuationSubring ℂ) :
    ∃ c₀, C.θ 3 y c₀ ≠ 0 ∧ ∀ c, linear_recurrence_le_lem (C.θ 3) c₀ y c ∈ O := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h)
  have : Nonempty (Fin (C.r 3)) := ⟨i⟩
  obtain ⟨c₀, hc⟩ := Finite.exists_max fun c => O.valuation (C.θ 3 y c)
  exact ⟨c₀, fun e => hi (by simpa [e] using hc i), fun c => by
    rw [← O.valuation_le_one_iff, linear_recurrence_le_lem, map_div₀]; exact div_le_one_of_le₀ (hc c) zero_le⟩
theorem matrix_linear_eq_lem_1168 : IsPolynomialRingsEqPred64 := by
  intro artin_galois_eq_lem_6502 fr matrix_eq_zero_lem_168 hH D C ζ z m₀ matrix_linear_le_lem_378
  classical
  obtain ⟨a, a0, ho, fx, polynomialRingsDef_528⟩ := zeta z.1
  obtain ⟨c, cl⟩ := log_height_finrank_ne_zero_lem_6 (m₀ := m₀) artin_galois_eq_lem_6502 fr matrix_eq_zero_lem_168 hH z matrix_linear_le_lem_378 (Fintype.equivFin _).toEmbedding ho
  generalize Fintype.card (MatrixLinearNs1768 (C.r 3) Empty) = m at cl
  have pa := MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul (.const a)
  obtain ⟨d, hd⟩ := (((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const (C.r 3)).mul ((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  refine ⟨m, d + c, fun y k η U N P v 𝒬 core_arithmetic_prop_lem_2620 hs matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hQ => ?_⟩
  have := core_arithmetic_prop_lem_2620.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, abs_mem_lem_412, r⟩ := polynomialRingsDef_528 k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P BinaryPolynomial).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (CoreArithmeticNs96.core_arithmetic_eq_lem_128 (W := ConvexMeasureGenNs C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => log_sum_le_of_prime_lem_14 a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => CoreArithmeticNs96.card_prop_lem_14
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        CoreArithmeticNs1878 ζ (linear_recurrence_le_lem (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .mvpoly_poly_eq_lem
      (cl y k k₁ η U N v _ _ _ _ t B core_arithmetic_prop_lem_2620 hs le abs_mem_lem_412 matrix_det_le_of_cont_lem hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := ConvexMeasureGenNs C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, schemes_curves_prop_lem_1272, g⟩ := hQ p (h p b).1
    obtain ⟨σ, polynomial_rings_eq_lem_5384, x, artinGaloisDef_1474, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := artin_galois_eq_lem_7100 C core_arithmetic_prop_lem_2620.1 O
    have f := fx O σ (val_eq_of_prime_lem_42 O vp pp (h p b).2) polynomial_rings_eq_lem_5384
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact schemes_curves_prop_lem_1272.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, IsMatrixLinearLePred76⟩ := Finite.exists_max fun c => O.valuation (linear_recurrence_le_lem (C.θ 3) c₀ y c - σ (linear_recurrence_le_lem (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, polynomial_rings_eq_lem_5384, f, fun _ => rfl, fun e => mv ?_, un, mem, IsMatrixLinearLePred76⟩
    have q : ∀ c, σ (linear_recurrence_le_lem (C.θ 3) c₀ y c) = linear_recurrence_le_lem (C.θ 3) c₀ y c := fun c => by
      have := IsMatrixLinearLePred76 c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : AlgClosureLoc10 := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨core_arithmetic_prop_lem_2620.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨core_arithmetic_prop_lem_2620.2.2.1, polynomial_rings_exists_lem_56 z f⟩, fun i j => ⟨core_arithmetic_prop_lem_2620.2.2.2 i j, ?_⟩⟩ artinGaloisDef_1474).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith

end PureShimura.H.U
