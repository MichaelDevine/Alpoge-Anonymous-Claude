import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.CombinatoricsGraph.ArtinGaloisNs2210ConvexMeasureSites

set_option autoImplicit false
namespace PureShimuraBounds.K.ArtinGaloisNs2210
open Polynomial Module IntermediateField

theorem tensor_liouville_eq_of_abs_lem_2 {R : ℕ} {a b : ℤ} {q : ℚ} (ArtinGaloisNs1956 : 1 ≤ R) (a0 : a ≠ 0) (ha : |a| ≤ R) (hb : |b| ≤ R) (e : a * q = b) : PolynomialRingsNs410 R q := by
  refine ⟨C a * X + C (-b), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)), natDegree_linear_le.trans ArtinGaloisNs1956,
    fun i => ?_, by simp [e]⟩
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
  split_ifs with h h'
  · omega
  · simpa using ha
  · simpa using hb
  · simp

theorem poly_abs_le_lem_6 (R : ℕ) : {z : ℂ | PolynomialRingsNs410 R z}.Finite :=
  (card_le_of_mvpoly_poly_lem_20 R).elim fun s h => s.finite_toSet.subset fun z m => m.elim fun P k => h.2 P z k.1 k.2.1 k.2.2.1 k.2.2.2

theorem matrix_linear_prop_of_matrix_lem (norm_le_lem_130 : IsNormAbsNeZeroPred) {R : ℕ} (matrix_linear_mem_of_mvpoly_poly_lem_134 : 4 ≤ R) (s : Finset ℂ) (hS : ∀ z ∈ s, PolynomialRingsNs410 R z) : ConvexMeasureSitesNs R 5 s.card ∧
    ConvexMeasureSitesNs R 6 (finrank ℚ (adjoin ℚ (s : Set ℂ))) ∧ ∃ (_ : NumberField (adjoin ℚ (s : Set ℂ))) (ζ : adjoin ℚ (s : Set ℂ)) (M : ℕ) (Δ : ℤ),
      ConvexMeasureSitesNs R 143 M ∧ IsIntegral ℤ ζ ∧ ℚ⟮ζ⟯ = ⊤ ∧ (minpoly ℤ ζ).natDegree ≤ finrank ℚ (adjoin ℚ (s : Set ℂ)) ∧
      (∀ j, |(minpoly ℤ ζ).coeff j| ≤ M * M) ∧ Δ ≠ 0 ∧ |Δ| ≤ M ∧ |NumberField.discr (adjoin ℚ (s : Set ℂ))| ≤ M ∧ ∀ z ∈ s, ∃ q : ℚ[X],
        q.degree < finrank ℚ (adjoin ℚ (s : Set ℂ)) ∧ aeval (ζ : ℂ) q = R.factorial * z ∧ ∀ m, ∃ n : ℤ, |n| ≤ M ∧ Δ * q.coeff m = n := by
  obtain ⟨s₀, c₀, h₀⟩ := card_le_of_mvpoly_poly_lem_20 R
  have sub : s ⊆ s₀ := fun z m => (hS z m).elim fun P k => h₀ P z k.1 k.2.1 k.2.2.1 k.2.2.2
  have IsPolynomialRingsIffPred36 : ∀ z ∈ s, IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree ≤ R := fun z m => by
    obtain ⟨P, a, b, -, c⟩ := hS z m
    have a := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
    rw [← aeval_map_algebraMap ℚ] at c
    exact ⟨IsAlgebraic.isIntegral ⟨_, a, c⟩, (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z a c)).trans (natDegree_map_le.trans b)⟩
  have r : ConvexMeasureSitesNs R 0 R := ⟨by omega, le_rfl⟩
  have o : ConvexMeasureSitesNs R 0 1 := r.convexMeasureDef_16 (by omega)
  have n := ((((r.add r).add o).pow (r.add o)).mul r).convexMeasureDef_16 ((Finset.card_le_card sub).trans c₀)
  have d := (r.pow n).convexMeasureDef_16 (artinGaloisDef_56 R s IsPolynomialRingsIffPred36)
  have : FiniteDimensional ℚ (adjoin ℚ (s : Set ℂ)) := finiteDimensional_adjoin fun z m => (IsPolynomialRingsIffPred36 z m).1
  have : NumberField (adjoin ℚ (s : Set ℂ)) := {}
  have linear_recurrence_eq_lem_96 : (R.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  let x : s → adjoin ℚ (s : Set ℂ) := fun z => ⟨z, subset_adjoin _ _ z.2⟩
  let ι := (adjoin ℚ (s : Set ℂ)).val
  obtain ⟨ζ, M, Δ, m, core_arithmetic_eq_of_matrix_lem_184, top, m1, log_sum_prod_exists_lem, CoreArithmeticNs646, D1, D2, co⟩ := polynomialRingsDef_528 (h := R.factorial * (R + 1)) (k := 6)
    (fun j => R.factorial * x (s.equivFin.symm j))
    (fun j => (isIntegral_algHom_iff (ι.restrictScalars ℤ) Subtype.val_injective).1 (norm_le_lem_130 R _ (hS _ (s.equivFin.symm j).2)).2.2.2.2.1)
    (fun φ ψ h => adjoin_algHom_ext ℚ fun z k => mul_left_cancel₀ linear_recurrence_eq_lem_96 (by
      simpa only [map_mul, map_natCast, Equiv.symm_apply_apply] using h (s.equivFin ⟨z, k⟩)))
    (fun φ j => by
      obtain ⟨P, a, b, c, e⟩ := hS _ (s.equivFin.symm j).2
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left (norm_le_lem_130 R _ ⟨P, a, b, c, (aeval_algHom_apply φ.toIntAlgHom _ P).trans ?_⟩).1 (Nat.cast_nonneg _)
      rw [show aeval (x (s.equivFin.symm j)) P = 0 from Subtype.ext ((aeval_algHom_apply (ι.restrictScalars ℤ) _ P).symm.trans e), map_zero])
    (n.mono (by omega)) ((r.computable_abs_exists_lem.mul (r.add o)).mono (by omega)) (d.mono (by omega))
  refine ⟨n, d, this, ζ, M, Δ, m, core_arithmetic_eq_of_matrix_lem_184, top, m1, log_sum_prod_exists_lem, CoreArithmeticNs646, D1, D2, fun z k => (co (s.equivFin ⟨z, k⟩)).imp fun q h => ⟨h.1, ?_, h.2.2⟩⟩
  rw [Equiv.symm_apply_apply] at h
  exact (aeval_algHom_apply ι ζ q).trans (congrArg ι h.2.1)

theorem artin_galois_le_lem_292 (norm_le_lem_130 : IsNormAbsNeZeroPred) : IsPolyDiscrFinrankExistsPred2 := by
  intro R S matrix_linear_mem_of_mvpoly_poly_lem_134 hS
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 65536 ≤ R := matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨s, rfl⟩ := ((poly_abs_le_lem_6 R).subset hS).exists_finset_coe
  obtain ⟨n, d, _, ζ, M, Δ, m, core_arithmetic_eq_of_matrix_lem_184, top, m1, log_sum_prod_exists_lem, CoreArithmeticNs646, D1, D2, co⟩ := matrix_linear_prop_of_matrix_lem norm_le_lem_130 (by omega) s hS
  have r : ConvexMeasureSitesNs R 0 R := ⟨by omega, le_rfl⟩
  have o : ConvexMeasureSitesNs R 0 1 := r.convexMeasureDef_16 (by omega)
  let ι := (adjoin ℚ (s : Set ℂ)).val
  have dA := d.fin (by omega)
  have polynomial_rings_le_lem_1280 := Int.ofNat_le.2 (m.fin (by omega))
  refine ⟨s.finite_toSet, (Set.ncard_coe_finset s).trans_le (n.fin (by omega)), ζ, ⟨minpoly ℤ ζ, minpoly.ne_zero core_arithmetic_eq_of_matrix_lem_184, m1.trans dA,
    fun j => (log_sum_prod_exists_lem j).trans ((Nat.cast_mul M M).ge.trans (Int.ofNat_le.2 ((m.mul m).fin (by omega)))),
    (aeval_algHom_apply (ι.restrictScalars ℤ) ζ _).trans (by rw [minpoly.aeval, map_zero])⟩, core_arithmetic_eq_of_matrix_lem_184.map (ι.restrictScalars ℤ),
    (lift_adjoin_simple ℚ _ ζ).symm.trans ((congrArg lift top).trans (lift_top ℚ _)), fun z k => ?_, dA, D2.trans polynomial_rings_le_lem_1280⟩
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := co z k
  refine ⟨C (R.factorial : ℚ)⁻¹ * q, (natDegree_C_mul_le _ _).trans ((natDegree_le_iff_degree_le.2 witt_subspace_eq_lem_336.le).trans dA), fun j => ?_, ?_⟩
  · obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_ne_zero_lem_334 j
    refine tensor_liouville_eq_of_abs_lem_2 (a := Δ * R.factorial) (o.fin (by omega)) (mul_ne_zero CoreArithmeticNs646 (Int.natCast_ne_zero.2 R.factorial_ne_zero)) ?_ (mvpoly_poly_eq_lem_1986.trans polynomial_rings_le_lem_1280) ?_
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_right D1 (Int.natCast_nonneg _)).trans ((Nat.cast_mul M _).ge.trans (Int.ofNat_le.2 ((m.mul r.computable_abs_exists_lem).fin (by omega))))
    · rw [coeff_C_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 R.factorial_ne_zero), polynomial_rings_eq_lem_4406]
  · rw [map_mul, aeval_C, core_arithmetic_exists_lem_182, map_inv₀, map_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 R.factorial_ne_zero)]

end PureShimuraBounds.K.ArtinGaloisNs2210
