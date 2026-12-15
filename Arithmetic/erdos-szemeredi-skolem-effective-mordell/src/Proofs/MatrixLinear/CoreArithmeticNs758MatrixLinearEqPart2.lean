module
public import Proofs.PolynomialRings.CoreArithmeticNs758PolynomialRings

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MatrixLinearNs24

private theorem matrix_linear_eq_of_prod_lem_2 {A : Type} [CommRing A] (u : A) (g : ℕ) :
    ∏ i : Fin (g + 1), polynomialRingsDef_886 u i = u ^ g := by
  simp [Fin.prod_univ_succ, polynomialRingsDef_886]

private theorem matrix_linear_eq_lem_11392 {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (u : A) {g : ℕ} (i : Fin g) : f (polynomialRingsDef_886 u i) = polynomialRingsDef_886 (f u) i := by
  unfold polynomialRingsDef_886
  split_ifs <;> simp

theorem matrix_linear_eq_lem_9336 : IsPolynomialRingsEqPred272 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_step_hyp_48896 φ hg hR hφ
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hg.ne'
  have artin_galois_exists_of_submodule_matrix_lem : ∀ E, φ.onBase (π.prop_fld_930.minor E) = π'.prop_fld_930.minor E := fun E => by
    rw [π.polynomial_rings_eq_lem_3164, π'.polynomial_rings_eq_lem_3164, hR]
  have hu : IsUnit (π'.prop_fld_930.minor π.base) := artin_galois_exists_of_submodule_matrix_lem π.base ▸ π.val_fld_2844.map φ.onBase
  have diff_det_eq_of_matrix_lem_6 := (hF B' K _ _ _ _ π'.prop_fld_930 π'.injective).2.2.2 π.base π'.base
  have h_eq_hyp_8270 : Matrix.diagonal (fun b => algebraMap B' T'
      (π'.mvpolyPolyIdealDef b * π'.prop_fld_930.minor π.base)) * φ.matrix =
      (algebraMap B' T').mapMatrix
        (Matrix.of fun b i => π'.prop_fld_930.minor (Function.update π'.base b (π.base i))) *
        Matrix.diagonal fun i =>
          algebraMap B' T' (polynomialRingsDef_886 (π'.prop_fld_930.minor π.base) i) := by
    ext b i
    have h := hφ.2.2 b i
    simp only [ConvexMeasureNs1584.mvpoly_poly_tot_deg_exists_lem, ConvexMeasureNs1584.mvpolyPolyIdealDef, map_mul, artin_galois_exists_of_submodule_matrix_lem, matrix_linear_eq_lem_11392 φ.onBase] at h
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, ConvexMeasureNs1584.mvpolyPolyIdealDef] using h
  have := congrArg (fun M => algebraMap B' T' (π'.prop_fld_930.minor π'.base) * M.det) h_eq_hyp_8270
  simp only [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, ← map_prod,
    Finset.prod_mul_distrib, ← map_mul, ConvexMeasureNs1584.mvpolyPolyIdealDef, matrix_linear_eq_of_prod_lem_2] at this
  have h := congrArg (fun x => algebraMap B' T' (π'.prop_fld_930.minor π.base ^ g * x)) diff_det_eq_of_matrix_lem_6
  refine (((π'.val_fld_2844.pow (g + 1)).mul (hu.pow (g + 1))).map
    (algebraMap B' T')).mul_left_cancel ?_
  simp only [map_mul, map_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this h ⊢
  linear_combination this + h

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
