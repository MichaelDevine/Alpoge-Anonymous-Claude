import Proofs.WittSubspace.ExplicitBoundsWeightedHomogIff
import Proofs.WittSubspace.CurvesWittMvpoly18

noncomputable section
namespace ExplicitBounds.Curves

variable {K : Type} [Field K]

theorem mvpoly_poly_deriv_eq_lem_46 (p : ℕ) (u : wittMvpolyDef_18 K) :
    wittMvpolyPolyDef_28 p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3),
        (1 : Fin 2)) u := by
  simp [wittMvpolyPolyDef_28]

private theorem weighted_homog_eq_lem_4 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : wittMvpolyDef_18 K}
    {n : ℤ} (hu : u.IsWeightedHomogeneous (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) n) :
    (wittMvpolyPolyDef_28 p K u).IsWeightedHomogeneous (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) (n - a) := by
  have e0 : (mvpolyPolyDef_1180 a p ((1 : Fin 3), (0 : Fin 2)) : ℤ) = a := by
    simp [mvpolyPolyDef_1180, wittSubspaceDef_870]
  have e1 : (mvpolyPolyDef_1180 a p ((1 : Fin 3), (1 : Fin 2)) : ℤ) = p * a := by
    simp [mvpolyPolyDef_1180, wittSubspaceDef_870]
  have h0 := weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := ((MvPolynomial.isWeightedHomogeneous_X K _ ((1 : Fin 3), (0 : Fin 2))).pow
    (p - 1)).mul (weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hu ((1 : Fin 3), (1 : Fin 2)))
  rw [e0] at h0 h1
  rw [e1] at h1
  rw [mvpoly_poly_deriv_eq_lem_46]
  refine weighted_homog_prop_of_mvpoly_poly_lem_8 h0 ?_
  convert h1 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

private theorem weighted_homog_eq_lem_6 {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {g u : wittMvpolyDef_18 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) e) (j : ℕ) :
    (absDef_174 (wittMvpolyPolyDef_28 p K) g u (j + 1)).IsWeightedHomogeneous
      (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) (e + j * eg - (j + 1) * a) := by
  induction j with
  | zero => simpa [absDef_174] using weighted_homog_eq_lem_4 hp a hu
  | succ j ih =>
    have h1 := hg.mul (weighted_homog_eq_lem_4 hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C _ ((2 * j + 1 : ℕ) : K)).mul
      ((weighted_homog_eq_lem_4 hp a hg).mul ih)
    rw [map_natCast] at h2
    refine weighted_homog_prop_of_mvpoly_poly_lem_8 ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem weighted_homog_eq_lem_10 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g polynomial_rings_lt_lem_158 u : wittMvpolyDef_18 K}
    {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) eg)
    (hw : polynomial_rings_lt_lem_158.IsWeightedHomogeneous (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) e) :
    (ideal_eq_lem_276 p (wittMvpolyPolyDef_28 p K) g polynomial_rings_lt_lem_158 u).IsWeightedHomogeneous (fun v => (mvpolyPolyDef_1180 a p v : ℤ))
      (e + 2 * p * eg) := by
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ (weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ ?_)
  · convert (hg.pow (2 * p)).mul hu using 1
    ring
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by grind⟩
    have hk : 2 * (k + 1) ≤ 2 * p + 1 := by grind
    have h := ((((mvpoly_poly_weighted_homog_prop_lem_10 hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C _ (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (weighted_homog_eq_lem_6 hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    simp only [nsmul_eq_mul, Nat.cast_sub hk]
    push_cast
    ring

end ExplicitBounds.Curves
