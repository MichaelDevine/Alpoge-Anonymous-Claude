import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.PolynomialRings.MatrixLinearNs352MvpolyPolyIff
import Proofs.PolynomialRings.PolynomialRingsNs120MatrixLinearDvd

set_option autoImplicit false
namespace ProjectiveVarieties.D
open MvPolynomial
theorem polynomial_rings_eq_lem_4620 : CoreArithmeticStruct100 → IsPrimeExistsPred → IsArtinGaloisExistsPred188 := by
  intro o matrix_linear_le_lem_368 N n d a b K _ _ O I m matrix_linear_le_lem_2338 R _ _ x artin_galois_prop_of_ideal_lem_22
  obtain ⟨-, p0, prop_fld_2348, e, cn⟩ := matrix_linear_le_lem_368 N n d a b K O I m matrix_linear_le_lem_2338
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ : ∃ ev : CombinatoricsGraphNs8 N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f :=
    ⟨(aeval x : CombinatoricsGraphNs8 N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have zmodDef_180 : ∀ i, ev (X i) = x i := fun i => by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, map_X, aeval_X]
  have polynomialRingsDef_244 : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, map_C, aeval_C]
    rfl
  have h0 : ∀ (f : CombinatoricsGraphNs8 N O) k, f.IsHomogeneous k → ev f = 0 → f ∈ mvpolyPolyDef_276 (I.comap (map O.subtype)) := fun f k h z =>
    (o.sat N _ _).1 (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ((artin_galois_prop_of_ideal_lem_22.1 _ k (h.map _)).2 ((matrix_linear_eq_of_mvpoly_poly_lem_12 f).trans z))))
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n O _).2 matrix_linear_le_lem_2338).2.2 inferInstance)⟩
  have x0 : ev (X l) ^ e ≠ 0 := pow_ne_zero e (mt (h0 _ 1 (isHomogeneous_X _ l)) (prop_fld_2348 l))
  obtain ⟨V, v1, v2, v3⟩ := PolynomialRingsNs120.matrix_linear_dvd_of_ideal_prime_lem ev polynomialRingsDef_244 p0 h0 (fun c h => Ideal.mem_comap.2 (by
      rw [map_C, (IsLocalRing.residue_eq_zero_iff c).2 h, C_0]
      exact zero_mem _)) (B.MatrixLinearNs352.mvpoly_poly_iff_of_prime_lem ev p0 h0) x0 (e := e) (fun f k h z => by
      have q := ((isHomogeneous_X_pow l e).mul h).map O.subtype
      obtain ⟨c, f₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := cn _ _ (Nat.le_add_right e k) q fun t => mul_ne_zero x0 z (by
        rw [← map_pow, ← map_mul, ← matrix_linear_eq_of_mvpoly_poly_lem_12]
        exact (artin_galois_prop_of_ideal_lem_22.1 _ _ q).1 t)
      have := (artin_galois_prop_of_ideal_lem_22.1 _ _ (q.sub ((mvpoly_poly_eq_lem_1986.map _).C_mul c))).1 polynomial_rings_eq_lem_3516
      rw [map_sub, matrix_linear_eq_of_mvpoly_poly_lem_12, map_mul ev, map_pow, map_mul, aeval_C, matrix_linear_eq_of_mvpoly_poly_lem_12, sub_eq_zero] at this
      exact ⟨c, f₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, this⟩) (B.MatrixLinearNs352.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [polynomialRingsDef_244, polynomialRingsDef_244]; exact map_div₀ _ _ _⟩) (by simp only [zmodDef_180]; exact artin_galois_prop_of_ideal_lem_22.2))
  refine ⟨V, v1, fun f k i h => ?_, by simp only [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact v3⟩
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← zmodDef_180, ← map_pow]
  exact v2 f _ k h (isHomogeneous_X_pow i k) fun c => prop_fld_2348 i (p0.mem_of_pow_mem k c)
end ProjectiveVarieties.D
