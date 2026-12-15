import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.MatrixLinearNs352MvpolyPolyIff

set_option autoImplicit false
namespace ProjectiveVarieties.B
open MvPolynomial
theorem polynomial_rings_eq_lem_5898 : PolynomialRingsStruct298 → ArtinGaloisNs2006 := by
  intro o N n d K R _ _ _ _ O π I x val_iff_lem_160 ir m matrix_linear_le_lem_2338 artin_galois_prop_of_ideal_lem_22
  obtain ⟨-, -, p0, ord⟩ := o.order N n d 0 0 K O I val_iff_lem_160 m matrix_linear_le_lem_2338 π ir
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ : ∃ ev : CombinatoricsGraphNs8 N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f := ⟨(aeval x : CombinatoricsGraphNs8 N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have zmodDef_180 : ∀ i, ev (X i) = x i := fun i => by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, map_X, aeval_X]
  have polynomialRingsDef_244 : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, map_C, aeval_C]
    rfl
  have matrix_eq_zero_lem_168 : ∀ f k, f.IsHomogeneous k → (f ∈ I.comap (map O.subtype) ↔ ev f = 0) := fun f k h => matrix_linear_eq_of_mvpoly_poly_lem_12 f ▸ artin_galois_prop_of_ideal_lem_22.1 _ k (h.map _)
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n O _).2 matrix_linear_le_lem_2338).2.2 inferInstance)⟩
  obtain ⟨V, v1, v2, v3, matrix_linear_le_lem_1238⟩ := MatrixLinearNs352.matrix_linear_dvd_of_ideal_prime_lem ev p0 (fun f k h z => (o.sat N O _).1 (Ideal.mem_sup_left ((matrix_eq_zero_lem_168 f k h).2 z))) (polynomialRingsDef_244 π)
    ((map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z)) ((o.sat N O _).1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) (ord l).1 (fun f k h z => by
      obtain ⟨a, e, f₀, b, c, q⟩ := (ord l).2 f k (mt (matrix_eq_zero_lem_168 f k h).1 z) h
      have := (matrix_eq_zero_lem_168 _ (e + k) (((isHomogeneous_X_pow l e).mul h).sub (map_pow (C : O →+* CombinatoricsGraphNs8 N O) π a ▸ b.C_mul _))).1 q
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, polynomialRingsDef_244, sub_eq_zero] at this
      exact ⟨a, e, f₀, b, c, this⟩) (MatrixLinearNs352.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [polynomialRingsDef_244, polynomialRingsDef_244]; exact map_div₀ _ _ _⟩) (by simp only [zmodDef_180]; exact artin_galois_prop_of_ideal_lem_22.2))
  refine ⟨V, v1, v2, fun f k i h => ?_, by simp only [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact matrix_linear_le_lem_1238⟩
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← zmodDef_180, ← map_pow]
  exact v3 f _ k h (isHomogeneous_X_pow i k) fun c => (ord i).1 (p0.mem_of_pow_mem k c)
end ProjectiveVarieties.B
