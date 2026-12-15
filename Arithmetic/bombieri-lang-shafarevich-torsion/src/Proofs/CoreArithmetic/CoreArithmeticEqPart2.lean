import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal
import Proofs.CoreArithmetic.Count2

open Arithmetic2.Hyperbolic in
theorem SmoothHypersurfaces.core_arithmetic_eq_lem_6120 : IsMvpolyPolyLinIndepEventuallyPred2 → MvpolyPolyLinIndepStruct2 → SmoothHypersurfaces.WittSubspaceNs60 → SmoothHypersurfaces.Below := by
  intro ms sc mvpoly_poly_tot_deg_exists_lem_18 k E _ _ _ _ p Y ξ t Δ Z X w B p0 b c x0 x tensorPower l
  have : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0.ne'
  obtain ⟨a, h⟩ := (sc k E _ Y ξ p0 b).2
  obtain ⟨τ, u, e, v⟩ := ms _ _ 1 1 Z (fun b => mvpolyPolyMvpolyDef_172 (X b)) w 1 B p0 zero_le_one (by rw [pow_one, c.1]; exact (congrArg mvpolyPolyMvpolyDef_172 x0).trans (Polynomial.map_C _)) tensorPower
    (fun q m => by rw [Nat.cast_one, one_mul, one_mul]; exact l q m) (2 * 3 ^ p * a + 1 : ℕ)
  obtain ⟨m, ⟨r, S, n, i, d⟩, j, y, f, g, z⟩ := (v.and (SmoothHypersurfaces.CoreArithmeticNs3344.count_2 a p e u)).exists
  rw [f, g] at d
  obtain ⟨s, q, o⟩ := mvpoly_poly_tot_deg_exists_lem_18 k E _ _ _ _ r Y.x ξ t Δ Z X S c x i d
  exact ⟨j, by_contra fun w => (z r (h (j + 1) j y r s (fun t m => by_contra fun n => w ⟨t, n, m⟩) q o)).not_ge n⟩
