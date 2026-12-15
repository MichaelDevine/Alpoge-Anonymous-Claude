import Proofs.ArtinGalois.ArtinGaloisNs2942DiscrMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2942
open Polynomial Module Algebra IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem artin_galois_eq_lem_3922 (x y : L) (G : K[X][Y]) :
    aevalAeval x y G = (G.map (aeval x).toRingHom).eval y := by
  induction G using Polynomial.induction_on with
  | C a => simp [aevalAeval]
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n a _ => simp [aevalAeval]

theorem matrix_linear_eq_lem_226 (c : ComplexAnalyticNs64 K L m) (G : K[X][Y]) : c.val G = (G.map (aeval c.φ).toRingHom).eval c.z :=
  artin_galois_eq_lem_3922 _ _ _

theorem poly_coeff_mem_lem_6 (c : ComplexAnalyticNs64 K L m) (q : K[X]) : c.val (Polynomial.C q) = aeval c.φ q := by
  simp [matrix_linear_eq_lem_226]

theorem artin_galois_mem_of_mvpoly_poly_lem_112 {R : Subring K} {s : Set L} {φ : L} (hφ : φ ∈ s) {p : K[X]}
    (hp : ∀ n, p.coeff n ∈ R) : aeval φ p ∈ gen R s := by
  rw [aeval_eq_sum_range]
  exact Subring.sum_mem _ fun n _ => by
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ (core_arithmetic_iff_lem_466 (hp n)) (Subring.pow_mem _ (witt_subspace_mem_lem_370 hφ) _)

theorem artin_galois_mem_lem_720 {R : Subring K} (c : ComplexAnalyticNs64 K L m) {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) :
    c.val p ∈ c.ring R := by
  rw [matrix_linear_eq_lem_226, eval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ (witt_subspace_mem_lem_370 (by simp)) _)
  rw [coeff_map]
  exact artin_galois_mem_of_mvpoly_poly_lem_112 (by simp) (hp i)

variable [CharZero K]

theorem artin_galois_mem_of_discr_lem {f : L} (B : PowerBasis K⟮f⟯ L) [FiniteDimensional K⟮f⟯ L] (R : Subring K)
    (c : ComplexAnalyticNs64 K L m) (hφ : c.φ = f) (hz : c.z = B.gen)
    (hD : ((discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R)
    (hM : ∀ i j : Fin B.dim, ((trace K⟮f⟯ L (B.gen ^ (i : ℕ) * B.gen ^ (j : ℕ)) : K⟮f⟯) : L) ∈ gen R {f})
    {y : L} (hy : ∀ i : Fin B.dim, ((trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) :
    y ∈ c.ring R := by
  have h1 := discr_mem_lem B (gen R {f}) hM hy
  have h2 : Subring.closure ((gen R {f} : Set L) ∪ {B.gen}) ≤ c.ring R := by
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · exact matrix_linear_eq_lem_1564 le_rfl (by simp [hφ]) hx
    · rw [Set.mem_singleton_iff] at hx
      exact witt_subspace_mem_lem_370 (by simp [hz, hx])
  have h0 : ((discr K⟮f⟯ B.basis : K⟮f⟯) : L) ≠ 0 := by
    simpa using discr_not_zero_of_basis K⟮f⟯ B.basis
  have := Subring.mul_mem _ hD (h2 h1)
  rwa [← mul_assoc, inv_mul_cancel₀ h0, one_mul] at this

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2942
