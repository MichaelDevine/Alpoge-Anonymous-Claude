module
public import Proofs.WittSubspace.WittSubspaceNs418WittSubspaceLe
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs1082
open NumberField MvPolynomial Arithmetic2.V

section Point
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  simp [CoreArithmeticNs62.val, ha]

theorem artin_galois_mem_lem_22 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.add_mem ha hb), polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, ← map_add]
  rfl

theorem artin_galois_mem_lem_24 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hb), polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, ← map_mul]
  rfl

theorem artin_galois_mem_lem_14 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.sub_mem ha hb), polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, ← map_sub]
  rfl

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem, ← map_one z.φ]
  rfl

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem, ← map_zero z.φ]
  rfl

variable {k : Type} [Field k] [Algebra k K] {r : ℕ}

def polynomialRingsDef_1218 (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

variable {z} (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A)
include hk hy

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (p : MvPolynomial (Fin (r + 1)) k) : aeval y p ∈ z.A := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact z.A.add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact z.A.mul_mem hp (hy l)

theorem mvpoly_poly_mem_lem_304 (p : MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y p) = eval₂ (polynomialRingsDef_1218 z hk) (fun l => z.val (y l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eval₂_C, polynomial_rings_eq_lem_4206 z (hk a)]
    rfl
  | add p q hp hq =>
    rw [map_add, artin_galois_mem_lem_22 z (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy p) (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy q), hp, hq, eval₂_add]
  | mul_X p l hp =>
    rw [map_mul, aeval_X, artin_galois_mem_lem_24 z (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy p) (hy l), hp, eval₂_mul, eval₂_X]

theorem witt_subspace_le_of_mvpoly_poly_lem_68 [NumberField F] (w : FinitePlace F) (R : ℕ) (p : MvPolynomial (Fin (r + 1)) k)
    (hp : ∀ m, w ((R : F) * polynomialRingsDef_1218 z hk (p.coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (z.val (aeval y p)) ≤ 1 := by
  letI : Algebra k F := (polynomialRingsDef_1218 z hk).toAlgebra
  have h := WittSubspaceNs418.witt_subspace_le_of_mvpoly_poly_lem_56 w (R : F) p (fun l => z.val (y l)) hp hw
  rw [mvpoly_poly_mem_lem_304 hk hy, ← map_mul]
  exact h

theorem sum_eq_of_mvpoly_poly_lem_10 {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y (∑ i, a i * τ i)) = ∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i)) := by
  rw [mvpoly_poly_mem_lem_304 hk hy, eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, mvpoly_poly_mem_lem_304 hk hy, mvpoly_poly_mem_lem_304 hk hy]

end Point

theorem mvpoly_poly_sum_eq_lem_2 {k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ} {y : Fin (r + 1) → K}
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {p : MvPolynomial (Fin (r + 1)) k}
    (hp : p ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval y : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) :
    ∃ a : ι' → MvPolynomial (Fin (r + 1)) k, aeval y p = aeval y (∑ i, a i * τ i) := by
  obtain ⟨q, hq, κ, hκ, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hq
  exact ⟨a, by rw [map_add, RingHom.mem_ker.1 hκ, add_zero]⟩


end Corollaries.LogCotangent.WittSubspaceNs1082
