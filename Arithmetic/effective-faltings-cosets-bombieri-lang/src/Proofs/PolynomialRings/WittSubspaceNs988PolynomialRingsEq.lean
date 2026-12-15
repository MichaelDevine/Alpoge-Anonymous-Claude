module
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs988
open Arithmetic2.V MvPolynomial

variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem _)]
  exact map_one z.φ

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]
  exact map_zero z.φ

theorem artin_galois_mem_lem_22 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (add_mem hx hy), ← map_add]
  rfl

theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (mul_mem hx hy), ← map_mul]
  rfl

theorem sum_mem_lem_4 {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∑ a ∈ s, f a) ∈ z.A ∧ z.val (∑ a ∈ s, f a) = ∑ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simpa using artin_galois_eq_zero_lem_6 z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h1 h2, by rw [artin_galois_mem_lem_22 z h1 h2, h3]⟩

theorem prod_mem_lem_162 {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∏ a ∈ s, f a) ∈ z.A ∧ z.val (∏ a ∈ s, f a) = ∏ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨one_mem _, by simpa using tensor_liouville_eq_zero_lem_2 z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨mul_mem h1 h2, by rw [artin_galois_mem_lem_24 z h1 h2, h3]⟩

theorem polynomial_rings_ne_zero_lem_4 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← tensor_liouville_eq_zero_lem_2 z, ← mul_inv_cancel₀ h0, artin_galois_mem_lem_24 z hx hx', h, zero_mul] : (1 : F) = 0)

theorem polynomial_rings_mem_lem_6 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hxy : x / y ∈ z.A) (hy0 : z.val y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  have h_ne_zero_hyp_98 : y ≠ 0 := fun h => hy0 (by rw [h, artin_galois_eq_zero_lem_6])
  rw [eq_div_iff hy0, ← artin_galois_mem_lem_24 z hxy hy, div_mul_cancel₀ _ h_ne_zero_hyp_98]

variable {k : Type} [Field k] [Algebra k K]

def polynomialRingsDef_1218 (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

theorem polynomial_rings_eq_lem_5552 (hk : ∀ c : k, algebraMap k K c ∈ z.A) (c : k) :
    polynomialRingsDef_1218 z hk c = z.val (algebraMap k K c) := (polynomial_rings_eq_lem_4206 z (hk c)).symm

theorem mvpoly_poly_mem_lem_304 (hk : ∀ c : k, algebraMap k K c ∈ z.A) {σ : Type} (w : σ → K) (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial σ k) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = eval₂ (polynomialRingsDef_1218 z hk) (fun l => z.val (w l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [polynomial_rings_eq_lem_5552] using hk a
  | add p q hp hq =>
    rw [map_add, eval₂_add]
    exact ⟨add_mem hp.1 hq.1, by rw [artin_galois_mem_lem_22 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p l hp =>
    rw [map_mul, eval₂_mul, aeval_X, eval₂_X]
    exact ⟨mul_mem hp.1 (hw l), by rw [artin_galois_mem_lem_24 z hp.1 (hw l), hp.2]⟩

end Corollaries.LogCotangent.WittSubspaceNs988
