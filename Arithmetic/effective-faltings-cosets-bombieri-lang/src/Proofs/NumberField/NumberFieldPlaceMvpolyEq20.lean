module
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe51
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6073
open NumberField MvPolynomial aux_sym_5167.V

section Point
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

theorem aux_sym_6400 {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  simp [AuxStruct13.val, ha]

theorem aux_lem_530 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [aux_sym_6400 z (z.A.add_mem ha hb), aux_sym_6400 z ha, aux_sym_6400 z hb, ← map_add]
  rfl

theorem aux_lem_585 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [aux_sym_6400 z (z.A.mul_mem ha hb), aux_sym_6400 z ha, aux_sym_6400 z hb, ← map_mul]
  rfl

theorem aux_lem_432 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [aux_sym_6400 z (z.A.sub_mem ha hb), aux_sym_6400 z ha, aux_sym_6400 z hb, ← map_sub]
  rfl

theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem, ← map_one z.φ]
  rfl

theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem, ← map_zero z.φ]
  rfl

variable {k : Type} [Field k] [Algebra k K] {r : ℕ}

def aux_sym_10811 (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

variable {z} (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A)
include hk hy

theorem aux_sym_8037 (p : MvPolynomial (Fin (r + 1)) k) : aeval y p ∈ z.A := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact z.A.add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact z.A.mul_mem hp (hy l)

theorem aux_sym_10227 (p : MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y p) = eval₂ (aux_sym_10811 z hk) (fun l => z.val (y l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eval₂_C, aux_sym_6400 z (hk a)]
    rfl
  | add p q hp hq =>
    rw [map_add, aux_lem_530 z (aux_sym_8037 hk hy p) (aux_sym_8037 hk hy q), hp, hq, eval₂_add]
  | mul_X p l hp =>
    rw [map_mul, aeval_X, aux_lem_585 z (aux_sym_8037 hk hy p) (hy l), hp, eval₂_mul, eval₂_X]

theorem aeval_le_of_number_field_place_lem [NumberField F] (w : FinitePlace F) (R : ℕ) (p : MvPolynomial (Fin (r + 1)) k)
    (hp : ∀ m, w ((R : F) * aux_sym_10811 z hk (p.coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (z.val (aeval y p)) ≤ 1 := by
  letI : Algebra k F := (aux_sym_10811 z hk).toAlgebra
  have h := AuxNs2516.aeval_le_of_place_mvpoly_lem_3 w (R : F) p (fun l => z.val (y l)) hp hw
  rw [aux_sym_10227 hk hy, ← map_mul]
  exact h

theorem aeval_sum_eq_of_mvpoly_lem_3 {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y (∑ i, a i * τ i)) = ∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i)) := by
  rw [aux_sym_10227 hk hy, eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, aux_sym_10227 hk hy, aux_sym_10227 hk hy]

end Point

theorem mvpoly_aeval_eq_of_ideal_lem {k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ} {y : Fin (r + 1) → K}
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {p : MvPolynomial (Fin (r + 1)) k}
    (hp : p ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval y : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) :
    ∃ a : ι' → MvPolynomial (Fin (r + 1)) k, aeval y p = aeval y (∑ i, a i * τ i) := by
  obtain ⟨q, hq, κ, hκ, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hq
  exact ⟨a, by rw [map_add, RingHom.mem_ker.1 hκ, add_zero]⟩


end AuxNs3019.AuxNs3294.AuxNs6073
