import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384

namespace PolynomialRingsNs410

open Matrix MvPolynomial CoreArithmeticNs1168.K
namespace PolynomialRingsNs458

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : PolynomialRingsStruct384 n → k}

def polynomialRingsDef_94 (n : Type) [Fintype n] : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ IsMatrixSumEqPred2
  (fun a b c => by simp only [IsMatrixSumEqPred2, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by simp only [IsMatrixSumEqPred2, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [IsMatrixSumEqPred2, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by simp only [IsMatrixSumEqPred2, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem polynomial_rings_eq_lem_4414 (a b : PolynomialRingsStruct384 n) : IsMatrixSumEqPred2 a b = polynomialRingsDef_94 n a b := rfl

omit [DecidableEq n] in
theorem polynomial_rings_eq_lem_3086 (a b : PolynomialRingsStruct384 n) : polynomialRingsDef_94 n a b = -polynomialRingsDef_94 n b a := by
  simp only [← polynomial_rings_eq_lem_4414, IsMatrixSumEqPred2, dotProduct_comm a.1, dotProduct_comm a.2]; ring

def IsPolynomialRingsIffPred36 (z : (n → ℤ) × (n → ℤ)) : PolynomialRingsStruct384 n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem polynomial_rings_iff_lem_140 {l : PolynomialRingsStruct384 n} : l ∈ MatrixLinearNs2444 n ↔ ∃ z, l = IsPolynomialRingsIffPred36 z := by
  simp only [MatrixLinearNs2444, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem polynomial_rings_eq_lem_6162 {m : ℕ} (hm : m ≠ 0) (b : MatrixLinearNs1568 n m) :
    m • polynomialRingsDef_1072 b = IsPolynomialRingsIffPred36 (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [polynomialRingsDef_1072, IsPolynomialRingsIffPred36] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem polynomial_rings_ne_zero_lem_242 {m : ℕ} (hm : m ≠ 0) (b : MatrixLinearNs1568 n m) : m • polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 n :=
  polynomial_rings_iff_lem_140.2 ⟨_, polynomial_rings_eq_lem_6162 hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem polynomial_rings_exists_lem_588 {a : PolynomialRingsStruct384 n} (h : r • a ∈ MatrixLinearNs2444 n) : r ^ 2 • a ∈ MatrixLinearNs2444 n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem polynomial_rings_mem_lem_600 {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : PolynomialRingsStruct384 n} (h : m • β = IsPolynomialRingsIffPred36 z) :
    ∃ b : MatrixLinearNs1568 n m, β - polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 n ∧ ∀ i, ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), polynomial_rings_iff_lem_140.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [IsPolynomialRingsIffPred36] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [IsPolynomialRingsIffPred36] using congrFun (congrArg Prod.snd h) i)

def T (e : ℚ → k) (θ : PolynomialRingsStruct384 n → k) (A β : PolynomialRingsStruct384 n) : k := e (IsMatrixSumEqPred2 β A) * θ (A + β)

variable (h : PolynomialRingsNs1700 r e θ)
include h

theorem supp_coeff_eq_zero_of_mvpoly_poly_lem : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem convex_measure_ne_zero_lem_100 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, supp_coeff_eq_zero_of_mvpoly_poly_lem h]))

theorem abs_sum_prod_mem_lem_24 {J : Type} (s : Finset J) (f : J → ℚ) : ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supp_coeff_eq_zero_of_mvpoly_poly_lem h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem polynomial_rings_eq_lem_2226 (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [supp_coeff_eq_zero_of_mvpoly_poly_lem h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by push_cast; ring] at this
    rw [← this, ih]

theorem polynomial_rings_eq_lem_4930 (A β : PolynomialRingsStruct384 n) : T e θ (-A) (-β) = T e θ A β := by
  rw [T, T, ← neg_add, h.even, polynomial_rings_eq_lem_4414, polynomial_rings_eq_lem_4414]
  simp

theorem core_arithmetic_eq_lem_32 (β : PolynomialRingsStruct384 n) : T e θ 0 β = θ β := by
  rw [T, polynomial_rings_eq_lem_4414, map_zero, supp_coeff_eq_zero_of_mvpoly_poly_lem h, zero_add, one_mul]

theorem polynomial_rings_exists_lem_826 {β β' : PolynomialRingsStruct384 n} (hl : β - β' ∈ MatrixLinearNs2444 n) :
    ∃ u, u ≠ 0 ∧ ∀ A, T e θ A β = u * T e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + IsMatrixSumEqPred2 β' l), convex_measure_ne_zero_lem_100 h _, fun A => ?_⟩
  rw [T, T, ← add_assoc, h.convex_measure_exists_lem_240 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [polynomial_rings_eq_lem_4414, map_add, LinearMap.add_apply, polynomial_rings_eq_lem_3086 l A]
  congr 2
  ring

theorem core_arithmetic_prop_of_sum_lem_62 (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J] (matrix_eq_zero_lem_168 : Fintype.card J = 2 * r)
    (β : J → PolynomialRingsStruct384 n) (h₁ : ∀ j, r ^ 2 • β j ∈ MatrixLinearNs2444 n) (h₂ : r • ∑ j, β j ∈ MatrixLinearNs2444 n) :
    ∃ (κ : MatrixLinearNs1568 n r → k) (ι : MatrixLinearNs1568 n r → J → MatrixLinearNs1568 n (r ^ 2)), ∀ (A : J → PolynomialRingsStruct384 n) (B : PolynomialRingsStruct384 n),
      ∑ j, A j = r • B → ∏ j, T e θ (A j) (β j) = ∑ b, κ b * ∏ j, T e θ (A j - B) (polynomialRingsDef_1072 (ι b j)) := by
  have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.norm_sum_exists_of_card_lem
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ abelianHeightsDef_526]⟩
  have : ∀ (b : MatrixLinearNs1568 n r) j, ∃ i : MatrixLinearNs1568 n (r ^ 2), ∃ u, ∀ A,
      T e θ A (β j - δ + polynomialRingsDef_1072 b) = u * T e θ A (polynomialRingsDef_1072 i) := fun b j => by
    obtain ⟨z, hz⟩ := polynomial_rings_iff_lem_140.1 (show r ^ 2 • (β j - δ + polynomialRingsDef_1072 b) ∈ MatrixLinearNs2444 n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by rwa [sq, mul_smul, ← hδ])) (polynomial_rings_exists_lem_588 (polynomial_rings_ne_zero_lem_242 hr b)))
    obtain ⟨i, h1, -⟩ := polynomial_rings_mem_lem_600 (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := polynomial_rings_exists_lem_826 h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq matrix_eq_zero_lem_168).symm
  have s1 : ∀ (A : J → PolynomialRingsStruct384 n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, matrix_eq_zero_lem_168]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j => θ (A j - B + (β j - δ) + polynomialRingsDef_1072 (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ abelianHeightsDef_526]
    abel
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib, abs_sum_prod_mem_lem_24 h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have matrix_linear_eq_lem_9940 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [T, Finset.prod_mul_distrib, abs_sum_prod_mem_lem_24 h, ← add_assoc] at matrix_linear_eq_lem_9940
  simp only [← add_assoc, add_sub_assoc'] at matrix_linear_eq_lem_9940 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← matrix_linear_eq_lem_9940]
  have matrix_linear_eq_lem_662 : ∑ j, IsMatrixSumEqPred2 (β j) (A j) + (c b + IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (-(r • (B + δ)))) =
      c b - IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (r • δ) + ∑ j, IsMatrixSumEqPred2 (β j - δ + polynomialRingsDef_1072 b) (A j - B) := by
    simp only [polynomial_rings_eq_lem_4414, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, matrix_eq_zero_lem_168]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, matrix_linear_eq_lem_662, h.add]
  ring

end PolynomialRingsNs458

open PolynomialRingsNs458
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : PolynomialRingsStruct384 (Fin 2) → k}
end PolynomialRingsNs410
