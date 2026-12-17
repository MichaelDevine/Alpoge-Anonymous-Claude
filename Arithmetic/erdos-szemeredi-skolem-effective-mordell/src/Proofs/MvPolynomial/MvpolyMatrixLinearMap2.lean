import Proofs.MvPolynomial.MvpolyMatrixCard

namespace aux_sym_1701

open Matrix MvPolynomial AuxNs2092.K
namespace MvpolyMatrixNs4

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : aux_sym_9092 n → k}

def aux_sym_829 (n : Type) [Fintype n] : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ aux_sym_4960
  (fun a b c => by simp only [aux_sym_4960, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by simp only [aux_sym_4960, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [aux_sym_4960, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by simp only [aux_sym_4960, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_9959 (a b : aux_sym_9092 n) : aux_sym_4960 a b = aux_sym_829 n a b := rfl

omit [DecidableEq n] in
theorem aux_eq_lem_6906 (a b : aux_sym_9092 n) : aux_sym_829 n a b = -aux_sym_829 n b a := by
  simp only [← aux_eq_lem_9959, aux_sym_4960, dotProduct_comm a.1, dotProduct_comm a.2]; ring

def aux_sym_7502 (z : (n → ℤ) × (n → ℤ)) : aux_sym_9092 n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem aux_iff_lem_550 {l : aux_sym_9092 n} : l ∈ AuxStruct291 n ↔ ∃ z, l = aux_sym_7502 z := by
  simp only [AuxStruct291, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_13742 {m : ℕ} (hm : m ≠ 0) (b : aux_sym_6119 n m) :
    m • aux_sym_9366 b = aux_sym_7502 (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [aux_sym_9366, aux_sym_7502] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem aux_mem_lem_1292 {m : ℕ} (hm : m ≠ 0) (b : aux_sym_6119 n m) : m • aux_sym_9366 b ∈ AuxStruct291 n :=
  aux_iff_lem_550.2 ⟨_, aux_eq_lem_13742 hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem aux_lem_23187 {a : aux_sym_9092 n} (h : r • a ∈ AuxStruct291 n) : r ^ 2 • a ∈ AuxStruct291 n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem aux_lem_30983 {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : aux_sym_9092 n} (h : m • β = aux_sym_7502 z) :
    ∃ b : aux_sym_6119 n m, β - aux_sym_9366 b ∈ AuxStruct291 n ∧ ∀ i, ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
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
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), aux_iff_lem_550.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [aux_sym_7502] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [aux_sym_7502] using congrFun (congrArg Prod.snd h) i)

def T (e : ℚ → k) (θ : aux_sym_9092 n → k) (A β : aux_sym_9092 n) : k := e (aux_sym_4960 β A) * θ (A + β)

variable (h : AuxNs5024 r e θ)
include h

theorem aux_sym_3256 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem aux_ne_zero_lem_626 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, aux_sym_3256 h]))

theorem aux_sym_9832 {J : Type} (s : Finset J) (f : J → ℚ) : ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_3256 h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem aux_eq_lem_5100 (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [aux_sym_3256 h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by push_cast; ring] at this
    rw [← this, ih]

theorem aux_eq_lem_11060 (A β : aux_sym_9092 n) : T e θ (-A) (-β) = T e θ A β := by
  rw [T, T, ← neg_add, h.even, aux_eq_lem_9959, aux_eq_lem_9959]
  simp

theorem aux_lem_70 (β : aux_sym_9092 n) : T e θ 0 β = θ β := by
  rw [T, aux_eq_lem_9959, map_zero, aux_sym_3256 h, zero_add, one_mul]

theorem aux_ne_zero_lem_1144 {β β' : aux_sym_9092 n} (hl : β - β' ∈ AuxStruct291 n) :
    ∃ u, u ≠ 0 ∧ ∀ A, T e θ A β = u * T e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + aux_sym_4960 β' l), aux_ne_zero_lem_626 h _, fun A => ?_⟩
  rw [T, T, ← add_assoc, h.aux_sym_5201 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [aux_eq_lem_9959, map_add, LinearMap.add_apply, aux_eq_lem_6906 l A]
  congr 2
  ring

theorem aux_sym_4782 (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J] (aux_sym_5952 : Fintype.card J = 2 * r)
    (β : J → aux_sym_9092 n) (h₁ : ∀ j, r ^ 2 • β j ∈ AuxStruct291 n) (h₂ : r • ∑ j, β j ∈ AuxStruct291 n) :
    ∃ (κ : aux_sym_6119 n r → k) (ι : aux_sym_6119 n r → J → aux_sym_6119 n (r ^ 2)), ∀ (A : J → aux_sym_9092 n) (B : aux_sym_9092 n),
      ∑ j, A j = r • B → ∏ j, T e θ (A j) (β j) = ∑ b, κ b * ∏ j, T e θ (A j - B) (aux_sym_9366 (ι b j)) := by
  have aux_sym_6612 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.aux_sym_9317
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ aux_sym_6612]⟩
  have : ∀ (b : aux_sym_6119 n r) j, ∃ i : aux_sym_6119 n (r ^ 2), ∃ u, ∀ A,
      T e θ A (β j - δ + aux_sym_9366 b) = u * T e θ A (aux_sym_9366 i) := fun b j => by
    obtain ⟨z, hz⟩ := aux_iff_lem_550.1 (show r ^ 2 • (β j - δ + aux_sym_9366 b) ∈ AuxStruct291 n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by rwa [sq, mul_smul, ← hδ])) (aux_lem_23187 (aux_mem_lem_1292 hr b)))
    obtain ⟨i, h1, -⟩ := aux_lem_30983 (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := aux_ne_zero_lem_1144 h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - aux_sym_4960 (aux_sym_9366 b) (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq aux_sym_5952).symm
  have s1 : ∀ (A : J → aux_sym_9092 n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, aux_sym_5952]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j => θ (A j - B + (β j - δ) + aux_sym_9366 (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ aux_sym_6612]
    abel
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib, aux_sym_9832 h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have aux_sym_7858 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [T, Finset.prod_mul_distrib, aux_sym_9832 h, ← add_assoc] at aux_sym_7858
  simp only [← add_assoc, add_sub_assoc'] at aux_sym_7858 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← aux_sym_7858]
  have aux_sym_755 : ∑ j, aux_sym_4960 (β j) (A j) + (c b + aux_sym_4960 (aux_sym_9366 b) (-(r • (B + δ)))) =
      c b - aux_sym_4960 (aux_sym_9366 b) (r • δ) + ∑ j, aux_sym_4960 (β j - δ + aux_sym_9366 b) (A j - B) := by
    simp only [aux_eq_lem_9959, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, aux_sym_5952]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, aux_sym_755, h.add]
  ring

end MvpolyMatrixNs4

open MvpolyMatrixNs4
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : aux_sym_9092 (Fin 2) → k}
end aux_sym_1701
