module
public import Proofs.CoreArithmetic.CurveReductionDerivEq402

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S]

private theorem coeff_sum_mem_lem_16 {ι : Type} (s : Finset ι) (e : ι → ℕ × ℕ) (A : ι → R) (i j : ℕ) :
    ((∑ q ∈ s, monomial (e q).2 (monomial (e q).1 (A q)) : R[X][Y]).coeff j).coeff i =
      ∑ q ∈ s, if e q = (i, j) then A q else 0 := by
  rw [finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_monomial]
  by_cases h2 : (e q).2 = j
  · rw [ite_eq_left h2, coeff_monomial]
    by_cases h1 : (e q).1 = i
    · rw [ite_eq_left h1, ite_eq_left (Prod.ext h1 h2)]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (by rw [h])]
  · rw [ite_eq_right h2, coeff_zero, ite_eq_right fun h => h2 (by rw [h])]

private def IsCoeffLePred22 {d i j : ℕ} (h : i + j ≤ d) : CoreArithmeticStruct2 d :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

private theorem core_arithmetic_le_of_coeff_lem_2 {d : ℕ} (A : CoreArithmeticStruct2 d → R) (i j : ℕ) :
    ((polynomial_rings_eq_lem_4146 A).coeff j).coeff i = if h : i + j ≤ d then A (IsCoeffLePred22 h) else 0 := by
  have := coeff_sum_mem_lem_16 Finset.univ (fun q : CoreArithmeticStruct2 d => (q.1.1.val, q.1.2.val)) A i j
  rw [polynomial_rings_eq_lem_4146, this]
  split_ifs with h
  · rw [Finset.sum_eq_single (IsCoeffLePred22 h)]
    · simp [IsCoeffLePred22]
    · intro q _ hq
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact hq (Subtype.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))
    · simp
  · refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro he
    simp only [Prod.mk.injEq] at he
    exact h (he.1 ▸ he.2 ▸ q.2)

theorem coeff_eq_zero_lem_280 {d : ℕ} (A : CoreArithmeticStruct2 d → R) : coeffDef_94 d (polynomial_rings_eq_lem_4146 A) = A := by
  funext q
  rw [coeffDef_94, core_arithmetic_le_of_coeff_lem_2, dite_eq_left q.2]
  rfl

theorem coeff_eq_zero_lem_104 {d : ℕ} (A : CoreArithmeticStruct2 d → R) {i j : ℕ} (h : d < i + j) :
    ((polynomial_rings_eq_lem_4146 A).coeff j).coeff i = 0 := by
  rw [core_arithmetic_le_of_coeff_lem_2, dite_eq_right (by omega)]

theorem core_arithmetic_eq_of_coeff_lem_8 {d : ℕ} {u : R[X][Y]} (hu : ∀ i j : ℕ, (u.coeff j).coeff i ≠ 0 → i + j ≤ d) :
    polynomial_rings_eq_lem_4146 (coeffDef_94 d u) = u := by
  ext j i
  rw [core_arithmetic_le_of_coeff_lem_2]
  split_ifs with h
  · rfl
  · by_contra coeff_ne_zero_of_val_lem
    exact h (hu i j (Ne.symm coeff_ne_zero_of_val_lem))

theorem core_arithmetic_eq_lem_3072 (f : R →+* S) {d : ℕ} (A : CoreArithmeticStruct2 d → R) :
    polynomial_rings_eq_lem_4146 (fun q => f (A q)) = (polynomial_rings_eq_lem_4146 A).map (mapRingHom f) := by
  simp only [polynomial_rings_eq_lem_4146, Polynomial.map_sum, Polynomial.map_monomial, coe_mapRingHom]

theorem core_arithmetic_prop_of_sum_lem_10 {d : ℕ} (A : CoreArithmeticStruct2 d → R) :
    polynomial_rings_eq_lem_4146 A = ∑ q : CoreArithmeticStruct2 d, A q • (monomial q.1.2.val (monomial q.1.1.val 1) : R[X][Y]) := by
  simp only [polynomial_rings_eq_lem_4146, smul_monomial, smul_eq_mul, mul_one]

theorem core_arithmetic_eq_lem_20630 (f : R →+* S) (d : ℕ) (u : R[X][Y]) (q : CoreArithmeticStruct2 d) :
    coeffDef_94 d (u.map (mapRingHom f)) q = f (coeffDef_94 d u q) := by
  simp only [coeffDef_94, coeff_map, coe_mapRingHom]

private theorem deg_lt_lem_6 {n : ℕ} (A : CoreArithmeticStruct2 n → R) :
    (polynomial_rings_eq_lem_4146 fun q => if q.1.2.val < n then A q else 0).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  ext i
  rw [core_arithmetic_le_of_coeff_lem_2, coeff_zero]
  split_ifs with h h'
  · exact absurd h' (by simp [IsCoeffLePred22]; omega)
  · rfl
  · rfl

theorem deg_nat_deg_eq_lem_24 {n : ℕ} (A : CoreArithmeticStruct2 n → R) : (polynomial_rings_eq_lem_2550 A).Monic := by
  nontriviality R
  refine (monic_X_pow n).add_of_left ?_
  rw [degree_X_pow]
  exact deg_lt_lem_6 A

theorem nat_deg_eq_lem_92 [Nontrivial R] {n : ℕ} (A : CoreArithmeticStruct2 n → R) :
    (polynomial_rings_eq_lem_2550 A).natDegree = n := by
  rw [polynomial_rings_eq_lem_2550, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact deg_lt_lem_6 A

theorem coeff_eq_zero_lem_88 {n : ℕ} (A : CoreArithmeticStruct2 n → R) {i j : ℕ} (h : n < i + j) :
    ((polynomial_rings_eq_lem_2550 A).coeff j).coeff i = 0 := by
  rw [polynomial_rings_eq_lem_2550, coeff_add, coeff_add, coeff_eq_zero_lem_104 _ h, add_zero, coeff_X_pow]
  split_ifs with hj
  · rw [coeff_one, ite_eq_right (by omega)]
  · rw [coeff_zero]

theorem core_arithmetic_eq_lem_412 (f : R →+* S) {n : ℕ} (A : CoreArithmeticStruct2 n → R) :
    polynomial_rings_eq_lem_2550 (fun q => f (A q)) = (polynomial_rings_eq_lem_2550 A).map (mapRingHom f) := by
  rw [polynomial_rings_eq_lem_2550, polynomial_rings_eq_lem_2550, Polynomial.map_add, Polynomial.map_pow, map_X, ← core_arithmetic_eq_lem_3072]
  congr 2
  funext q
  split_ifs <;> simp

theorem core_arithmetic_eq_of_coeff_lem_16 {n : ℕ} {G : R[X][Y]} (hm : G.coeff n = 1)
    (hG : ∀ i j : ℕ, (G.coeff j).coeff i ≠ 0 → i + j ≤ n) : polynomial_rings_eq_lem_2550 (coeffDef_94 n G) = G := by
  ext j i
  rw [polynomial_rings_eq_lem_2550, coeff_add, coeff_add, core_arithmetic_le_of_coeff_lem_2, coeff_X_pow]
  by_cases hj : j = n
  · subst hj
    rw [ite_eq_left rfl, hm]
    split_ifs with h h'
    · exact absurd h' (by simp [IsCoeffLePred22])
    all_goals rw [add_zero]
  · rw [ite_eq_right hj, coeff_zero, zero_add]
    split_ifs with h h'
    · rfl
    · exact absurd (by simp only [IsCoeffLePred22]; omega) h'
    · by_contra coeff_ne_zero_of_val_lem
      exact h (hG i j (Ne.symm coeff_ne_zero_of_val_lem))

theorem CoreArithmeticNs2890.map {α : Type} [DecidableEq α] {d : ℕ} {L : α → CoreArithmeticStruct2 d → R} {v : α → R[X][Y]}
    (h : CoreArithmeticNs2890 L v) (f : R →+* S) : CoreArithmeticNs2890 (fun a q => f (L a q)) fun a => (v a).map (mapRingHom f) := by
  intro a b
  simp only [core_arithmetic_eq_lem_20630, ← map_mul, ← map_sum, h a b]
  split_ifs <;> simp

private theorem sum_eq_lem_898 {α : Type} [Fintype α] {d : ℕ} (c : α → R) (v : α → R[X][Y])
    (q : CoreArithmeticStruct2 d) : coeffDef_94 d (∑ a, c a • v a) q = ∑ a, c a * coeffDef_94 d (v a) q := by
  simp only [coeffDef_94, finsetSum_coeff, coeff_smul, smul_eq_mul]

theorem CoreArithmeticNs2890.polynomial_rings_eq_zero_lem_8 {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → CoreArithmeticStruct2 d → R}
    {v : α → R[X][Y]} (h : CoreArithmeticNs2890 L v) {c : α → R} (hc : ∑ a, c a • v a = 0) : c = 0 := by
  funext a
  have key : ∑ q, L a q * coeffDef_94 d (∑ b, c b • v b) q = c a := by
    simp only [sum_eq_lem_898, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (L a _), ← Finset.mul_sum, h a, mul_ite, mul_one, mul_zero]
    simp
  rw [← key, hc]
  simp [coeffDef_94]

theorem CoreArithmeticNs2890.core_arithmetic_eq_zero_of_sum_lem {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → CoreArithmeticStruct2 d → R}
    {G : R[X][Y]} (hG : G.Monic) {v : α → R[X][Y]} (h : CoreArithmeticNs2890 L fun a => v a %ₘ G) {c : α → R}
    (hc : G ∣ ∑ a, c a • v a) : c = 0 := by
  refine h.polynomial_rings_eq_zero_lem_8 ?_
  have absDef_164 : ∀ a, c a • v a %ₘ G = c a • (v a %ₘ G) := fun a => by
    rw [← algebraMap_smul R[X] (c a) (v a), smul_modByMonic, algebraMap_smul]
  rw [← (modByMonic_eq_zero_iff_dvd hG).2 hc, ← modByMonicHom_apply, map_sum]
  simp only [modByMonicHom_apply, absDef_164]

theorem sum_eq_of_coeff_nat_deg_lem {n : ℕ} {u : R[X][Y]} (hY : u.natDegree + 2 ≤ n)
    (hX : ∀ j, (u.coeff j).natDegree ≤ n) : ∃ c : Fin (n + 1) × Fin (n - 1) → R, u = ∑ a, c a • polynomial_rings_prop_lem_984 R n a := by
  refine ⟨fun a => (u.coeff a.2.val).coeff a.1.val, ?_⟩
  simp only [polynomial_rings_prop_lem_984, smul_monomial, smul_eq_mul, mul_one]
  ext j i
  rw [coeff_sum_mem_lem_16 Finset.univ (fun a : Fin (n + 1) × Fin (n - 1) => (a.1.val, a.2.val))]
  by_cases h : i ≤ n ∧ j < n - 1
  · rw [Finset.sum_eq_single (⟨i, by omega⟩, ⟨j, h.2⟩)]
    · rw [ite_eq_left rfl]
    · intro a _ ha
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact ha (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
    · simp
  · rw [Finset.sum_eq_zero]
    · rcases not_and_or.1 h with hi | hj
      · exact coeff_eq_zero_of_natDegree_lt (by have := hX j; omega)
      · simp [coeff_eq_zero_of_natDegree_lt (show u.natDegree < j by omega)]
    · intro a _
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact h ⟨he.1 ▸ by omega, he.2 ▸ a.2.2⟩

end Arithmetic2.CurveReduction
