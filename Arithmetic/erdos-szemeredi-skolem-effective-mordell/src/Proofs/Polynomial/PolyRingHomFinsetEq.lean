module
public import Proofs.Derivation.DerivationPolyRingHomEq

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R S : Type} [CommRing R] [CommRing S]

private theorem poly_coeff_eq_of_finset_lem {ι : Type} (s : Finset ι) (e : ι → ℕ × ℕ) (A : ι → R) (i j : ℕ) :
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

private def auxDef_13795 {d i j : ℕ} (h : i + j ≤ d) : auxDef_43 d :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

private theorem coeff_le_lem_6 {d : ℕ} (A : auxDef_43 d → R) (i j : ℕ) :
    ((aux_decl_762 A).coeff j).coeff i = if h : i + j ≤ d then A (auxDef_13795 h) else 0 := by
  have := poly_coeff_eq_of_finset_lem Finset.univ (fun q : auxDef_43 d => (q.1.1.val, q.1.2.val)) A i j
  rw [aux_decl_762, this]
  split_ifs with h
  · rw [Finset.sum_eq_single (auxDef_13795 h)]
    · simp [auxDef_13795]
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

theorem aux_eq_lem_12446 {d : ℕ} (A : auxDef_43 d → R) : polyCoeffDef_55 d (aux_decl_762 A) = A := by
  funext q
  rw [polyCoeffDef_55, coeff_le_lem_6, dite_eq_left q.2]
  rfl

theorem coeff_eq_zero_lem_25 {d : ℕ} (A : auxDef_43 d → R) {i j : ℕ} (h : d < i + j) :
    ((aux_decl_762 A).coeff j).coeff i = 0 := by
  rw [coeff_le_lem_6, dite_eq_right (by omega)]

theorem eq_of_poly_coeff_lem_6 {d : ℕ} {u : R[X][Y]} (hu : ∀ i j : ℕ, (u.coeff j).coeff i ≠ 0 → i + j ≤ d) :
    aux_decl_762 (polyCoeffDef_55 d u) = u := by
  ext j i
  rw [coeff_le_lem_6]
  split_ifs with h
  · rfl
  · by_contra aux_sym_8036
    exact h (hu i j (Ne.symm aux_sym_8036))

theorem eq_of_ring_hom_lem_62 (f : R →+* S) {d : ℕ} (A : auxDef_43 d → R) :
    aux_decl_762 (fun q => f (A q)) = (aux_decl_762 A).map (mapRingHom f) := by
  simp only [aux_decl_762, Polynomial.map_sum, Polynomial.map_monomial, coe_mapRingHom]

theorem poly_sum_eq_lem {d : ℕ} (A : auxDef_43 d → R) :
    aux_decl_762 A = ∑ q : auxDef_43 d, A q • (monomial q.1.2.val (monomial q.1.1.val 1) : R[X][Y]) := by
  simp only [aux_decl_762, smul_monomial, smul_eq_mul, mul_one]

theorem eq_of_poly_ring_hom_lem_49 (f : R →+* S) (d : ℕ) (u : R[X][Y]) (q : auxDef_43 d) :
    polyCoeffDef_55 d (u.map (mapRingHom f)) q = f (polyCoeffDef_55 d u q) := by
  simp only [polyCoeffDef_55, coeff_map, coe_mapRingHom]

private theorem aux_lt_lem_282 {n : ℕ} (A : auxDef_43 n → R) :
    (aux_decl_762 fun q => if q.1.2.val < n then A q else 0).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  ext i
  rw [coeff_le_lem_6, coeff_zero]
  split_ifs with h h'
  · exact absurd h' (by simp [auxDef_13795]; omega)
  · rfl
  · rfl

theorem poly_lem_154 {n : ℕ} (A : auxDef_43 n → R) : (aux_decl_641 A).Monic := by
  nontriviality R
  refine (monic_X_pow n).add_of_left ?_
  rw [degree_X_pow]
  exact aux_lt_lem_282 A

theorem poly_eq_lem_91 [Nontrivial R] {n : ℕ} (A : auxDef_43 n → R) :
    (aux_decl_641 A).natDegree = n := by
  rw [aux_decl_641, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact aux_lt_lem_282 A

theorem coeff_eq_zero_lem_21 {n : ℕ} (A : auxDef_43 n → R) {i j : ℕ} (h : n < i + j) :
    ((aux_decl_641 A).coeff j).coeff i = 0 := by
  rw [aux_decl_641, coeff_add, coeff_add, coeff_eq_zero_lem_25 _ h, add_zero, coeff_X_pow]
  split_ifs with hj
  · rw [coeff_one, ite_eq_right (by omega)]
  · rw [coeff_zero]

theorem eq_of_ring_hom_lem_12 (f : R →+* S) {n : ℕ} (A : auxDef_43 n → R) :
    aux_decl_641 (fun q => f (A q)) = (aux_decl_641 A).map (mapRingHom f) := by
  rw [aux_decl_641, aux_decl_641, Polynomial.map_add, Polynomial.map_pow, map_X, ← eq_of_ring_hom_lem_62]
  congr 2
  funext q
  split_ifs <;> simp

theorem eq_of_poly_coeff_lem_15 {n : ℕ} {G : R[X][Y]} (hm : G.coeff n = 1)
    (hG : ∀ i j : ℕ, (G.coeff j).coeff i ≠ 0 → i + j ≤ n) : aux_decl_641 (polyCoeffDef_55 n G) = G := by
  ext j i
  rw [aux_decl_641, coeff_add, coeff_add, coeff_le_lem_6, coeff_X_pow]
  by_cases hj : j = n
  · subst hj
    rw [ite_eq_left rfl, hm]
    split_ifs with h h'
    · exact absurd h' (by simp [auxDef_13795])
    all_goals rw [add_zero]
  · rw [ite_eq_right hj, coeff_zero, zero_add]
    split_ifs with h h'
    · rfl
    · exact absurd (by simp only [auxDef_13795]; omega) h'
    · by_contra aux_sym_8036
      exact h (hG i j (Ne.symm aux_sym_8036))

theorem AuxNs4957.map {α : Type} [DecidableEq α] {d : ℕ} {L : α → auxDef_43 d → R} {v : α → R[X][Y]}
    (h : AuxNs4957 L v) (f : R →+* S) : AuxNs4957 (fun a q => f (L a q)) fun a => (v a).map (mapRingHom f) := by
  intro a b
  simp only [eq_of_poly_ring_hom_lem_49, ← map_mul, ← map_sum, h a b]
  split_ifs <;> simp

private theorem sum_eq_of_poly_lem_3 {α : Type} [Fintype α] {d : ℕ} (c : α → R) (v : α → R[X][Y])
    (q : auxDef_43 d) : polyCoeffDef_55 d (∑ a, c a • v a) q = ∑ a, c a * polyCoeffDef_55 d (v a) q := by
  simp only [polyCoeffDef_55, finsetSum_coeff, coeff_smul, smul_eq_mul]

theorem AuxNs4957.aux_eq_zero_lem_13 {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → auxDef_43 d → R}
    {v : α → R[X][Y]} (h : AuxNs4957 L v) {c : α → R} (hc : ∑ a, c a • v a = 0) : c = 0 := by
  funext a
  have key : ∑ q, L a q * polyCoeffDef_55 d (∑ b, c b • v b) q = c a := by
    simp only [sum_eq_of_poly_lem_3, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (L a _), ← Finset.mul_sum, h a, mul_ite, mul_one, mul_zero]
    simp
  rw [← key, hc]
  simp [polyCoeffDef_55]

theorem AuxNs4957.aux_eq_zero_lem_32 {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → auxDef_43 d → R}
    {G : R[X][Y]} (hG : G.Monic) {v : α → R[X][Y]} (h : AuxNs4957 L fun a => v a %ₘ G) {c : α → R}
    (hc : G ∣ ∑ a, c a • v a) : c = 0 := by
  refine h.aux_eq_zero_lem_13 ?_
  have aux_sym_3024 : ∀ a, c a • v a %ₘ G = c a • (v a %ₘ G) := fun a => by
    rw [← algebraMap_smul R[X] (c a) (v a), smul_modByMonic, algebraMap_smul]
  rw [← (modByMonic_eq_zero_iff_dvd hG).2 hc, ← modByMonicHom_apply, map_sum]
  simp only [modByMonicHom_apply, aux_sym_3024]

theorem sum_eq_of_poly_coeff_lem {n : ℕ} {u : R[X][Y]} (hY : u.natDegree + 2 ≤ n)
    (hX : ∀ j, (u.coeff j).natDegree ≤ n) : ∃ c : Fin (n + 1) × Fin (n - 1) → R, u = ∑ a, c a • aux_decl_703 R n a := by
  refine ⟨fun a => (u.coeff a.2.val).coeff a.1.val, ?_⟩
  simp only [aux_decl_703, smul_monomial, smul_eq_mul, mul_one]
  ext j i
  rw [poly_coeff_eq_of_finset_lem Finset.univ (fun a : Fin (n + 1) × Fin (n - 1) => (a.1.val, a.2.val))]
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

end aux_sym_5167.aux_sym_3096
