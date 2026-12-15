module
public import Proofs.CombinatoricsGraph.CurveReductionLinearSubadditiveTensorNorm

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace IsSubadditiveTensorNorm

variable {R S : Type*} [CommRing R] [CommRing S] (ν : IsSubadditiveTensorNorm R)

def IsCoreArithmeticExistsPred434 (N : ℕ) (p : R[X]) : Prop :=
  ∃ l : List (ℕ × R), l.length ≤ 2 ^ N ∧ (∀ t ∈ l, ν.size t.2 + t.1 ≤ N) ∧
    p = (l.map fun t => monomial t.1 t.2).sum

def suppCoeffSumDef_10 (p : R[X]) : ℕ := sInf {N | ν.IsCoreArithmeticExistsPred434 N p}

private theorem core_arithmetic_prop_lem_444 {N M : ℕ} {p : R[X]} (h : ν.IsCoreArithmeticExistsPred434 N p) (hNM : N ≤ M) :
    ν.IsCoreArithmeticExistsPred434 M p := by
  obtain ⟨l, hl, hs, e⟩ := h
  exact ⟨l, hl.trans (Nat.pow_le_pow_right (by norm_num) hNM), fun t ht => (hs t ht).trans hNM, e⟩

private theorem sum_mem_lem_942 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem core_arithmetic_prop_of_coeff_nat_deg_lem {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a)
    (hc : ∀ k, ν.size (p.coeff k) ≤ c) : ν.IsCoreArithmeticExistsPred434 (a + c) p := by
  refine ⟨(List.range (a + 1)).map fun k => (k, p.coeff k), ?_, ?_, ?_⟩
  · rw [List.length_map, List.length_range]
    calc a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
      _ ≤ 2 ^ (a + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    have h₁ := List.mem_range.1 hk
    have h₂ := hc k
    dsimp only
    omega
  · rw [List.map_map, ← sum_mem_lem_942]
    exact p.as_sum_range' (a + 1) (by omega)

private theorem core_arithmetic_exists_lem_914 (p : R[X]) : ∃ N, ν.IsCoreArithmeticExistsPred434 N p :=
  ⟨_, core_arithmetic_prop_of_coeff_nat_deg_lem ν (c := ∑ k ∈ Finset.range (p.natDegree + 1), ν.size (p.coeff k)) le_rfl fun k => by
    by_cases hk : k ≤ p.natDegree
    · exact Finset.single_le_sum (f := fun k => ν.size (p.coeff k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), ν.size_zero]; exact Nat.zero_le _⟩

private theorem core_arithmetic_eq_lem_24384 (l : List (ℕ × R)) :
    ((l.map fun t => (t.1, -t.2)).map fun t => monomial t.1 t.2).sum =
      -(l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, neg_add, map_neg]

private theorem core_arithmetic_eq_lem_4578 (s : ℕ × R) (l : List (ℕ × R)) :
    ((l.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      monomial s.1 s.2 * (l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, mul_add, monomial_mul_monomial]

private theorem core_arithmetic_eq_lem_11706 (l₁ l₂ : List (ℕ × R)) :
    ((l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      (l₁.map fun t => monomial t.1 t.2).sum * (l₂.map fun t => monomial t.1 t.2).sum := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, core_arithmetic_eq_lem_4578, List.map_cons,
      List.sum_cons, add_mul]

private theorem core_arithmetic_eq_lem_11724 (l₁ l₂ : List (ℕ × R)) :
    (l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; ring

private theorem matrix_linear_mem_of_coeff_sum_lem_2 (l : List (ℕ × R)) (k : ℕ) :
    (l.map fun t => monomial t.1 t.2).sum.coeff k = (l.map fun t => if t.1 = k then t.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, coeff_add, coeff_monomial, ih]

private theorem core_arithmetic_le_lem_5928 (μ : IsSubadditiveTensorNorm S) {a : ℕ} (l : List S) (h : ∀ x ∈ l, μ.size x ≤ a) :
    μ.size l.sum ≤ l.length * (a + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, add_one_mul]
    have h₁ := h x (by simp)
    have h₂ := ih fun y hy => h y (by simp [hy])
    have := μ.convex_measure_prop_of_log_lem_56 x l.sum
    omega

private theorem core_arithmetic_eq_lem_1960 (f : R →+* S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.map f =
      ((l.map fun t => (t.1, f t.2)).map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, Polynomial.map_add, map_monomial, ih]

private theorem core_arithmetic_eq_lem_24042 (f : R →+* S) (y : S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.eval₂ f y = (l.map fun t => f t.2 * y ^ t.1).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, eval₂_add, eval₂_monomial, ih]

theorem core_arithmetic_iff_lem_78 {N : ℕ} {p : R[X]} : ν.suppCoeffSumDef_10 p ≤ N ↔ ν.IsCoreArithmeticExistsPred434 N p := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := ν.core_arithmetic_exists_lem_914 p
    exact core_arithmetic_prop_lem_444 ν (Nat.sInf_mem (s := {N | ν.IsCoreArithmeticExistsPred434 N p}) ⟨M, hM⟩) h
  · exact fun h => Nat.sInf_le h

theorem core_arithmetic_eq_zero_lem_74 : ν.suppCoeffSumDef_10 0 = 0 := by
  exact Nat.le_zero.1 (ν.core_arithmetic_iff_lem_78.2 ⟨[], by simp, by simp, by simp⟩)

theorem core_arithmetic_eq_zero_lem_244 : ν.suppCoeffSumDef_10 1 = 0 := by
  exact Nat.le_zero.1 (ν.core_arithmetic_iff_lem_78.2 ⟨[(0, 1)], by simp, by simp, by simp⟩)

private theorem core_arithmetic_le_lem_4346 (p : R[X]) : ν.suppCoeffSumDef_10 (-p) ≤ ν.suppCoeffSumDef_10 p := by
  obtain ⟨l, hl, hs, e⟩ := ν.core_arithmetic_iff_lem_78.1 (le_refl (ν.suppCoeffSumDef_10 p))
  refine ν.core_arithmetic_iff_lem_78.2 ⟨l.map fun t => (t.1, -t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    simpa using hs u hu
  · rw [core_arithmetic_eq_lem_24384, e]

theorem combinatorics_graph_eq_lem_4252 (p : R[X]) : ν.suppCoeffSumDef_10 (-p) = ν.suppCoeffSumDef_10 p := by
  exact le_antisymm (ν.core_arithmetic_le_lem_4346 p) (by simpa using ν.core_arithmetic_le_lem_4346 (-p))

theorem combinatorics_graph_le_lem_1470 (p q : R[X]) : ν.suppCoeffSumDef_10 (p * q) ≤ ν.suppCoeffSumDef_10 p + ν.suppCoeffSumDef_10 q := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ := ν.core_arithmetic_iff_lem_78.1 (le_refl (ν.suppCoeffSumDef_10 p))
  obtain ⟨l₂, h₂, s₂, e₂⟩ := ν.core_arithmetic_iff_lem_78.1 (le_refl (ν.suppCoeffSumDef_10 q))
  refine ν.core_arithmetic_iff_lem_78.2 ⟨l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2), ?_, ?_, ?_⟩
  · rw [core_arithmetic_eq_lem_11724, pow_add]; exact Nat.mul_le_mul h₁ h₂
  · intro t ht
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := ν.polynomial_rings_eq_lem_6312 s.2 u.2
    have := s₁ s hs
    have := s₂ u hu
    dsimp only
    omega
  · rw [core_arithmetic_eq_lem_11706, ← e₁, ← e₂]

theorem combinatorics_graph_le_lem_2972 (p q : R[X]) : ν.suppCoeffSumDef_10 (p + q) ≤ max (ν.suppCoeffSumDef_10 p) (ν.suppCoeffSumDef_10 q) + 1 := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ :=
    core_arithmetic_prop_lem_444 ν (ν.core_arithmetic_iff_lem_78.1 (le_refl (ν.suppCoeffSumDef_10 p))) (le_max_left _ (ν.suppCoeffSumDef_10 q))
  obtain ⟨l₂, h₂, s₂, e₂⟩ :=
    core_arithmetic_prop_lem_444 ν (ν.core_arithmetic_iff_lem_78.1 (le_refl (ν.suppCoeffSumDef_10 q))) (le_max_right (ν.suppCoeffSumDef_10 p) _)
  refine ν.core_arithmetic_iff_lem_78.2 ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]; omega
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact (s₁ t ht).trans (Nat.le_succ _)
    · exact (s₂ t ht).trans (Nat.le_succ _)
  · rw [List.map_append, List.sum_append, ← e₁, ← e₂]

def witt_subspace_eq_of_mvpoly_poly_lem : IsSubadditiveTensorNorm R[X] where
  size := ν.suppCoeffSumDef_10
  size_zero := ν.core_arithmetic_eq_zero_lem_74
  size_one := ν.core_arithmetic_eq_zero_lem_244
  polynomial_rings_eq_lem_5638 := ν.combinatorics_graph_eq_lem_4252
  polynomial_rings_eq_lem_6312 := ν.combinatorics_graph_le_lem_1470
  convex_measure_prop_of_log_lem_56 p q := (ν.combinatorics_graph_le_lem_2972 p q).trans (by omega)

abbrev CombinatoricsGraphNs350 : IsSubadditiveTensorNorm R[X][Y] := ν.witt_subspace_eq_of_mvpoly_poly_lem.witt_subspace_eq_of_mvpoly_poly_lem

theorem nat_deg_le_lem_96 (p q : R[X]) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (p + q) ≤ max (ν.witt_subspace_eq_of_mvpoly_poly_lem.size p) (ν.witt_subspace_eq_of_mvpoly_poly_lem.size q) + 1 :=
  ν.combinatorics_graph_le_lem_2972 p q

theorem nat_deg_le_lem_62 (p : R[X]) : p.natDegree ≤ ν.witt_subspace_eq_of_mvpoly_poly_lem.size p := by
  show p.natDegree ≤ ν.suppCoeffSumDef_10 p
  obtain ⟨l, -, hs, e⟩ := ν.core_arithmetic_iff_lem_78.1 (le_refl (ν.suppCoeffSumDef_10 p))
  generalize ν.suppCoeffSumDef_10 p = N at hs ⊢
  subst e
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [matrix_linear_mem_of_coeff_sum_lem_2]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have := hs t ht
  split_ifs with h
  · omega
  · rfl

theorem coeff_le_lem_80 (p : R[X]) (k : ℕ) : ν.size (p.coeff k) ≤ 2 ^ ν.witt_subspace_eq_of_mvpoly_poly_lem.size p * (ν.witt_subspace_eq_of_mvpoly_poly_lem.size p + 1) := by
  show _ ≤ 2 ^ ν.suppCoeffSumDef_10 p * (ν.suppCoeffSumDef_10 p + 1)
  obtain ⟨l, hl, hs, e⟩ := ν.core_arithmetic_iff_lem_78.1 (le_refl (ν.suppCoeffSumDef_10 p))
  generalize ν.suppCoeffSumDef_10 p = N at hl hs ⊢
  subst e
  rw [matrix_linear_mem_of_coeff_sum_lem_2]
  refine (core_arithmetic_le_lem_5928 ν (a := N) _ fun x hx => ?_).trans ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := hs t ht
    split_ifs
    · omega
    · rw [ν.size_zero]; exact Nat.zero_le _
  · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl

theorem core_arithmetic_le_of_coeff_nat_deg_lem_2 {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a) (hc : ∀ k, ν.size (p.coeff k) ≤ c) :
    ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ a + c := by
  exact ν.core_arithmetic_iff_lem_78.2 (core_arithmetic_prop_of_coeff_nat_deg_lem ν hp hc)

theorem core_arithmetic_le_lem_1310 (k : ℕ) (c : R) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (monomial k c) ≤ ν.size c + k := by
  exact ν.core_arithmetic_iff_lem_78.2 ⟨[(k, c)], by simp [Nat.one_le_two_pow], by simp, by simp⟩

theorem core_arithmetic_le_lem_4606 (c : R) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (C c) ≤ ν.size c := by
  have := ν.core_arithmetic_le_lem_1310 0 c
  rwa [monomial_zero_left, add_zero] at this

theorem core_arithmetic_le_lem_3344 : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (X : R[X]) ≤ 1 := by
  have := ν.core_arithmetic_le_lem_1310 1 1
  rwa [monomial_one_one_eq_X, ν.size_one, zero_add] at this

theorem core_arithmetic_le_lem_3924 (μ : IsSubadditiveTensorNorm S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X]) :
    μ.witt_subspace_eq_of_mvpoly_poly_lem.size (p.map f) ≤ ν.witt_subspace_eq_of_mvpoly_poly_lem.size p := by
  show μ.suppCoeffSumDef_10 _ ≤ ν.suppCoeffSumDef_10 p
  obtain ⟨l, hl, hs, e⟩ := ν.core_arithmetic_iff_lem_78.1 (le_refl (ν.suppCoeffSumDef_10 p))
  refine μ.core_arithmetic_iff_lem_78.2 ⟨l.map fun t => (t.1, f t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := hf u.2
    have := hs u hu
    dsimp only
    omega
  · rw [e, core_arithmetic_eq_lem_1960]

theorem core_arithmetic_le_lem_966 (μ : IsSubadditiveTensorNorm S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X][Y]) :
    μ.CombinatoricsGraphNs350.size (p.map (mapRingHom f)) ≤ ν.CombinatoricsGraphNs350.size p := by
  exact ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_3924 μ.witt_subspace_eq_of_mvpoly_poly_lem (mapRingHom f) (fun r => ν.core_arithmetic_le_lem_3924 μ f hf r) p

section Level
variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b n : ℕ} {x : R} {p q : R[X]} {u : R[X][Y]}
include hG

theorem nat_deg_abs_le_lem_2 (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) : p.natDegree ≤ G^[i] b := by
  exact hG.up ((ν.nat_deg_le_lem_62 p).trans hp) le_rfl

theorem coeff_abs_le_of_finrank_lem (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) (k : ℕ) : ν.size (p.coeff k) ≤ G^[i + 1] b := by
  refine (ν.coeff_le_lem_80 p k).trans ?_
  have h₁ : 2 ^ ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ (G^[i] b + 2) ^ G^[i] b :=
    (Nat.pow_le_pow_right (by norm_num) hp).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p + 1 ≤ (G^[i] b + 2) ^ 2 :=
    (by omega : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p + 1 ≤ G^[i] b + 2).trans (Nat.le_self_pow (by norm_num) _)
  calc 2 ^ ν.witt_subspace_eq_of_mvpoly_poly_lem.size p * (ν.witt_subspace_eq_of_mvpoly_poly_lem.size p + 1) ≤ (G^[i] b + 2) ^ G^[i] b * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h₁ h₂
    _ = (G^[i] b + 2) ^ (G^[i] b + 2) := by rw [pow_add]
    _ ≤ G^[i + 1] b := hG.core_arithmetic_le_lem_5132 le_rfl le_rfl

theorem core_arithmetic_le_of_coeff_nat_deg_lem_4 (hp : p.natDegree ≤ G^[i] b) (hc : ∀ k, ν.size (p.coeff k) ≤ G^[i] b) :
    ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i + 1] b := by
  exact (ν.core_arithmetic_le_of_coeff_nat_deg_lem_2 hp hc).trans (hG.log_le_lem_14 le_rfl le_rfl)

theorem core_arithmetic_le_of_coeff_nat_deg_lem (hu : u.natDegree ≤ G^[i] b) (hu' : ∀ l, (u.coeff l).natDegree ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.CombinatoricsGraphNs350.size u ≤ G^[i + 2] b := by
  have hc' : ∀ l, ν.witt_subspace_eq_of_mvpoly_poly_lem.size (u.coeff l) ≤ G^[i + 1] b := fun l =>
    ν.core_arithmetic_le_of_coeff_nat_deg_lem_4 hG (hu' l) fun k => hc k l
  exact (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_of_coeff_nat_deg_lem_2 (hG.up hu (Nat.le_succ i)) hc').trans (hG.log_le_lem_14 le_rfl le_rfl)

theorem coeff_nat_deg_exists_lem_2 (hn : n ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (monomial n x) ≤ G^[i + 1] b := by
  exact (ν.core_arithmetic_le_lem_1310 n x).trans (hG.log_le_lem_14 hx hn)

theorem core_arithmetic_le_lem_4586 (hx : ν.size x ≤ G^[i] b) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (C x) ≤ G^[i] b := by
  exact hG.up ((ν.core_arithmetic_le_lem_4606 x).trans hx) le_rfl

theorem core_arithmetic_le_lem_4300 : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (X : R[X]) ≤ G^[i + 1] b := by
  have := hG.artin_galois_le_lem_3310 (i + 1) b
  exact ν.core_arithmetic_le_lem_3344.trans (by omega)

theorem deriv_coeff_eq_lem_20 (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (derivative p) ≤ G^[i + 4] b := by
  have hd := ν.nat_deg_abs_le_lem_2 hG hp
  have hc : ∀ k, ν.size ((derivative p).coeff k) ≤ G^[i + 2] b := by
    intro k
    rw [coeff_derivative]
    by_cases hk : k + 1 ≤ p.natDegree
    · have h₁ := ν.coeff_abs_le_of_finrank_lem hG hp (k + 1)
      have h₂ : ν.size ((k : R) + 1) ≤ G^[i + 1] b := by
        have := ν.abs_le_lem_444 (k + 1)
        push_cast at this
        exact this.trans (hG.up (i := i) (by omega) (Nat.le_succ i))
      exact (ν.polynomial_rings_eq_lem_6312 _ _).trans (hG.log_le_lem_14 h₁ h₂)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, ν.size_zero]
      exact Nat.zero_le _
  have hd' : (derivative p).natDegree ≤ G^[i + 2] b :=
    hG.up (i := i) ((natDegree_derivative_le p).trans (by omega)) (by omega)
  exact hG.up (ν.core_arithmetic_le_of_coeff_nat_deg_lem_4 hG hd' hc) (by omega)

private theorem core_arithmetic_le_lem_4258 (μ : IsSubadditiveTensorNorm S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) {y : S}
    (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) : μ.size (p.eval₂ f y) ≤ G^[i + 4] b := by
  obtain ⟨l, hl, hs, e⟩ := ν.core_arithmetic_iff_lem_78.1 hp
  have h_abs_hyp_36 : ∀ z ∈ l.map (fun t => f t.2 * y ^ t.1), μ.size z ≤ G^[i] b + G^[i] b * G^[i] b := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    have h₁ := μ.polynomial_rings_eq_lem_6312 (f t.2) (y ^ t.1)
    have h₂ := μ.combinatorics_graph_le_lem_28 y t.1
    have h₃ := hf t.2
    have h₄ := hs t ht
    have h₅ : t.1 * μ.size y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul (by omega) hy
    omega
  rw [e, core_arithmetic_eq_lem_24042]
  refine (core_arithmetic_le_lem_5928 μ _ h_abs_hyp_36).trans ?_
  rw [List.length_map]
  have hL : l.length ≤ G^[i + 3] b := hG.up (hl.trans (hG.core_arithmetic_le_lem_770 le_rfl)) (by omega)
  have hA : G^[i] b + G^[i] b * G^[i] b ≤ G^[i + 2] b :=
    hG.log_le_lem_14 (hG.up (i := i) le_rfl (Nat.le_succ i)) (hG.tensor_liouville_le_lem_8 le_rfl le_rfl)
  have hB := hG.artin_galois_le_lem_3310 1 (G^[i + 2] b)
  rw [← Function.iterate_add_apply] at hB
  have hC : G^[i] b + G^[i] b * G^[i] b + 1 ≤ G^[i + 3] b := by
    have : G^[1 + (i + 2)] b = G^[i + 3] b := by rw [show 1 + (i + 2) = i + 3 by omega]
    omega
  exact hG.tensor_liouville_le_lem_8 hL hC

theorem artin_galois_exists_lem_222 (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.size (p.eval x) ≤ G^[i + 4] b := by
  exact ν.core_arithmetic_le_lem_4258 hG ν (RingHom.id R) (fun _ => le_rfl) hp hx

theorem sum_eq_lem_1878 (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) :
    ν.witt_subspace_eq_of_mvpoly_poly_lem.size (p.comp q) ≤ G^[i + 4] b := by
  exact ν.core_arithmetic_le_lem_4258 hG ν.witt_subspace_eq_of_mvpoly_poly_lem C ν.core_arithmetic_le_lem_4606 hp hq

theorem core_arithmetic_le_lem_1598 (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) : ν.CombinatoricsGraphNs350.size (p.map C) ≤ G^[i] b := by
  exact hG.up ((ν.core_arithmetic_le_lem_3924 ν.witt_subspace_eq_of_mvpoly_poly_lem C ν.core_arithmetic_le_lem_4606 p).trans hp) le_rfl

end Level

end IsSubadditiveTensorNorm

end Arithmetic2.CurveReduction
