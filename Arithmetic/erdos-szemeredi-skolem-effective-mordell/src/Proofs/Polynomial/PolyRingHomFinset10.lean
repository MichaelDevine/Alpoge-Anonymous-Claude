module
public import Proofs.Matrix.MatrixDetFinsetDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace AuxStruct2

variable {R S : Type*} [CommRing R] [CommRing S] (ν : AuxStruct2 R)

def polyListSumDef (N : ℕ) (p : R[X]) : Prop :=
  ∃ l : List (ℕ × R), l.length ≤ 2 ^ N ∧ (∀ t ∈ l, ν.size t.2 + t.1 ≤ N) ∧
    p = (l.map fun t => monomial t.1 t.2).sum

def auxDef_12767 (p : R[X]) : ℕ := sInf {N | ν.polyListSumDef N p}

private theorem of_poly_lem_38 {N M : ℕ} {p : R[X]} (h : ν.polyListSumDef N p) (hNM : N ≤ M) :
    ν.polyListSumDef M p := by
  obtain ⟨l, hl, hs, e⟩ := h
  exact ⟨l, hl.trans (Nat.pow_le_pow_right (by norm_num) hNM), fun t ht => (hs t ht).trans hNM, e⟩

private theorem finset_list_eq_lem_4 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem of_poly_coeff_lem_17 {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a)
    (hc : ∀ k, ν.size (p.coeff k) ≤ c) : ν.polyListSumDef (a + c) p := by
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
  · rw [List.map_map, ← finset_list_eq_lem_4]
    exact p.as_sum_range' (a + 1) (by omega)

private theorem exists_of_poly_lem_7 (p : R[X]) : ∃ N, ν.polyListSumDef N p :=
  ⟨_, of_poly_coeff_lem_17 ν (c := ∑ k ∈ Finset.range (p.natDegree + 1), ν.size (p.coeff k)) le_rfl fun k => by
    by_cases hk : k ≤ p.natDegree
    · exact Finset.single_le_sum (f := fun k => ν.size (p.coeff k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), ν.size_zero]; exact Nat.zero_le _⟩

private theorem sum_of_list_lem_9 (l : List (ℕ × R)) :
    ((l.map fun t => (t.1, -t.2)).map fun t => monomial t.1 t.2).sum =
      -(l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, neg_add, map_neg]

private theorem sum_of_list_lem_4 (s : ℕ × R) (l : List (ℕ × R)) :
    ((l.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      monomial s.1 s.2 * (l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, mul_add, monomial_mul_monomial]

private theorem sum_of_list_lem_6 (l₁ l₂ : List (ℕ × R)) :
    ((l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      (l₁.map fun t => monomial t.1 t.2).sum * (l₂.map fun t => monomial t.1 t.2).sum := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, sum_of_list_lem_4, List.map_cons,
      List.sum_cons, add_mul]

private theorem eq_of_list_lem_71 (l₁ l₂ : List (ℕ × R)) :
    (l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; ring

private theorem coeff_sum_lem_3 (l : List (ℕ × R)) (k : ℕ) :
    (l.map fun t => monomial t.1 t.2).sum.coeff k = (l.map fun t => if t.1 = k then t.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, coeff_add, coeff_monomial, ih]

private theorem sum_le_of_list_lem_19 (μ : AuxStruct2 S) {a : ℕ} (l : List S) (h : ∀ x ∈ l, μ.size x ≤ a) :
    μ.size l.sum ≤ l.length * (a + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, add_one_mul]
    have h₁ := h x (by simp)
    have h₂ := ih fun y hy => h y (by simp [hy])
    have := μ.aux_sym_7953 x l.sum
    omega

private theorem sum_lem_17 (f : R →+* S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.map f =
      ((l.map fun t => (t.1, f t.2)).map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, Polynomial.map_add, map_monomial, ih]

private theorem eval_sum_eq_of_ring_hom_lem (f : R →+* S) (y : S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.eval₂ f y = (l.map fun t => f t.2 * y ^ t.1).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, eval₂_add, eval₂_monomial, ih]

theorem iff_of_poly_lem_5 {N : ℕ} {p : R[X]} : ν.auxDef_12767 p ≤ N ↔ ν.polyListSumDef N p := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := ν.exists_of_poly_lem_7 p
    exact of_poly_lem_38 ν (Nat.sInf_mem (s := {N | ν.polyListSumDef N p}) ⟨M, hM⟩) h
  · exact fun h => Nat.sInf_le h

theorem aux_eq_zero_lem_131 : ν.auxDef_12767 0 = 0 := by
  exact Nat.le_zero.1 (ν.iff_of_poly_lem_5.2 ⟨[], by simp, by simp, by simp⟩)

theorem aux_eq_zero_lem_483 : ν.auxDef_12767 1 = 0 := by
  exact Nat.le_zero.1 (ν.iff_of_poly_lem_5.2 ⟨[(0, 1)], by simp, by simp, by simp⟩)

private theorem le_of_poly_lem_82 (p : R[X]) : ν.auxDef_12767 (-p) ≤ ν.auxDef_12767 p := by
  obtain ⟨l, hl, hs, e⟩ := ν.iff_of_poly_lem_5.1 (le_refl (ν.auxDef_12767 p))
  refine ν.iff_of_poly_lem_5.2 ⟨l.map fun t => (t.1, -t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    simpa using hs u hu
  · rw [sum_of_list_lem_9, e]

theorem eq_of_poly_lem_201 (p : R[X]) : ν.auxDef_12767 (-p) = ν.auxDef_12767 p := by
  exact le_antisymm (ν.le_of_poly_lem_82 p) (by simpa using ν.le_of_poly_lem_82 (-p))

theorem le_of_poly_lem_61 (p q : R[X]) : ν.auxDef_12767 (p * q) ≤ ν.auxDef_12767 p + ν.auxDef_12767 q := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ := ν.iff_of_poly_lem_5.1 (le_refl (ν.auxDef_12767 p))
  obtain ⟨l₂, h₂, s₂, e₂⟩ := ν.iff_of_poly_lem_5.1 (le_refl (ν.auxDef_12767 q))
  refine ν.iff_of_poly_lem_5.2 ⟨l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2), ?_, ?_, ?_⟩
  · rw [eq_of_list_lem_71, pow_add]; exact Nat.mul_le_mul h₁ h₂
  · intro t ht
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := ν.aux_sym_9371 s.2 u.2
    have := s₁ s hs
    have := s₂ u hu
    dsimp only
    omega
  · rw [sum_of_list_lem_6, ← e₁, ← e₂]

theorem le_of_poly_lem_125 (p q : R[X]) : ν.auxDef_12767 (p + q) ≤ max (ν.auxDef_12767 p) (ν.auxDef_12767 q) + 1 := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ :=
    of_poly_lem_38 ν (ν.iff_of_poly_lem_5.1 (le_refl (ν.auxDef_12767 p))) (le_max_left _ (ν.auxDef_12767 q))
  obtain ⟨l₂, h₂, s₂, e₂⟩ :=
    of_poly_lem_38 ν (ν.iff_of_poly_lem_5.1 (le_refl (ν.auxDef_12767 q))) (le_max_right (ν.auxDef_12767 p) _)
  refine ν.iff_of_poly_lem_5.2 ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]; omega
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact (s₁ t ht).trans (Nat.le_succ _)
    · exact (s₂ t ht).trans (Nat.le_succ _)
  · rw [List.map_append, List.sum_append, ← e₁, ← e₂]

def aux_decl_80 : AuxStruct2 R[X] where
  size := ν.auxDef_12767
  size_zero := ν.aux_eq_zero_lem_131
  size_one := ν.aux_eq_zero_lem_483
  aux_sym_8390 := ν.eq_of_poly_lem_201
  aux_sym_9371 := ν.le_of_poly_lem_61
  aux_sym_7953 p q := (ν.le_of_poly_lem_125 p q).trans (by omega)

abbrev aux_sym_3472 : AuxStruct2 R[X][Y] := ν.aux_decl_80.aux_decl_80

theorem le_of_poly_lem_41 (p q : R[X]) : ν.aux_decl_80.size (p + q) ≤ max (ν.aux_decl_80.size p) (ν.aux_decl_80.size q) + 1 :=
  ν.le_of_poly_lem_125 p q

theorem poly_le_lem_43 (p : R[X]) : p.natDegree ≤ ν.aux_decl_80.size p := by
  show p.natDegree ≤ ν.auxDef_12767 p
  obtain ⟨l, -, hs, e⟩ := ν.iff_of_poly_lem_5.1 (le_refl (ν.auxDef_12767 p))
  generalize ν.auxDef_12767 p = N at hs ⊢
  subst e
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_sum_lem_3]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have := hs t ht
  split_ifs with h
  · omega
  · rfl

theorem coeff_le_of_poly_lem_14 (p : R[X]) (k : ℕ) : ν.size (p.coeff k) ≤ 2 ^ ν.aux_decl_80.size p * (ν.aux_decl_80.size p + 1) := by
  show _ ≤ 2 ^ ν.auxDef_12767 p * (ν.auxDef_12767 p + 1)
  obtain ⟨l, hl, hs, e⟩ := ν.iff_of_poly_lem_5.1 (le_refl (ν.auxDef_12767 p))
  generalize ν.auxDef_12767 p = N at hl hs ⊢
  subst e
  rw [coeff_sum_lem_3]
  refine (sum_le_of_list_lem_19 ν (a := N) _ fun x hx => ?_).trans ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := hs t ht
    split_ifs
    · omega
    · rw [ν.size_zero]; exact Nat.zero_le _
  · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl

theorem le_of_poly_coeff_lem_13 {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a) (hc : ∀ k, ν.size (p.coeff k) ≤ c) :
    ν.aux_decl_80.size p ≤ a + c := by
  exact ν.iff_of_poly_lem_5.2 (of_poly_coeff_lem_17 ν hp hc)

theorem aux_le_lem_1895 (k : ℕ) (c : R) : ν.aux_decl_80.size (monomial k c) ≤ ν.size c + k := by
  exact ν.iff_of_poly_lem_5.2 ⟨[(k, c)], by simp [Nat.one_le_two_pow], by simp, by simp⟩

theorem aux_le_lem_7162 (c : R) : ν.aux_decl_80.size (C c) ≤ ν.size c := by
  have := ν.aux_le_lem_1895 0 c
  rwa [monomial_zero_left, add_zero] at this

theorem poly_le_lem_93 : ν.aux_decl_80.size (X : R[X]) ≤ 1 := by
  have := ν.aux_le_lem_1895 1 1
  rwa [monomial_one_one_eq_X, ν.size_one, zero_add] at this

theorem le_of_poly_ring_hom_lem_2 (μ : AuxStruct2 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X]) :
    μ.aux_decl_80.size (p.map f) ≤ ν.aux_decl_80.size p := by
  show μ.auxDef_12767 _ ≤ ν.auxDef_12767 p
  obtain ⟨l, hl, hs, e⟩ := ν.iff_of_poly_lem_5.1 (le_refl (ν.auxDef_12767 p))
  refine μ.iff_of_poly_lem_5.2 ⟨l.map fun t => (t.1, f t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := hf u.2
    have := hs u hu
    dsimp only
    omega
  · rw [e, sum_lem_17]

theorem le_of_poly_ring_hom_lem (μ : AuxStruct2 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X][Y]) :
    μ.aux_sym_3472.size (p.map (mapRingHom f)) ≤ ν.aux_sym_3472.size p := by
  exact ν.aux_decl_80.le_of_poly_ring_hom_lem_2 μ.aux_decl_80 (mapRingHom f) (fun r => ν.le_of_poly_ring_hom_lem_2 μ f hf r) p

section Level
variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b n : ℕ} {x : R} {p q : R[X]} {u : R[X][Y]}
include hG

theorem poly_le_lem_3 (hp : ν.aux_decl_80.size p ≤ G^[i] b) : p.natDegree ≤ G^[i] b := by
  exact hG.up ((ν.poly_le_lem_43 p).trans hp) le_rfl

theorem aux_le_lem_10105 (hp : ν.aux_decl_80.size p ≤ G^[i] b) (k : ℕ) : ν.size (p.coeff k) ≤ G^[i + 1] b := by
  refine (ν.coeff_le_of_poly_lem_14 p k).trans ?_
  have h₁ : 2 ^ ν.aux_decl_80.size p ≤ (G^[i] b + 2) ^ G^[i] b :=
    (Nat.pow_le_pow_right (by norm_num) hp).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : ν.aux_decl_80.size p + 1 ≤ (G^[i] b + 2) ^ 2 :=
    (by omega : ν.aux_decl_80.size p + 1 ≤ G^[i] b + 2).trans (Nat.le_self_pow (by norm_num) _)
  calc 2 ^ ν.aux_decl_80.size p * (ν.aux_decl_80.size p + 1) ≤ (G^[i] b + 2) ^ G^[i] b * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h₁ h₂
    _ = (G^[i] b + 2) ^ (G^[i] b + 2) := by rw [pow_add]
    _ ≤ G^[i + 1] b := hG.aux_le_lem_7996 le_rfl le_rfl

theorem le_of_poly_coeff_lem_19 (hp : p.natDegree ≤ G^[i] b) (hc : ∀ k, ν.size (p.coeff k) ≤ G^[i] b) :
    ν.aux_decl_80.size p ≤ G^[i + 1] b := by
  exact (ν.le_of_poly_coeff_lem_13 hp hc).trans (hG.aux_sym_266 le_rfl le_rfl)

theorem le_of_poly_coeff_lem_8 (hu : u.natDegree ≤ G^[i] b) (hu' : ∀ l, (u.coeff l).natDegree ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.aux_sym_3472.size u ≤ G^[i + 2] b := by
  have hc' : ∀ l, ν.aux_decl_80.size (u.coeff l) ≤ G^[i + 1] b := fun l =>
    ν.le_of_poly_coeff_lem_19 hG (hu' l) fun k => hc k l
  exact (ν.aux_decl_80.le_of_poly_coeff_lem_13 (hG.up hu (Nat.le_succ i)) hc').trans (hG.aux_sym_266 le_rfl le_rfl)

theorem aux_sym_8920 (hn : n ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.aux_decl_80.size (monomial n x) ≤ G^[i + 1] b := by
  exact (ν.aux_le_lem_1895 n x).trans (hG.aux_sym_266 hx hn)

theorem aux_sym_7420 (hx : ν.size x ≤ G^[i] b) : ν.aux_decl_80.size (C x) ≤ G^[i] b := by
  exact hG.up ((ν.aux_le_lem_7162 x).trans hx) le_rfl

theorem aux_le_lem_6656 : ν.aux_decl_80.size (X : R[X]) ≤ G^[i + 1] b := by
  have := hG.aux_le_lem_9459 (i + 1) b
  exact ν.poly_le_lem_93.trans (by omega)

theorem aux_sym_3250 (hp : ν.aux_decl_80.size p ≤ G^[i] b) : ν.aux_decl_80.size (derivative p) ≤ G^[i + 4] b := by
  have hd := ν.poly_le_lem_3 hG hp
  have hc : ∀ k, ν.size ((derivative p).coeff k) ≤ G^[i + 2] b := by
    intro k
    rw [coeff_derivative]
    by_cases hk : k + 1 ≤ p.natDegree
    · have h₁ := ν.aux_le_lem_10105 hG hp (k + 1)
      have h₂ : ν.size ((k : R) + 1) ≤ G^[i + 1] b := by
        have := ν.aux_le_lem_1983 (k + 1)
        push_cast at this
        exact this.trans (hG.up (i := i) (by omega) (Nat.le_succ i))
      exact (ν.aux_sym_9371 _ _).trans (hG.aux_sym_266 h₁ h₂)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, ν.size_zero]
      exact Nat.zero_le _
  have hd' : (derivative p).natDegree ≤ G^[i + 2] b :=
    hG.up (i := i) ((natDegree_derivative_le p).trans (by omega)) (by omega)
  exact hG.up (ν.le_of_poly_coeff_lem_19 hG hd' hc) (by omega)

private theorem eval_le_of_ring_hom_lem (μ : AuxStruct2 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) {y : S}
    (hp : ν.aux_decl_80.size p ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) : μ.size (p.eval₂ f y) ≤ G^[i + 4] b := by
  obtain ⟨l, hl, hs, e⟩ := ν.iff_of_poly_lem_5.1 hp
  have h_step_12338 : ∀ z ∈ l.map (fun t => f t.2 * y ^ t.1), μ.size z ≤ G^[i] b + G^[i] b * G^[i] b := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    have h₁ := μ.aux_sym_9371 (f t.2) (y ^ t.1)
    have h₂ := μ.aux_lem_473 y t.1
    have h₃ := hf t.2
    have h₄ := hs t ht
    have h₅ : t.1 * μ.size y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul (by omega) hy
    omega
  rw [e, eval_sum_eq_of_ring_hom_lem]
  refine (sum_le_of_list_lem_19 μ _ h_step_12338).trans ?_
  rw [List.length_map]
  have hL : l.length ≤ G^[i + 3] b := hG.up (hl.trans (hG.aux_sym_1341 le_rfl)) (by omega)
  have hA : G^[i] b + G^[i] b * G^[i] b ≤ G^[i + 2] b :=
    hG.aux_sym_266 (hG.up (i := i) le_rfl (Nat.le_succ i)) (hG.aux_sym_351 le_rfl le_rfl)
  have hB := hG.aux_le_lem_9459 1 (G^[i + 2] b)
  rw [← Function.iterate_add_apply] at hB
  have hC : G^[i] b + G^[i] b * G^[i] b + 1 ≤ G^[i + 3] b := by
    have : G^[1 + (i + 2)] b = G^[i + 3] b := by rw [show 1 + (i + 2) = i + 3 by omega]
    omega
  exact hG.aux_sym_351 hL hC

theorem aux_sym_2687 (hp : ν.aux_decl_80.size p ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.size (p.eval x) ≤ G^[i + 4] b := by
  exact ν.eval_le_of_ring_hom_lem hG ν (RingHom.id R) (fun _ => le_rfl) hp hx

theorem aux_lem_23831 (hp : ν.aux_decl_80.size p ≤ G^[i] b) (hq : ν.aux_decl_80.size q ≤ G^[i] b) :
    ν.aux_decl_80.size (p.comp q) ≤ G^[i + 4] b := by
  exact ν.eval_le_of_ring_hom_lem hG ν.aux_decl_80 C ν.aux_le_lem_7162 hp hq

theorem aux_le_lem_2358 (hp : ν.aux_decl_80.size p ≤ G^[i] b) : ν.aux_sym_3472.size (p.map C) ≤ G^[i] b := by
  exact hG.up ((ν.le_of_poly_ring_hom_lem_2 ν.aux_decl_80 C ν.aux_le_lem_7162 p).trans hp) le_rfl

end Level

end AuxStruct2

end aux_sym_5167.aux_sym_3096
