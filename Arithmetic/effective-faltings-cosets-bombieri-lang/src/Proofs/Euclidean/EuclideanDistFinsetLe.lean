module

public import Proofs.Topology.FilterDistFinset2
public import Proofs.Scheme.SchemeFilterFinsetLe

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051.AuxNs281
variable {g m : ℕ}

theorem dist_le_lem_204 (a b : AuxNs119) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

private theorem aux_le_lem_9920 {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 * g) : |-1 + x / g| ≤ 2 := by
  have h1 : 0 ≤ x / g := by positivity
  have h2 : x / g ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg g) zero_le_two h
  rw [abs_le]
  constructor <;> linarith

private theorem aux_le_lem_6390 (j : Fin g) : 2 * (j : ℝ) + 1 ≤ 2 * g := by
  have : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  linarith

theorem aux_le_lem_3136 (s : AuxNs2966 g) (i : Fin 2) : |auxDef_13147 s i| ≤ 2 :=
  aux_le_lem_9920 (by positivity) (aux_le_lem_6390 (s i))

theorem aux_le_lem_9949 (e : AuxNs4045 g) (i : Fin 2) : |auxDef_2197 e i| ≤ 2 := by
  have h : (e.2.1 : ℝ) ≤ g := by exact_mod_cast e.2.1.is_le
  simp only [auxDef_2197]
  split_ifs
  · exact aux_le_lem_9920 (by positivity) (by linarith)
  · exact aux_le_lem_9920 (by positivity) (aux_le_lem_6390 e.2.2)

theorem aux_eq_lem_15101 (s : AuxNs2966 g) (l : aux_sym_7379) :
    |auxDef_13147 s 0 - auxDef_2197 (auxDef_7949 s l) 0| + |auxDef_13147 s 1 - auxDef_2197 (auxDef_7949 s l) 1| = 1 / g := by
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  have fwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * (x + 1) / g| = 1 / g := fun x => by
    rw [abs_sub_comm, ← abs_of_nonneg hg]; congr 1; ring
  have bwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * x / g| = 1 / g := fun x => by
    rw [← abs_of_nonneg hg]; congr 1; ring
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [auxDef_13147, auxDef_2197, auxDef_7949, -one_div, fwd, bwd]

theorem aux_le_lem_8244 (p : aux_sym_6503 m) (i : Fin 2) : |auxDef_4567 p i| ≤ 2 := by
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast (p i).is_le
  have h1 : 0 ≤ (p i : ℝ) / m := by positivity
  have h2 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (Nat.cast_nonneg m) zero_le_four h
  simp only [auxDef_4567]
  rw [abs_le]
  constructor <;> linarith

theorem aux_eq_lem_14630 (hm : 0 < m) (a b : Bool) :
    auxDef_4567 (aux_sym_161 m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have : (m : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [auxDef_4567, aux_sym_161, this] <;> norm_num

def aux_decl_415 (m : ℕ) : aux_sym_6503 m := fun _ => ⟨2 * m, by omega⟩

theorem aux_le_lem_2343 (hm : 0 < m) {d : aux_sym_6503 m → aux_sym_6503 m → ℝ} (hd : distDef d) (p : aux_sym_6503 m) : d (aux_decl_415 m) p ≤ 4 := by
  have h0 : ∀ i, auxDef_4567 (aux_decl_415 m) i = 0 := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [auxDef_4567, aux_decl_415, this]
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_lem_204 _ _).trans ?_)
  · have := congrArg (fun aux_sym_9366 => (aux_sym_9366.1 0 : ℕ)) h
    cases a <;> simp [aux_decl_415, aux_sym_161] at this <;> omega
  · rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [aux_le_lem_8244 p 0, aux_le_lem_8244 p 1]

private theorem aux_lem_22793 (hm : 0 < m) {a b a' b' : Bool} (h : aux_sym_161 m a b = aux_sym_161 m a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun p => (p 0 : ℕ)) h
  have h1 := congrArg (fun p => (p 1 : ℕ)) h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [aux_sym_161] at h0 h1 ⊢ <;> omega

private theorem aux_sym_936 (hm : 0 < m) {d : aux_sym_6503 m → aux_sym_6503 m → ℝ} (hd : distDef d) {a b a' b' : Bool}
    (h : a = a' ∨ b = b') : d (aux_sym_161 m a b) (aux_sym_161 m a' b') ≤ 4 := by
  refine (hd _ _ fun a₀ b₀ h₀ => ?_).trans ((dist_le_lem_204 _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
    obtain ⟨rfl, rfl⟩ := aux_lem_22793 hm h1
    obtain ⟨rfl, rfl⟩ := aux_lem_22793 hm h2
    simp at h
  · rw [aux_eq_lem_14630 hm, aux_eq_lem_14630 hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢ <;> norm_num

theorem aux_le_lem_1658 (hm : 0 < m) (F : AuxStruct18 (aux_sym_6503 m)) (hd : distDef F.d) : auxDef_6804 F.d ≤ 8 * √2 := by
  have sq : ∀ {a b a' b' : Bool}, a = a' ∨ b = b' → F.d (aux_sym_161 m a b) (aux_sym_161 m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.aux_sym_1976 ..) (aux_sym_936 hm hd h) 2
  have hq := F.aux_sym_1413 (aux_sym_161 m true true) (aux_sym_161 m true false) (aux_sym_161 m false false) (aux_sym_161 m false true)
  have h1 := sq (a := true) (b := true) (a' := true) (b' := false) (.inl rfl)
  have h2 := sq (a := true) (b := false) (a' := false) (b' := false) (.inr rfl)
  have h3 := sq (a := false) (b := false) (a' := false) (b' := true) (.inl rfl)
  have h4 := sq (a := false) (b := true) (a' := true) (b' := true) (.inr rfl)
  unfold auxDef_6804
  generalize F.d (aux_sym_161 m true true) (aux_sym_161 m false false) = x at hq ⊢
  generalize F.d (aux_sym_161 m true false) (aux_sym_161 m false true) = y at hq ⊢
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (x - y)]

end AuxNs1051.AuxNs281

end aux_sym_4249
