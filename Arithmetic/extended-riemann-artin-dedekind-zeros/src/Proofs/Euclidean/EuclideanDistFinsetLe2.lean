module

public import Proofs.Topology.FilterDistFinset2
public import Proofs.Scheme.SchemeFilterFinsetLe2
import Proofs.Euclidean.EuclideanDistFinset4

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051.AuxNs281
variable {g m : ℕ}

theorem dist_le_lem_204 (a b : AuxNs119) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1),
    mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

theorem aux_le_lem_3136 (s : AuxNs2966 g) (i : Fin 2) : |auxDef_13147 s i| ≤ 2 := AuxNs2780.aux_le_lem_3136 s i

theorem aux_le_lem_9949 (e : AuxNs4045 g) (i : Fin 2) : |auxDef_2197 e i| ≤ 2 :=
  AuxNs2780.aux_le_lem_9949 e i

theorem aux_eq_lem_15101 (s : AuxNs2966 g) (l : aux_sym_7379) :
    |auxDef_13147 s 0 - auxDef_2197 (auxDef_7949 s l) 0| + |auxDef_13147 s 1 - auxDef_2197 (auxDef_7949 s l) 1| = 1 / g := by
  obtain ⟨i, b⟩ := l
  rw [AuxNs2780.aux_eq_lem_12932 s i, AuxNs2780.aux_eq_lem_1379, AuxNs2780.aux_eq_lem_1248]
  cases b <;> simp [AuxNs2780.aux_eq_lem_8066, AuxNs2780.aux_eq_lem_10635]

theorem aux_le_lem_8244 (p : aux_sym_6503 m) (i : Fin 2) : |auxDef_4567 p i| ≤ 2 := by
  show |(p i : ℝ) / m - 2| ≤ 2
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast Nat.lt_succ_iff.1 (p i).2
  have h4 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (by positivity) (by norm_num) h
  exact abs_le.2 ⟨by linarith [show 0 ≤ (p i : ℝ) / m by positivity], by linarith⟩

theorem aux_eq_lem_14630 (hm : 0 < m) (a b : Bool) :
    auxDef_4567 (aux_sym_161 m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i <;> cases a <;> cases b <;> simp [auxDef_4567, aux_sym_161, hm'] <;> norm_num

def aux_decl_415 (m : ℕ) : aux_sym_6503 m := fun _ => ⟨2 * m, by omega⟩

theorem aux_le_lem_2343 (hm : 0 < m) {d : aux_sym_6503 m → aux_sym_6503 m → ℝ} (hd : distDef d) (p : aux_sym_6503 m) :
    d (aux_decl_415 m) p ≤ 4 := by
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_lem_204 _ _).trans ?_)
  · have h0 := congrFun (Prod.ext_iff.1 h).1 0
    cases a <;> simp [aux_decl_415, aux_sym_161, Fin.ext_iff] at h0 <;> omega
  · have hm' : (m : ℝ) ≠ 0 := by positivity
    have h0 : ∀ i, auxDef_4567 (aux_decl_415 m) i = 0 := fun i => by
      show (((2 * m : ℕ) : ℝ)) / m - 2 = 0
      field_simp; push_cast; ring
    rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [aux_le_lem_8244 p 0, aux_le_lem_8244 p 1]

private theorem aux_lem_22793 (hm : 0 < m) {a b a' b' : Bool} (h : aux_sym_161 m a b = aux_sym_161 m a' b') :
    a = a' ∧ b = b' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [aux_sym_161, Fin.ext_iff] at h0 h1 ⊢ <;> omega

private theorem aux_sym_936 (hm : 0 < m) {d : aux_sym_6503 m → aux_sym_6503 m → ℝ} (hd : distDef d)
    {a b a' b' : Bool} (h : a = a' ∨ b = b') : d (aux_sym_161 m a b) (aux_sym_161 m a' b') ≤ 4 := by
  refine (hd _ _ fun c e h' => ?_).trans ((dist_le_lem_204 _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := aux_lem_22793 hm h1
    obtain ⟨rfl, rfl⟩ := aux_lem_22793 hm h2
    cases a <;> cases b <;> simp at h
  · rw [aux_eq_lem_14630 hm, aux_eq_lem_14630 hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h <;> norm_num

theorem aux_le_lem_1658 (hm : 0 < m) (F : AuxStruct18 (aux_sym_6503 m)) (hd : distDef F.d) :
    auxDef_6804 F.d ≤ 8 * √2 := by
  have q := F.aux_sym_1413 (aux_sym_161 m true true) (aux_sym_161 m true false) (aux_sym_161 m false false)
    (aux_sym_161 m false true)
  have sq : ∀ {a b a' b' : Bool}, (a = a' ∨ b = b') →
      F.d (aux_sym_161 m a b) (aux_sym_161 m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.aux_sym_1976 _ _) (aux_sym_936 hm hd h) 2
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  unfold auxDef_6804
  nlinarith [sq (a := true) (b := true) (a' := true) (b' := false) (Or.inl rfl),
    sq (a := true) (b := false) (a' := false) (b' := false) (Or.inr rfl),
    sq (a := false) (b := false) (a' := false) (b' := true) (Or.inl rfl),
    sq (a := false) (b := true) (a' := true) (b' := true) (Or.inr rfl),
    sq_nonneg (F.d (aux_sym_161 m true true) (aux_sym_161 m false false)
      - F.d (aux_sym_161 m true false) (aux_sym_161 m false true))]

end AuxNs1051.AuxNs281

end aux_sym_4249
