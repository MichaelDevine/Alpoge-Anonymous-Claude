module

public import Proofs.Topology.FilterDistFinset2

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs1051.AuxNs2780

noncomputable def aux_sym_283 (i : Fin 2) (x y : ℝ) : AuxNs119 := WithLp.toLp 2 fun j => if j = i then x else y

theorem aux_le_lem_5448 (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) : |aux_sym_283 i x y j| ≤ 2 := by
  simp only [aux_sym_283]
  split_ifs <;> assumption

theorem aux_eq_lem_1248 (i : Fin 2) (x x' y : ℝ) :
    |aux_sym_283 i x y 0 - aux_sym_283 i x' y 0| + |aux_sym_283 i x y 1 - aux_sym_283 i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [aux_sym_283]

theorem aux_sym_9312 (i : Fin 2) (x y x' y' : ℝ) :
    dist (aux_sym_283 i x y) (aux_sym_283 i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  fin_cases i <;> simp [aux_sym_283, EuclideanSpace.dist_eq, Real.dist_eq, add_comm]

theorem dist_le_lem_347 (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (aux_sym_283 i x y) (aux_sym_283 i x' y') := by
  rw [aux_sym_9312]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem dist_le_lem_123 (i : Fin 2) (x y x' y' : ℝ) : dist (aux_sym_283 i x y) (aux_sym_283 i x' y') ≤ |x - x'| + |y - y'| := by
  rw [aux_sym_9312, Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem dist_le_lem_365 (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (aux_sym_283 i x y) (aux_sym_283 i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [aux_sym_9312, Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  nlinarith [sq_nonneg (y - y'), sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def AuxNs225 (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem aux_le_lem_8552 {n : ℕ} (hn : n ≤ g) : |AuxNs225 g n| ≤ 2 := by
  have h0 : 0 ≤ 2 * (n : ℝ) / g := by positivity
  have h1 : 2 * (n : ℝ) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    gcongr
  rw [AuxNs225, abs_le]
  constructor <;> linarith

theorem aux_le_lem_1317 (n : Fin g) : |mid g n| ≤ 2 := by
  have h0 : 0 ≤ (2 * (n : ℝ) + 1) / g := by positivity
  have h1 : (2 * (n : ℝ) + 1) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have : (n : ℝ) + 1 ≤ g := by exact_mod_cast n.2
    linarith
  rw [mid, abs_le]
  constructor <;> linarith

theorem aux_eq_lem_8066 (g n : ℕ) : mid g n - AuxNs225 g n = 1 / g := by
  rw [mid, AuxNs225]; ring

theorem aux_eq_lem_10635 (g n : ℕ) : mid g n - AuxNs225 g (n + 1) = -(1 / g) := by
  rw [mid, AuxNs225]; push_cast; ring

theorem aux_eq_lem_14708 (hh : 0 < h) (a : ℕ) : AuxNs225 (2 * m * h) (a * h) = a / m - 1 := by
  have : (h : ℝ) ≠ 0 := by positivity
  rw [AuxNs225]; push_cast
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp; ring

theorem aux_mem_lem_895 (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hg : 0 < 2 * m * h := n.pos
  have hh : 0 < h := Nat.pos_of_mul_pos_left hg
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith [Nat.pos_of_mul_pos_right hg])
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (n : ℝ) = h * (n.divNat : ℕ) + (n % h : ℕ) := by exact_mod_cast (Nat.div_add_mod n h).symm
  have hk : ((n % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt n hh
  have e : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) = (2 * (n % h : ℕ) + 1) / (2 * m * h) := by
    rw [mid, hn]; push_cast; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith

def auxDef_274 (i : Fin 2) (x r : Fin g) : AuxNs2966 g := fun j => if j = i then x else r

@[simp] theorem aux_eq_lem_8993 (i : Fin 2) (x r : Fin g) : auxDef_274 i x r i = x := ite_eq_left rfl

@[simp] theorem aux_eq_lem_4198 (i : Fin 2) (x r : Fin g) : auxDef_274 i x r i.rev = r := by
  fin_cases i <;> rfl

theorem aux_eq_lem_8185 {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) : aux_decl_164 (auxDef_274 i x r) = auxDef_274 i x.divNat r.divNat := by
  funext j
  simp only [aux_decl_164, auxDef_274]
  split_ifs <;> rfl

theorem sum_eq_lem_121 (i : Fin 2) (f : AuxNs2966 g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (auxDef_274 i x r) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun s => (s i.rev, s i), fun p => auxDef_274 i p.2 p.1, fun s => ?_, fun p => ?_⟩ _ _
    fun s => congrArg f ?_
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · simp
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem aux_eq_lem_12932 (s : AuxNs2966 g) (i : Fin 2) : auxDef_13147 s = aux_sym_283 i (mid g (s i)) (mid g (s i.rev)) := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

theorem aux_eq_lem_11076 (e : AuxNs4045 g) : auxDef_2197 e = aux_sym_283 e.1 (AuxNs225 g e.2.1) (mid g e.2.2) := rfl

theorem aux_eq_lem_1379 (s : AuxNs2966 g) (i : Fin 2) (b : Bool) :
    auxDef_2197 (auxDef_7949 s (i, b)) = aux_sym_283 i (AuxNs225 g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> rfl

theorem aux_le_lem_3136 (s : AuxNs2966 g) (j : Fin 2) : |auxDef_13147 s j| ≤ 2 := aux_le_lem_1317 (s j)

theorem aux_le_lem_9949 (e : AuxNs4045 g) (j : Fin 2) : |auxDef_2197 e j| ≤ 2 :=
  aux_le_lem_5448 _ (aux_le_lem_8552 (Nat.lt_succ_iff.1 e.2.1.2)) (aux_le_lem_1317 _) j

theorem aux_lem_31367 (α : AuxNs2966 (2 * m)) (i : Fin 2) (b : Bool) : auxDef_4567 (target α (i, b)) =
    aux_sym_283 i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (α i).pos; omega)
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [auxDef_4567, target, aux_sym_283] <;> field_simp <;> ring

theorem aux_eq_lem_1176 (e : aux_sym_340 (2 * m)) :
    auxDef_4567 (auxDef_7965 e) = aux_sym_283 e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := e.2.2.pos; omega)
  obtain ⟨i, b, r⟩ := e
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [auxDef_4567, auxDef_7965, aux_sym_283] <;> field_simp <;> ring

theorem aux_eq_lem_6079 (e : aux_sym_340 g) : auxDef_2197 (auxDef_172 e) = aux_sym_283 e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast e.2.2.pos.ne'
  obtain ⟨i, b, r⟩ := e
  rw [aux_eq_lem_11076]
  cases b
  · simp [auxDef_172, AuxNs225]
  · simp only [auxDef_172, AuxNs225, ite_true, Fin.val_last, mul_div_cancel_right₀ _ hg]
    norm_num

theorem dist_le_lem_255 (e : aux_sym_340 (2 * m * h)) : dist (auxDef_2197 (auxDef_172 e)) (auxDef_4567 (auxDef_7965 (aux_decl_670 e))) ≤ 1 / m := by
  have aux_sym_6589 := aux_mem_lem_895 e.2.2
  have h_step_44438 : auxDef_4567 (auxDef_7965 (aux_decl_670 e)) = aux_sym_283 e.1 (if e.2.1 then 1 else -1) ((e.2.2.divNat : ℕ) / m - 1) :=
    aux_eq_lem_1176 _
  rw [aux_eq_lem_6079, h_step_44438]
  refine (dist_le_lem_123 ..).trans ?_
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg aux_sym_6589.1]
  exact aux_sym_6589.2

theorem dist_le_lem_149 (s : AuxNs2966 (2 * m * h)) (l : aux_sym_7379) :
    |dist (auxDef_13147 s) (auxDef_4567 (target (aux_decl_164 s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  have hu := aux_mem_lem_895 (s i)
  have aux_sym_6589 := aux_mem_lem_895 (s i.rev)
  rw [aux_eq_lem_12932 s i, aux_lem_31367]
  simp only [aux_decl_164]
  generalize mid _ (s i) = x at *
  generalize mid _ (s i.rev) = y at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = a at *
  generalize (((s i.rev).divNat : ℕ) : ℝ) / m - 1 = β at *
  have hb : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> simp
  generalize (if b then 1 else -1 : ℝ) = σ at *
  have h1 := dist_le_lem_347 i x y (a + σ) β
  have h2 := dist_le_lem_123 i x y (a + σ) β
  have h3 : |(|x - (a + σ)| - 1)| ≤ x - a := by
    rw [← hb, abs_sub_comm x]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [show a + σ - x - σ = -(x - a) by ring, abs_neg, abs_of_nonneg hu.1]
  rw [abs_of_nonneg aux_sym_6589.1] at h2
  rw [abs_le] at h3 ⊢
  have h4 : (2 : ℝ) / m = 1 / m + 1 / m := by ring
  constructor <;> linarith [hu.1, hu.2, aux_sym_6589.1, aux_sym_6589.2]

theorem dist_le_lem_263 (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m)) (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (aux_sym_283 i (AuxNs225 (2 * m * h) (a * h)) (mid (2 * m * h) r)) (auxDef_4567 (target (auxDef_274 i a r.divNat) (i, b))) -
        dist (aux_sym_283 i (AuxNs225 (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (auxDef_4567 (target (auxDef_274 i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left r.pos
  have aux_sym_6589 := aux_mem_lem_895 r
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have aux_sym_3668 : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [aux_lem_31367, aux_eq_lem_14708 hh, aux_eq_lem_14708 hh, aux_eq_lem_8993, aux_eq_lem_4198, Nat.cast_succ, add_div, ← one_div_pow]
  generalize mid _ r = y at *
  generalize ((r.divNat : ℕ) : ℝ) / m - 1 = β at *
  generalize ((a : ℕ) : ℝ) / m = x
  generalize (1 : ℝ) / m = μ at *
  have hsq : (y - β) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ aux_sym_6589.1 aux_sym_6589.2 2
  cases b
  · have e₁ : |x - 1 - (x - 1 + -1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + -1)| = 1 + μ := by rw [abs_of_nonneg] <;> linarith
    have h₁ := dist_le_lem_365 i y β ((by norm_num      : (1 : ℝ) / 2 ≤ 1).trans e₁.ge)
    have h₂ := dist_le_lem_347 i (x + μ - 1) y (x - 1   + -1) β
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have e₁ : |x - 1 - (x - 1 + 1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + 1)| = 1 - μ := by rw [abs_of_nonpos] <;> linarith
    have h₁ := dist_le_lem_347 i (x - 1) y (x - 1 +    1) β
    have h₂ := dist_le_lem_365 i y β ((by linarith     : (1 : ℝ) / 2 ≤ 1 - μ).trans e₂.ge)
    simp only [ite_true]
    linarith

end aux_sym_4249.AuxNs1051.AuxNs2780
