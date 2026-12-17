module

public import Proofs.Topology.FilterDistFinset2

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs1051.AuxNs2780

noncomputable def aux_sym_283 (i : Fin 2) (x y : ℝ) : AuxNs119 := WithLp.toLp 2 fun j => if j = i then x else y

theorem aux_le_lem_5448 (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) :
    |aux_sym_283 i x y j| ≤ 2 := by
  simp only [aux_sym_283, PiLp.toLp_apply]; split_ifs <;> assumption

theorem aux_eq_lem_1248 (i : Fin 2) (x x' y : ℝ) :
    |aux_sym_283 i x y 0 - aux_sym_283 i x' y 0| + |aux_sym_283 i x y 1 - aux_sym_283 i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [aux_sym_283]

theorem aux_sym_9312 (i : Fin 2) (x y x' y' : ℝ) :
    dist (aux_sym_283 i x y) (aux_sym_283 i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [aux_sym_283, Real.dist_eq, sq_abs, add_comm]

theorem dist_le_lem_347 (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (aux_sym_283 i x y) (aux_sym_283 i x' y') := by
  rw [aux_sym_9312]; exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem dist_le_lem_123 (i : Fin 2) (x y x' y' : ℝ) :
    dist (aux_sym_283 i x y) (aux_sym_283 i x' y') ≤ |x - x'| + |y - y'| := by
  rw [aux_sym_9312, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), sq_abs (y - y'), abs_nonneg (x - x'), abs_nonneg (y - y'),
    mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem dist_le_lem_365 (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (aux_sym_283 i x y) (aux_sym_283 i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [aux_sym_9312, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (y - y')),
    sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def AuxNs225 (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem aux_le_lem_8552 {n : ℕ} (hn : n ≤ g) : |AuxNs225 g n| ≤ 2 := by
  have : (n : ℝ) ≤ g := by exact_mod_cast hn
  have : 2 * (n : ℝ) / g ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [AuxNs225, abs_le]; constructor <;> linarith [show 0 ≤ 2 * (n : ℝ) / g by positivity]

theorem aux_le_lem_1317 (n : Fin g) : |mid g n| ≤ 2 := by
  have : ((n : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast n.isLt
  have : (2 * ((n : ℕ) : ℝ) + 1) / g ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [mid, abs_le]; constructor <;> linarith [show 0 ≤ (2 * ((n : ℕ) : ℝ) + 1) / g by positivity]

theorem aux_eq_lem_8066 (g n : ℕ) : mid g n - AuxNs225 g n = 1 / g := by
  simp only [mid, AuxNs225]; ring

theorem aux_eq_lem_10635 (g n : ℕ) : mid g n - AuxNs225 g (n + 1) = -(1 / g) := by
  simp only [mid, AuxNs225]; push_cast; ring

theorem aux_eq_lem_14708 (hh : 0 < h) (a : ℕ) : AuxNs225 (2 * m * h) (a * h) = a / m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [AuxNs225]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  simp only [AuxNs225]; push_cast; field_simp; ring

theorem aux_mem_lem_895 (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hpos := n.pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hd : ((n : ℕ) : ℝ) = h * (n.divNat : ℕ) + ((n : ℕ) % h : ℕ) := by
    rw [Fin.coe_divNat]; exact_mod_cast (Nat.div_add_mod _ _).symm
  have hr : (((n : ℕ) % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt _ hh
  have h_step_53201 : (0 : ℝ) < m := by exact_mod_cast hm
  have h_step_10149 : (0 : ℝ) < h := by exact_mod_cast hh
  have key : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) =
      (2 * (((n : ℕ) % h : ℕ) : ℝ) + 1) / (2 * m * h) := by
    rw [mid, hd]; push_cast; field_simp; ring
  rw [key, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) h_step_53201]
  nlinarith [mul_le_mul_of_nonneg_left hr h_step_53201.le]

def auxDef_274 (i : Fin 2) (x r : Fin g) : AuxNs2966 g := fun j => if j = i then x else r

@[simp] theorem aux_eq_lem_8993 (i : Fin 2) (x r : Fin g) : auxDef_274 i x r i = x := by
  simp [auxDef_274]

@[simp] theorem aux_eq_lem_4198 (i : Fin 2) (x r : Fin g) : auxDef_274 i x r i.rev = r := by
  fin_cases i <;> rfl

theorem aux_eq_lem_8185 {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) :
    aux_decl_164 (auxDef_274 i x r) = auxDef_274 i x.divNat r.divNat := by
  funext j; simp only [aux_decl_164, auxDef_274]; split_ifs <;> rfl

theorem sum_eq_lem_121 (i : Fin 2) (f : AuxNs2966 g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (auxDef_274 i x r) := by
  have hs : ∀ s : AuxNs2966 g, auxDef_274 i (s i) (s i.rev) = s := fun s => by
    funext j; fin_cases i <;> fin_cases j <;> rfl
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun s : AuxNs2966 g => (s i.rev, s i), fun p => auxDef_274 i p.2 p.1, hs,
    fun p => by simp⟩ _ _ fun s => congrArg f (hs s).symm

theorem aux_eq_lem_12932 (s : AuxNs2966 g) (i : Fin 2) :
    auxDef_13147 s = aux_sym_283 i (mid g (s i)) (mid g (s i.rev)) := by
  simp only [auxDef_13147, aux_sym_283, mid]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> simp

theorem aux_eq_lem_11076 (e : AuxNs4045 g) : auxDef_2197 e = aux_sym_283 e.1 (AuxNs225 g e.2.1) (mid g e.2.2) := rfl

theorem aux_eq_lem_1379 (s : AuxNs2966 g) (i : Fin 2) (b : Bool) :
    auxDef_2197 (auxDef_7949 s (i, b)) = aux_sym_283 i (AuxNs225 g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> simp [aux_eq_lem_11076, auxDef_7949]

theorem aux_le_lem_3136 (s : AuxNs2966 g) (j : Fin 2) : |auxDef_13147 s j| ≤ 2 :=
  aux_le_lem_1317 (s j)

theorem aux_le_lem_9949 (e : AuxNs4045 g) (j : Fin 2) : |auxDef_2197 e j| ≤ 2 := by
  rw [aux_eq_lem_11076]
  exact aux_le_lem_5448 _ (aux_le_lem_8552 (Nat.lt_succ_iff.mp e.2.1.isLt)) (aux_le_lem_1317 _) j

theorem aux_lem_31367 (α : AuxNs2966 (2 * m)) (i : Fin 2) (b : Bool) : auxDef_4567 (target α (i, b)) =
    aux_sym_283 i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (α 0).pos; omega)
  simp only [auxDef_4567, aux_sym_283, target]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem aux_eq_lem_1176 (e : aux_sym_340 (2 * m)) :
    auxDef_4567 (auxDef_7965 e) = aux_sym_283 e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  obtain ⟨i, b, r⟩ := e
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := r.pos; omega)
  simp only [auxDef_4567, aux_sym_283, auxDef_7965]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem aux_eq_lem_6079 (e : aux_sym_340 g) :
    auxDef_2197 (auxDef_172 e) = aux_sym_283 e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  obtain ⟨i, b, r⟩ := e
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  rw [aux_eq_lem_11076]
  cases b <;> simp [auxDef_172, AuxNs225, mul_div_assoc, hg] <;> norm_num

theorem dist_le_lem_255 (e : aux_sym_340 (2 * m * h)) :
    dist (auxDef_2197 (auxDef_172 e)) (auxDef_4567 (auxDef_7965 (aux_decl_670 e))) ≤ 1 / m := by
  obtain ⟨i, b, r⟩ := e
  rw [aux_eq_lem_6079, aux_eq_lem_1176]
  refine (dist_le_lem_123 _ _ _ _ _).trans ?_
  have := aux_mem_lem_895 r
  have key : |mid (2 * m * h) r - (((r.divNat : ℕ) : ℝ) / m - 1)| ≤ 1 / m := by
    rw [abs_of_nonneg this.1]; exact this.2
  cases b <;> simpa [aux_decl_670] using key

theorem dist_le_lem_149 (s : AuxNs2966 (2 * m * h)) (l : aux_sym_7379) :
    |dist (auxDef_13147 s) (auxDef_4567 (target (aux_decl_164 s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  obtain ⟨hu0, hu1⟩ := aux_mem_lem_895 (s i)
  obtain ⟨aux_sym_10642, hv1⟩ := aux_mem_lem_895 (s i.rev)
  have hσ : (if b then 1 else -1 : ℝ) = 1 ∨ (if b then 1 else -1 : ℝ) = -1 := by cases b <;> simp
  rw [aux_eq_lem_12932 s i, aux_lem_31367, abs_le]
  simp only [aux_decl_164]
  generalize (if b then 1 else -1 : ℝ) = σ at *
  generalize mid (2 * m * h) (s i) = x at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = x' at *
  have : 2 / (m : ℝ) = 2 * (1 / m) := by ring
  refine ⟨le_trans ?_ (sub_le_sub_right (dist_le_lem_347 ..) 1),
    (sub_le_sub_right (dist_le_lem_123 ..) 1).trans ?_⟩ <;> try rw [abs_of_nonneg aux_sym_10642]
  all_goals rcases abs_cases (x - (x' + σ)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;>
    rcases hσ with rfl | rfl <;> linarith

theorem dist_le_lem_263 (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m))
    (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (aux_sym_283 i (AuxNs225 (2 * m * h) (a * h)) (mid (2 * m * h) r))
          (auxDef_4567 (target (auxDef_274 i a r.divNat) (i, b))) -
        dist (aux_sym_283 i (AuxNs225 (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (auxDef_4567 (target (auxDef_274 i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by have := r.pos; simp [h0] at this
  have hμ : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  have hμ0 : 0 ≤ 1 / (m : ℝ) := by positivity
  obtain ⟨aux_sym_10642, hv1⟩ := aux_mem_lem_895 r
  have hsq := pow_le_pow_left₀ aux_sym_10642 hv1 2
  rw [aux_eq_lem_14708 hh, aux_eq_lem_14708 hh, aux_lem_31367, aux_eq_lem_8993, aux_eq_lem_4198, Nat.cast_succ, add_div,
    add_sub_right_comm, ← one_div_pow]
  generalize 1 / (m : ℝ) = μ at *
  generalize ((a : ℕ) : ℝ) / m - 1 = x
  cases b
  · rw [if_neg Bool.false_ne_true, neg_one_mul, neg_sub]
    refine le_trans ?_ (sub_le_sub (dist_le_lem_347 ..) (dist_le_lem_365 _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, sub_neg_eq_add, neg_neg, abs_one,
        abs_of_nonneg (by linarith : 0 ≤ μ + 1)] <;> linarith
  · rw [if_pos rfl, one_mul]
    refine le_trans ?_ (sub_le_sub (dist_le_lem_347 ..) (dist_le_lem_365 _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg, abs_one, abs_sub_comm μ 1,
        abs_of_nonneg (by linarith : 0 ≤ 1 - μ)] <;> linarith

end aux_sym_4249.AuxNs1051.AuxNs2780
