import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero2

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_3620.AuxNs931
open Finset AuxNs6402 AuxNs6402.A Real Matrix
variable {g : ℕ}

def aux_decl_399 (a : ℝ) : ℝ := a * (√(1 + a * a))⁻¹
def aux_decl_131 (a : ℝ) : ℝ := 1 / 3 + a + (1 + a * a) * (√(1 + a * a))⁻¹

theorem aux_lt_lem_1116 (a : ℝ) : 0 < 1 + a * a := by nlinarith [mul_self_nonneg a]
theorem aux_eq_lem_13447 (a : ℝ) : aux_decl_399 a = sin (arctan a) := by rw [sin_arctan, aux_decl_399, sq, div_eq_mul_inv]
theorem exp_eq_lem_11 (a : ℝ) : aux_decl_131 a = 1 / 3 + exp (arsinh a) := by
  rw [exp_arsinh, aux_decl_131, sq, ← div_eq_mul_inv, div_sqrt, add_assoc]

theorem aux_lt_lem_381 (a : ℝ) : |aux_decl_399 a| < 1 := by
  have h := sqrt_pos.2 (aux_lt_lem_1116 a)
  rw [aux_decl_399, ← div_eq_mul_inv, abs_div, abs_of_pos h, div_lt_one h]
  exact lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

theorem aux_eq_lem_1322 {a b : ℝ} (h : aux_decl_399 a = aux_decl_399 b) : a = b := by
  rw [aux_eq_lem_13447, aux_eq_lem_13447, sin_arctan, sin_arctan] at h
  exact arctan_injective (by rw [arctan_eq_arcsin, arctan_eq_arcsin, h])

theorem aux_eq_lem_2678 {c u : ℝ} (h : |u| < c) : ∃ a, c * aux_decl_399 a = u := by
  have c0 := (abs_nonneg u).trans_lt h
  have k : |u / c| < 1 := by rwa [abs_div, abs_of_pos c0, div_lt_one c0]
  rw [abs_lt] at k
  refine ⟨tan (arcsin (u / c)), ?_⟩
  rw [aux_eq_lem_13447, arctan_tan (neg_pi_div_two_lt_arcsin.2 k.1) (arcsin_lt_pi_div_two.2 k.2), sin_arcsin k.1.le k.2.le,
    mul_div_cancel₀ _ c0.ne']

theorem aux_le_lem_4364 {c : ℝ} (h : 0 ≤ c) (a : ℝ) : |c * aux_decl_399 a| ≤ c := by
  rw [abs_mul, abs_of_nonneg h]; exact mul_le_of_le_one_right h (aux_lt_lem_381 a).le

theorem aux_lt_lem_113 (a : ℝ) : 1 / 3 < aux_decl_131 a := by rw [exp_eq_lem_11]; linarith [exp_pos (arsinh a)]
theorem aux_lt_lem_880 (a : ℝ) : 0 < (aux_decl_131 a)⁻¹ ∧ (aux_decl_131 a)⁻¹ < 3 :=
  ⟨inv_pos.2 (by linarith [aux_lt_lem_113 a]), inv_lt_of_inv_lt₀ three_pos (by linarith [aux_lt_lem_113 a])⟩

def aux_sym_10153 (l : AuxStruct232 g) (a : ℝ) : ℝ :=
  l.elim (fun _ => 3 / 4 * aux_decl_399 a) fun p => if p.1.1 = p.1.2 then (aux_decl_131 a)⁻¹ / 2 - 1 else 3 / 4 * aux_decl_399 a
def aux_sym_5702 (x : AuxStruct232 g → ℝ) : AuxStruct232 g → ℝ := fun l => tan (π / 2 * aux_sym_10153 l (x l))

theorem aux_eq_lem_15490 (x : AuxStruct232 g → ℝ) (l : AuxStruct232 g) : aux_sym_5344 (aux_sym_5702 x l) = aux_sym_10153 l (x l) := by
  have h := fun a => (aux_le_lem_4364 (c := 3 / 4) (by norm_num) a).trans_lt (show (3 / 4 : ℝ) < 1 by norm_num)
  refine aux_eq_lem_16363 ?_
  rcases l with p | p
  · exact h _
  · simp only [aux_sym_10153, Sum.elim_inr]
    split_ifs
    exacts [abs_lt.2 ⟨by linarith [(aux_lt_lem_880 (x (.inr p))).1], by linarith [(aux_lt_lem_880 (x (.inr p))).2]⟩, h _]

theorem aux_eq_lem_11986 {x y : AuxStruct232 g → ℝ} (h : aux_sym_5702 x = aux_sym_5702 y) : x = y := funext fun l => by
  have k := (aux_eq_lem_15490 x l).symm.trans (h ▸ aux_eq_lem_15490 y l)
  rcases l with p | p
  · exact aux_eq_lem_1322 (mul_left_cancel₀ (by norm_num) k)
  · simp only [aux_sym_10153, Sum.elim_inr] at k
    split_ifs at k
    · have : aux_decl_131 (x (.inr p)) = aux_decl_131 (y (.inr p)) := inv_injective (by linarith)
      rw [exp_eq_lem_11, exp_eq_lem_11] at this
      exact arsinh_injective (exp_injective (add_left_cancel this))
    · exact aux_eq_lem_1322 (mul_left_cancel₀ (by norm_num) k)

theorem aux_eq_lem_583 (p : AuxNs2322 g) (x : AuxStruct232 g → ℝ) : aux_sym_4166 p (aux_sym_5702 x) = 3 / 4 * aux_decl_399 (x (.inl p)) := aux_eq_lem_15490 x _
theorem aux_eq_lem_4322 {i j : Fin g} (h : i < j) (x : AuxStruct232 g → ℝ) : aux_sym_344 i j (aux_sym_5702 x) = 3 / 4 * aux_decl_399 (x (.inr ⟨(i, j), h.le⟩)) := by
  rw [aux_sym_344, dif_pos h]; exact (aux_eq_lem_15490 x _).trans (if_neg h.ne)
theorem aux_eq_lem_4969 (i : Fin g) (x : AuxStruct232 g → ℝ) : aux_sym_74 i (aux_sym_5702 x) = (aux_decl_131 (x (.inr ⟨(i, i), le_rfl⟩)))⁻¹ := by
  rw [aux_sym_74, dif_pos i.2]
  simp only [aux_eq_lem_15490, aux_sym_10153, Sum.elim_inr, if_true, Fin.eta]
  ring

theorem aux_eq_lem_1923 (t : AuxStruct232 g → ℝ) (i : Fin g) : aux_sym_74 i t * aux_sym_4684 i t = (aux_sym_2758 i t)⁻¹ := by
  rw [aux_sym_4684, aux_eq_lem_1942, mul_inv, mul_left_comm, mul_inv_cancel₀ (aux_le_lem_8845 _ t).1.ne', mul_one]

theorem aux_eq_zero_lem_703 (x : AuxStruct232 g → ℝ) : (∀ i j : Fin g, (i : ℕ) + 1 = j → aux_sym_4684 i (aux_sym_5702 x) ≤ 3 * aux_sym_4684 j (aux_sym_5702 x)) ∧
    ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ aux_sym_4684 i (aux_sym_5702 x) := by
  have k : ∀ j : Fin g, (aux_sym_2758 j (aux_sym_5702 x))⁻¹ ≤ 3 * aux_sym_4684 j (aux_sym_5702 x) := fun j => by
    rw [← aux_eq_lem_1923, aux_eq_lem_4969]; exact mul_le_mul_of_nonneg_right (aux_lt_lem_880 _).2.le ((aux_sym_10741 _).pos j).le
  refine ⟨fun i j h => by have := k j; rwa [← h] at this, fun i h => ?_⟩
  have := k i
  rw [h, show aux_sym_2758 0 (aux_sym_5702 x) = 1 from rfl, inv_one] at this
  linarith

theorem aux_le_lem_2629 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : AuxNs2322 g → ℝ) (hX : ∀ p, |X p| < 3 / 4)
    (n1 : ∀ i, ν i i = 1) (aux_sym_6544 : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |aux_decl_142 Y i j - d i * ν i j| ≤ η) :
    ∃ x, (∀ p, aux_sym_4166 p (aux_sym_5702 x) = X p) ∧ ∀ i j, i ≤ j → aux_sym_3429 i j (aux_sym_5702 x) = Y i j := by
  obtain ⟨t, a1, a2, a3⟩ := aux_le_lem_10317 X (fun p => (hX p).trans (by norm_num)) n1 aux_sym_6544 d0 d1 d2 hη h
  have w : ∀ i, d i - η ≤ aux_sym_4684 i t ∧ aux_sym_4684 i t ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1, ← a2] at this
    constructor <;> linarith [this.1, this.2]
  have k : ∀ l, ∃ a, aux_sym_10153 l a = aux_sym_5344 (t l) := by
    rintro (p | ⟨⟨i, j⟩, hij⟩)
    · exact aux_eq_lem_2678 (show |aux_sym_4166 p t| < _ from a1 p ▸ hX p)
    rcases hij.eq_or_lt with e | l
    · obtain rfl : i = j := e
      have aux_sym_1252 : aux_sym_74 i t < 3 := lt_of_mul_lt_mul_right (a := aux_sym_4684 i t) (by
        rw [aux_eq_lem_1923]
        obtain ⟨_ | k, hk⟩ := i
        · rw [show aux_sym_2758 _ t = 1 from rfl, inv_one]; linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]
        · have hk' := Nat.lt_of_succ_lt hk
          change aux_sym_4684 ⟨k, hk'⟩ t < _
          linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩])
        ((aux_sym_10741 t).pos i).le
      have aux_sym_8663 : 0 < (aux_sym_74 i t)⁻¹ - 1 / 3 := by rw [sub_pos, one_div]; exact inv_strictAnti₀ (aux_le_lem_8845 _ t).1 aux_sym_1252
      refine ⟨sinh (log ((aux_sym_74 i t)⁻¹ - 1 / 3)), ?_⟩
      simp only [aux_sym_10153, Sum.elim_inr, if_true]
      rw [exp_eq_lem_11, arsinh_sinh, exp_log aux_sym_8663, add_sub_cancel, inv_inv, aux_sym_74, dif_pos i.2]
      ring
    · have l : i < j := l
      have e := aux_eq_lem_13310 (aux_sym_3790 t) (aux_sym_10741 t).pos (fun i j l => (a3 i j l).symm) i j hij
      have b := abs_sub_abs_le_abs_sub (aux_decl_142 Y i j) (d i * ν i j)
      have c := h i j hij
      rw [e] at b c
      rw [abs_mul, abs_mul, abs_of_pos (d0 i), abs_of_pos ((aux_sym_10741 t).pos i)] at b
      have : |aux_sym_344 i j t| < 3 / 4 := lt_of_mul_lt_mul_left (a := aux_sym_4684 i t) (by
        linarith [(w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (aux_sym_6544 i j l) (d0 i).le]) ((aux_sym_10741 t).pos i).le
      rw [aux_sym_344, dif_pos l] at this
      simp only [aux_sym_10153, Sum.elim_inr, if_neg l.ne]
      exact aux_eq_lem_2678 this
  choose x hx using k
  obtain rfl : aux_sym_5702 x = t := funext fun l => aux_eq_lem_8749 ((aux_eq_lem_15490 x l).trans (hx l))
  exact ⟨x, a1, a3⟩

theorem le_of_matrix_sum_lem_2 {Y : Matrix (Fin g) (Fin g) ℝ} {N ε : ℝ} (aux_sym_3759 : 0 < N) (h1 : ∀ i, 1 < N * Y i i)
    (h2 : ∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, Y i i * m i ^ 2 < N * (m ⬝ᵥ Y *ᵥ m)) {m : Fin g → ℝ} (h : ∀ i, |(Y *ᵥ m) i| ≤ ε)
    (i : Fin g) : |m i| ≤ N ^ 2 * (g * ε) := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun j => |m j|) ⟨i, mem_univ i⟩
  have e0 := (abs_nonneg _).trans (h i)
  refine (ha i (mem_univ i)).trans ?_
  rcases eq_or_ne (m a) 0 with z | z
  · rw [z, abs_zero]; positivity
  have aux_sym_5336 := h2 m fun e => z (congrFun e a)
  have aux_sym_5555 := single_le_sum (f := fun i => Y i i * m i ^ 2) (fun i _ => mul_nonneg
    ((mul_pos_iff_of_pos_left aux_sym_3759).1 (one_pos.trans (h1 i))).le (sq_nonneg _)) (mem_univ a)
  have aux_sym_3657 : m ⬝ᵥ Y *ᵥ m ≤ g * (|m a| * ε) := (le_abs_self _).trans (sum_le_of_finset_lem_57 univ (by positivity) fun j _ =>
    (abs_mul _ _).trans_le (mul_le_mul (ha j (mem_univ j)) (h j) (abs_nonneg _) (abs_nonneg _)))
  have aux_sym_9236 := mul_le_mul_of_nonneg_left ((aux_sym_5555.trans aux_sym_5336.le).trans (mul_le_mul_of_nonneg_left aux_sym_3657 aux_sym_3759.le)) aux_sym_3759.le
  have aux_sym_4183 := mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg (m a))
  rw [← sq_abs] at aux_sym_9236 aux_sym_4183
  exact le_of_mul_le_mul_left (by linarith) (abs_pos.2 z)

section
variable {ι : Type} {L : List (aux_sym_6047 ι)} (hL : ∀ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) ∈ L)
include hL

theorem aux_mem_lem_1511 (c : ℝ) (l : ι) : (fun x => c * aux_decl_399 (x l)) ∈ W L ^ 2 :=
  Submodule.smul_mem _ c (A.aux_mem_lem_20 ((pow_one (W L)).ge (aux_lem_6079 l)) (aux_sym_3055 (hL l)))

theorem aux_mem_lem_1351 (l : ι) : (fun x => aux_decl_131 (x l)) ∈ W L ^ 3 :=
  have c := (pow_one (W L)).ge (aux_lem_6079 l)
  add_mem (add_mem (aux_sym_3826 _) (up (by norm_num) c)) (A.aux_mem_lem_20 (add_mem (aux_sym_3826 1) (A.aux_mem_lem_20 c c)) (aux_sym_3055 (hL l)))

theorem aux_mem_lem_693 (e : AuxStruct232 g → ι) (i j : Fin g) : (fun x => aux_sym_3429 i j (aux_sym_5702 (x ∘ e))) ∈ W L ^ (3 * g + 2 + 2) := by
  have a : ∀ i j, (fun x => aux_sym_344 i j (aux_sym_5702 (x ∘ e))) ∈ W L ^ 2 := fun i j => by
    by_cases h : i < j
    · simp only [aux_eq_lem_4322 h]; exact aux_mem_lem_1511 hL _ _
    · rw [aux_sym_344, dif_neg h]; exact aux_sym_3826 _
  have b : ∀ k ≤ g, (fun x => (aux_sym_2758 k (aux_sym_5702 (x ∘ e)))⁻¹) ∈ W L ^ (3 * k) := fun k hk => by
    induction k with
    | zero => exact aux_sym_3826 (1 : ℝ)⁻¹
    | succ k ih =>
      simp only [aux_eq_lem_1942, mul_inv, aux_eq_lem_4969 ⟨k, hk⟩, inv_inv]
      exact A.aux_mem_lem_20 (ih (Nat.le_of_succ_le hk)) (aux_mem_lem_1351 hL _)
  have c : (fun x => aux_sym_3429 i j (aux_sym_5702 (x ∘ e))) =
      ∑ k : Fin g, (fun x => (aux_sym_2758 (k + 1) (aux_sym_5702 (x ∘ e)))⁻¹) * (fun x => aux_sym_344 k i (aux_sym_5702 (x ∘ e))) * fun x => aux_sym_344 k j (aux_sym_5702 (x ∘ e)) :=
    funext fun x => by simp [aux_sym_3429, aux_sym_7256, aux_sym_4684]
  rw [c]
  exact sum_mem fun k _ => A.aux_mem_lem_20 (A.aux_mem_lem_20 (up (Nat.mul_le_mul_left 3 k.2) (b _ k.2)) (a k i)) (a k j)

theorem aux_lem_18165 [Fintype ι] [DecidableEq ι] (h : ∀ f ∈ L, ∃ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) = f) : listDef_44 4 L := by
  intro f hf
  obtain ⟨l, rfl⟩ := h f hf
  have p := fun a => (sqrt_pos.2 (aux_lt_lem_1116 a)).ne'
  refine ⟨fun k => (ContDiff.sqrt (by fun_prop) fun x => (aux_lt_lem_1116 _).ne').inv fun x => p _, fun j => ?_⟩
  have d : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (√(1 + a * a))⁻¹)
      (-(a * ((√(1 + a * a))⁻¹ * ((√(1 + a * a))⁻¹ * (√(1 + a * a))⁻¹)))) a := fun a =>
    (((((hasDerivAt_id' a).fun_mul (hasDerivAt_id' a)).const_add 1).sqrt (aux_lt_lem_1116 a).ne').fun_inv (p a)).congr_deriv (by
      have := p a
      field_simp
      ring)
  have w := aux_sym_3055 (hL l)
  refine Set.mem_of_eq_of_mem (funext fun x => (deriv_eq_lem_11 (u := fun x => x l) (differentiableAt_apply l x) (d (x l)) _).trans
    (congrArg _ (DFunLike.congr_fun (hasFDerivAt_apply l x).fderiv _))) ?_
  exact A.aux_mem_lem_20 (D' := 0) (neg_mem (A.aux_mem_lem_20 ((pow_one (W L)).ge (aux_lem_6079 l)) (A.aux_mem_lem_20 w (A.aux_mem_lem_20 w w)))) (aux_sym_3826 _)
end

end aux_sym_3620.AuxNs931
