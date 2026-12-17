import Proofs.Matrix.MatrixDetComplex20
import Proofs.MvPolynomial.MvpolyMatrixDet102
import Proofs.Matrix.MatrixSubmoduleDeriv
import Proofs.Matrix.MatrixComplexFinsetEq15

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace AuxNs893.C.aux_sym_8136
open aux_sym_9078 aux_sym_3620 aux_sym_3620.AuxNs931 Matrix Complex Finset
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184)
open aux_sym_2832 (aux_sym_10858 aux_sym_358 aux_sym_5578 aux_sym_4028 aux_sym_9323)
open AuxNs3713 (aux_eq_lem_13595)
variable {g r : ℕ}

def aux_sym_6869 (τ : aux_sym_3628 g) (z : Matrix (Fin g) (Fin r) ℂ) (w : aux_sym_3628 r) : aux_sym_3628 (g + r) :=
  (fromBlocks τ z zᵀ w).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem eq_of_matrix_complex_lem_92 (τ : aux_sym_3628 g) (z : Matrix (Fin g) (Fin r) ℂ) (w : aux_sym_3628 r) :
    aux_sym_358 (aux_sym_6869 τ z w) = τ ∧ aux_sym_5578 (aux_sym_6869 τ z w) = z ∧ aux_sym_9191 (aux_sym_6869 τ z w) = w :=
  ⟨by ext i j; simp [aux_sym_358, aux_sym_6869], by ext i j; simp [aux_sym_5578, aux_sym_6869], by ext i j; simp [aux_sym_9191, aux_sym_6869]⟩

theorem aux_eq_lem_16168 {T : aux_sym_3628 (g + r)} (h : T.IsSymm) : aux_sym_6869 (aux_sym_358 T) (aux_sym_5578 T) (aux_sym_9191 T) = T := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [aux_sym_6869, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  exacts [rfl, rfl, h.apply _ _, rfl]

theorem of_matrix_complex_lem_107 {X : Type} {P : (X → ℂ) → Prop} {τ : X → aux_sym_3628 g} {z : X → Matrix (Fin g) (Fin r) ℂ} {w : X → aux_sym_3628 r}
    (h1 : ∀ i j, P fun x => τ x i j) (h2 : ∀ i j, P fun x => z x i j) (h3 : ∀ i j, P fun x => w x i j) (i j : Fin (g + r)) :
    P fun x => aux_sym_6869 (τ x) (z x) (w x) i j := by
  simp only [aux_sym_6869, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  exacts [h1 _ _, h2 _ _, h2 _ _, h3 _ _]

theorem aux_eq_lem_6860 {u v : complexDef_360 g} (e : sym u = sym v) : u = v :=
  funext fun p => (aux_lem_19690 _ p.2).symm.trans ((congrFun₂ e _ _).trans (aux_lem_19690 _ p.2))
theorem aux_lem_5282 (v : complexDef_360 g) : (sym v).IsSymm := IsSymm.ext fun _ _ => aux_eq_lem_7464 _ _ _
theorem aux_mem_lem_2576 (t : AuxNs931.AuxStruct232 g → ℝ) : aux_sym_178 t ∈ aux_sym_6687 g := (le_of_dist_lem_4 (Metric.mem_closedBall_self (by positivity))).1

theorem aux_le_lem_10267 {A : Matrix (Fin g) (Fin g) ℝ} {B : Matrix (Fin g) (Fin r) ℝ} {a : ℝ} (hA : ∀ i j, |A i j| ≤ a)
    (hB : ∀ i j, |B i j| ≤ 1) (i : Fin g) (j : Fin r) : |(A * B) i j| ≤ g * a :=
  sum_le_of_finset_lem_57 univ ((abs_nonneg _).trans (hA i i)) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (hB k j)).trans (hA i k))

theorem aux_sym_3958 {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g) {A : Matrix (Fin g) (Fin r) ℝ} {ε : ℝ} (h : ∀ i j, |((sym v).map im * A) i j| ≤ ε)
    (i : Fin g) (j : Fin r) : |A i j| ≤ (aux_sym_6 g : ℝ) ^ 2 * (g * ε) :=
  le_of_matrix_sum_lem_2 (Y := (sym v).map im) (m := fun i => A i j) (by linarith [(aux_le_lem_477 g).2.2.2]) aux_sym_6589.1 aux_sym_6589.2.2.1 (fun i => h i j) i

abbrev auxDef_5474 (g r : ℕ) := AuxNs931.AuxStruct232 g ⊕ ((Fin g × Fin r) ⊕ Fin g × Fin r) ⊕ AuxNs931.AuxStruct232 r
def aux_sym_5955 (x : auxDef_5474 g r → ℝ) : complexDef_360 g := aux_sym_178 (aux_sym_5702 (x ∘ .inl))
def aux_decl_274 (x : auxDef_5474 g r → ℝ) : Matrix (Fin g) (Fin r) ℝ := of fun i j => 3 / 2 * aux_decl_399 (x (.inr (.inl (.inr (i, j)))))
def aux_sym_364 (x : auxDef_5474 g r → ℝ) : Matrix (Fin g) (Fin r) ℂ :=
  of fun i j => ⟨(g + 2) ^ 2 * aux_decl_399 (x (.inr (.inl (.inl (i, j))))), ((sym (aux_sym_5955 x)).map im * aux_decl_274 x) i j⟩
def aux_sym_5312 (x : auxDef_5474 g r → ℝ) : complexDef_360 r := fun p => ⟨(g + 2) ^ 2 * aux_decl_399 (x (.inr (.inr (.inl p)))), x (.inr (.inr (.inr p)))⟩
def aux_sym_6546 (x : auxDef_5474 g r → ℝ) : aux_sym_3628 (g + r) := aux_sym_6869 (sym (aux_sym_5955 x)) (aux_sym_364 x) (sym (aux_sym_5312 x))

theorem aux_le_lem_8247 (i j : Fin g) (x : auxDef_5474 g r → ℝ) : |(sym (aux_sym_5955 x) i j).re| ≤ 3 / 4 :=
  of_complex_lem_711 (P := fun f => ∀ x, |(f x).re| ≤ 3 / 4) (w := aux_sym_5955) (fun p x => by
    simp only [aux_sym_5955, aux_eq_lem_2150, aux_eq_lem_583]; exact aux_le_lem_4364 (by norm_num) _) i j x

theorem aux_sym_3409 (x : auxDef_5474 g r → ℝ) : aux_sym_8115 (aux_sym_6546 x) := by
  obtain ⟨e1, e2, -⟩ := eq_of_matrix_complex_lem_92 (sym (aux_sym_5955 x)) (aux_sym_364 x) (sym (aux_sym_5312 x))
  have aux_sym_6713 : (0 : ℝ) ≤ g := g.cast_nonneg
  have a1 : ∀ i j (x : auxDef_5474 g r → ℝ), |(aux_sym_364 x i j).re| ≤ (g + 2 : ℝ) ^ 2 := fun i j x =>
    aux_le_lem_4364 (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inl (.inl (i, j)))))
  have a2 := of_complex_lem_711 (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (w := aux_sym_5312 (g := g) (r := r)) fun p x =>
    aux_le_lem_4364 (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inr (.inl p))))
  have a3 := of_matrix_complex_lem_107 (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (τ := fun x => sym (aux_sym_5955 x)) (z := aux_sym_364)
    (w := fun x => sym (aux_sym_5312 x)) (fun i j x => (aux_le_lem_8247 i j x).trans (by nlinarith)) a1 a2
  have aux_sym_6438 : (aux_sym_364 x).map im = (sym (aux_sym_5955 x)).map im * aux_decl_274 x := Matrix.ext fun _ _ => rfl
  have aux_sym_6135 : (fromBlocks (sym (aux_sym_5955 x)) (aux_sym_364 x) (aux_sym_364 x)ᵀ (sym (aux_sym_5312 x))).IsSymm := .fromBlocks (aux_lem_5282 _) rfl (aux_lem_5282 _)
  refine ⟨aux_sym_6135.submatrix _, ?_, fun i j => a3 i j x, aux_decl_274 x,
    fun i j => aux_le_lem_4364 (by norm_num) (x (.inr (.inl (.inr (i, j))))), by rw [aux_sym_6546, e1, e2, aux_sym_6438]⟩
  rw [aux_sym_6546, e1]
  refine ⟨aux_lem_5282 _, fun i j => aux_le_lem_8247 i j x, of fun a b => aux_sym_344 a b (aux_sym_5702 (x ∘ .inl)), fun k => aux_sym_4684 k (aux_sym_5702 (x ∘ .inl)),
    (aux_sym_3790 _).one, (aux_sym_3790 _).zero, fun i j l => ?_, (aux_sym_10741 _).pos, (aux_eq_zero_lem_703 _).1, (aux_eq_zero_lem_703 _).2, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, aux_eq_lem_4322 l]; exact aux_le_lem_4364 (by norm_num) _
  · rw [eq_of_matrix_lem_559]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_dist_lem_16 (Metric.mem_closedBall_self le_rfl) i j))

theorem inj {x y : auxDef_5474 g r → ℝ} (e : aux_sym_6546 x = aux_sym_6546 y) : x = y := by
  obtain ⟨a1, a2, a3⟩ := eq_of_matrix_complex_lem_92 (sym (aux_sym_5955 x)) (aux_sym_364 x) (sym (aux_sym_5312 x))
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := eq_of_matrix_complex_lem_92 (sym (aux_sym_5955 y)) (aux_sym_364 y) (sym (aux_sym_5312 y))
  have e1 : aux_sym_5955 x = aux_sym_5955 y := aux_eq_lem_6860 (a1.symm.trans ((congrArg aux_sym_358 e).trans aux_sym_8407))
  have e2 : aux_sym_364 x = aux_sym_364 y := a2.symm.trans ((congrArg aux_sym_5578 e).trans aux_sym_6691)
  have aux_sym_7858 : aux_sym_5312 x = aux_sym_5312 y := aux_eq_lem_6860 (a3.symm.trans ((congrArg aux_sym_9191 e).trans aux_sym_5404))
  have c : (g + 2 : ℝ) ^ 2 ≠ 0 := by positivity
  funext l
  rcases l with l | (p | p) | p | p
  · exact congrFun (aux_eq_lem_11986 (aux_eq_lem_13197 (fun p => (aux_eq_lem_2150 _ p).symm.trans ((congrArg re (congrFun e1 p)).trans (aux_eq_lem_2150 _ p)))
      fun i j h => (aux_eq_lem_1973 _ ⟨(i, j), h⟩).symm.trans ((congrArg im (congrFun e1 _)).trans (aux_eq_lem_1973 _ ⟨(i, j), h⟩)))) l
  · exact aux_eq_lem_1322 (mul_left_cancel₀ c (congrArg re (congrFun₂ e2 p.1 p.2)))
  · have k := aux_sym_3958 (aux_mem_lem_2576 (aux_sym_5702 (y ∘ .inl))) (A := aux_decl_274 x - aux_decl_274 y) (ε := 0) (fun i j => by
      have : ((sym (aux_sym_5955 x)).map im * aux_decl_274 x) i j = ((sym (aux_sym_5955 y)).map im * aux_decl_274 y) i j := congrArg im (congrFun₂ e2 i j)
      rw [e1, aux_sym_5955] at this
      rw [Matrix.mul_sub, Matrix.sub_apply, this, sub_self, abs_zero]) p.1 p.2
    rw [mul_zero, mul_zero, abs_nonpos_iff, Matrix.sub_apply, sub_eq_zero] at k
    exact aux_eq_lem_1322 (mul_left_cancel₀ (show (3 / 2 : ℝ) ≠ 0 by norm_num) k)
  · exact aux_eq_lem_1322 (mul_left_cancel₀ c (congrArg re (congrFun aux_sym_7858 p)))
  · exact congrArg im (congrFun aux_sym_7858 p)

theorem aux_sym_1733 {L : List (AuxNs6402.aux_sym_6047 (auxDef_5474 g r))} (hL : ∀ l, (fun x : auxDef_5474 g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ L) (i j : Fin (g + r)) :
    aux_sym_5576 L (3 * g + 9) fun x => aux_sym_6546 x i j := by
  have a := of_complex_lem_711 (P := aux_sym_5576 L (3 * g + 2 + 2)) (w := aux_sym_5955) fun p =>
    ⟨by simp only [aux_sym_5955, aux_eq_lem_2150, aux_eq_lem_583]; exact AuxNs6402.A.up (by omega) (aux_mem_lem_1511 hL _ (.inl (.inl p))),
      by simp only [aux_sym_5955, aux_eq_lem_1973]; exact aux_mem_lem_693 hL _ _ _⟩
  refine of_matrix_complex_lem_107 (fun i j => aux_lem_31096 (a i j) (by omega)) (fun i j => ⟨AuxNs6402.A.up (by omega) (aux_mem_lem_1511 hL _ _), ?_⟩)
    (of_complex_lem_711 (w := aux_sym_5312) fun p => ⟨AuxNs6402.A.up (by omega) (aux_mem_lem_1511 hL _ _),
      AuxNs6402.A.up (by omega) ((pow_one (AuxNs6402.W L)).ge (AuxNs6402.A.aux_lem_6079 _))⟩) i j
  have e : (fun x => (aux_sym_364 x i j).im) =
      ∑ k, (fun x => (sym (aux_sym_5955 x) i k).im) * fun x : auxDef_5474 g r → ℝ => 3 / 2 * aux_decl_399 (x (.inr (.inl (.inr (k, j))))) :=
    funext fun x => by rw [Finset.sum_apply]; exact Matrix.mul_apply
  rw [e]
  exact sum_mem fun k _ => AuxNs6402.A.up (by omega) (AuxNs6402.A.aux_mem_lem_20 (a i k).2 (aux_mem_lem_1511 hL _ _))

theorem aux_le_lem_4921 {T : aux_sym_3628 (g + r)} (h : auxDef_5027 T) : (∀ i j, |(aux_sym_5578 T i j).re| ≤ g + 1) ∧ ∀ i j, |(aux_sym_9191 T i j).re| ≤ 1 + g * (g + 1) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have a : ∀ i j, |(aux_sym_5578 T i j).re| ≤ g + 1 := fun i j => by
    have aux_sym_5336 : |(aux_sym_5578 T i j).re - ((aux_sym_358 T).map re * (((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im)) i j| ≤ 1 := h2 (.inl i) j
    have aux_sym_5555 := aux_le_lem_10267 (A := (aux_sym_358 T).map re) (B := ((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im) (a := 1)
      (fun i j => (h1.2.1 i j).trans (by norm_num)) (fun i j => (abs_neg _).ge.trans (h2 (.inr i) j)) i j
    linarith [abs_sub_abs_le_abs_sub (aux_sym_5578 T i j).re (((aux_sym_358 T).map re * (((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im)) i j)]
  refine ⟨a, fun i j => ?_⟩
  have b : ∀ i j, |∑ k, aux_sym_4028 T (.inr k) i * (aux_sym_5578 T k j).re| ≤ g * (g + 1) := fun i j => sum_le_of_finset_lem_57 univ (by positivity) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h2 _ _)).trans (a _ _))
  have e : aux_sym_9323 T i j = aux_sym_9191 T i j + ((2⁻¹ : ℝ) : ℂ) *
      (∑ k, (aux_sym_4028 T (.inr k) i : ℂ) * aux_sym_5578 T k j + ∑ k, (aux_sym_4028 T (.inr k) j : ℂ) * aux_sym_5578 T k i) := by
    rw [ofReal_inv, ofReal_ofNat]
    simp only [aux_sym_9323, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, mul_comm (aux_sym_5578 T _ i)]
    rfl
  have k := h3 i j
  simp only [e, add_re, re_ofReal_mul, re_sum, abs_le] at k
  rw [abs_le]
  constructor <;> linarith [k.1, k.2, (abs_le.1 (b i j)).1, (abs_le.1 (b i j)).2, (abs_le.1 (b j i)).1, (abs_le.1 (b j i)).2]

theorem aux_lem_245 {b : ℕ} (hb : aux_sym_8248 3 (g + 8) ≤ b) {T : aux_sym_3628 (g + r)} (h : aux_sym_7087 b T) : ∃ x, aux_sym_6546 x = T := by
  obtain ⟨⟨t1, t2⟩, S, hS, h⟩ := h
  obtain ⟨r1, r2⟩ := aux_le_lem_4921 hS
  obtain ⟨-, ⟨s1', s2, ν, d, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩, aux_sym_7098, -⟩ := hS
  obtain ⟨-, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_le_lem_477 g
  have aux_sym_3759 : (0 : ℝ) < aux_sym_6 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have aux_sym_6713 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ aux_sym_6 g := by nlinarith
  have aux_sym_7757 : 4 * (g + 1 : ℝ) ≤ aux_sym_6 g := by nlinarith
  have e0 : 0 < 1 / (aux_sym_6 g : ℝ) ^ 4 := by positivity
  have e2 : (aux_sym_6 g : ℝ) ^ 2 * ((aux_sym_6 g : ℝ) ^ 2 * (1 / (aux_sym_6 g : ℝ) ^ 4)) = 1 := by field_simp
  have aux_sym_7858 : 1 / (aux_sym_6 g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
    (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
  have aux_sym_755 : aux_sym_6 g ^ 4 ≤ b := (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans
    ((E.aux_le_lem_3671 g).2.2.2.trans ((aux_le_lem_2757 (by norm_num) _).trans hb))
  replace h := fun i j => (h i j).trans (one_div_le_one_div_of_le (pow_pos aux_sym_3759 4) (by exact_mod_cast aux_sym_755))
  generalize 1 / (aux_sym_6 g : ℝ) ^ 4 = ε at h e0 e2 aux_sym_7858
  have aux_sym_5270 : 0 < (aux_sym_6 g : ℝ) ^ 2 * ε := by positivity
  have hr : ∀ i j, |(T i j).re| ≤ |(S i j).re| + ε := fun i j => by
    linarith [abs_sub_abs_le_abs_sub (T i j).re (S i j).re, show |(T i j).re - (S i j).re| ≤ ε from (abs_re_le_norm _).trans (h i j)]
  have hi : ∀ i j, |(T i j).im - (S i j).im| ≤ ε := fun i j => (abs_im_le_norm (T i j - S i j)).trans (h i j)
  have u : AuxNs882 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have aux_sym_7933 := aux_eq_lem_13310 u aux_sym_6438 fun i j _ => rfl
  obtain ⟨t0, -, aux_sym_6691, -⟩ := aux_le_lem_10317 (Y := aux_sym_7256 ν d) (η := 0) 0 (fun _ => by simp) a1 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 (fun i => by linarith [aux_sym_6438 i])
    fun i j h => by simp [aux_sym_7933 i j h]
  have dl : ∀ i, 8 * (aux_sym_6 g * ε) ≤ d i := fun i => by
    have := (aux_sym_10741 t0).one i
    simp only [aux_sym_6691, aux_sym_7933 i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ aux_sym_3759
    nlinarith [mul_le_mul_of_nonneg_right cN (aux_sym_6438 i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (aux_sym_6 g : ℝ) ^ 2 by nlinarith) aux_sym_5270.le]
  have η := mul_le_mul_of_nonneg_right aux_sym_6544 e0.le
  have sp : sym (aux_sym_1184 (aux_sym_358 T)) = aux_sym_358 T := aux_eq_lem_13595 t2.1
  obtain ⟨x1, c1, aux_sym_10146⟩ := aux_le_lem_2629 (Y := aux_sym_6666 (aux_sym_1184 (aux_sym_358 T))) (fun q => (aux_sym_1184 (aux_sym_358 T) q).re)
    (fun q => (hr _ _).trans_lt (by linarith [show |(S (Fin.castAdd r q.1.1) (Fin.castAdd r q.1.2)).re| ≤ 1 / 2 from s2 _ _]))
    a1 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 dl fun i j h => (aux_le_lem_890 u dl (by positivity) e0.le (fun i j _ => by
      rw [aux_sym_6666, sp, ← eq_of_matrix_lem_559, ← a7]; exact hi _ _) (η.trans (by linarith [mul_pos aux_sym_3759 e0])) i j h).trans η
  have e := aux_eq_lem_13125 c1 aux_sym_10146
  have m1 := mul_nonsing_inv_cancel_left ((aux_sym_358 T).map im) ((aux_sym_5578 T).map im) t2.2.det_pos.ne'.isUnit
  have m0 := mul_nonsing_inv_cancel_left ((aux_sym_358 S).map im) ((aux_sym_5578 S).map im) s1'.2.det_pos.ne'.isUnit
  have aux_sym_1112 : ∀ i j, |(((aux_sym_358 S).map im)⁻¹ * (aux_sym_5578 S).map im) i j| ≤ 1 := fun i j => (abs_neg _).ge.trans (aux_sym_7098 (.inr i) j)
  generalize ((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im = α at m1
  generalize ((aux_sym_358 S).map im)⁻¹ * (aux_sym_5578 S).map im = β at m0 aux_sym_1112
  have aux_sym_9946 := aux_sym_3958 (e ▸ aux_mem_lem_2576 (aux_sym_5702 x1)) (A := α - β) (ε := ε + g * ε) fun i j => by
    rw [sp, show (aux_sym_358 T).map im * (α - β) = (aux_sym_5578 T).map im - (aux_sym_5578 S).map im - ((aux_sym_358 T).map im - (aux_sym_358 S).map im) * β by
      rw [Matrix.mul_sub, Matrix.sub_mul, m1, m0]; abel]
    exact (abs_sub _ _).trans (add_le_add (hi _ _) (aux_le_lem_10267 (fun _ _ => hi _ _) aux_sym_1112 i j))
  choose aux_sym_9368 h2 using fun p : Fin g × Fin r => aux_eq_lem_2678 (c := (g + 2) ^ 2) (u := (aux_sym_5578 T p.1 p.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r1 p.1 p.2) aux_sym_7858.le) (by nlinarith)))
  choose aux_sym_9616 h3 using fun p : Fin g × Fin r => aux_eq_lem_2678 (c := 3 / 2) (u := α p.1 p.2) (by
    have q := mul_le_mul_of_nonneg_right (show 16 * (g * (g + 1)) ≤ (aux_sym_6 g : ℝ) ^ 2 by nlinarith) aux_sym_5270.le
    linarith [abs_sub_abs_le_abs_sub (α p.1 p.2) (β p.1 p.2), aux_sym_1112 p.1 p.2, show |α p.1 p.2 - β p.1 p.2| ≤ _ from aux_sym_9946 p.1 p.2])
  choose aux_sym_647 h4 using fun p : AuxNs2322 r => aux_eq_lem_2678 (c := (g + 2) ^ 2) (u := (aux_sym_9191 T p.1.1 p.1.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r2 p.1.1 p.1.2) aux_sym_7858.le) (by nlinarith)))
  let x : auxDef_5474 g r → ℝ := Sum.elim x1 (Sum.elim (Sum.elim aux_sym_9368 aux_sym_9616) (Sum.elim aux_sym_647 fun p => (aux_sym_9191 T p.1.1 p.1.2).im))
  have f1 : sym (aux_sym_5955 x) = aux_sym_358 T := (congrArg sym e).trans sp
  have f2 : aux_decl_274 x = α := Matrix.ext fun i j => h3 (i, j)
  have aux_sym_2616 : aux_sym_364 x = aux_sym_5578 T := Matrix.ext fun i j => Complex.ext (h2 (i, j)) (by
    change ((sym (aux_sym_5955 x)).map im * aux_decl_274 x) i j = _
    rw [f1, f2, m1]; rfl)
  have aux_sym_9157 : aux_sym_5312 x = aux_sym_1184 (aux_sym_9191 T) := funext fun p => Complex.ext (h4 p) rfl
  exact ⟨x, by rw [aux_sym_6546, f1, aux_sym_2616, aux_sym_9157, aux_eq_lem_13595 (p := aux_sym_9191 T) (t1.submatrix _), aux_eq_lem_16168 t1]⟩

theorem aux_sym_78 : aux_sym_8136 := fun g r => by
  have hL : ∀ l, (fun x : auxDef_5474 g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ finsetListDef (auxDef_5474 g r) := fun l =>
    List.mem_map_of_mem (f := fun l (x : auxDef_5474 g r → ℝ) => (√(1 + x l * x l))⁻¹) (mem_toList.2 (mem_univ l))
  letI := Classical.decEq (auxDef_5474 g r)
  refine ⟨auxDef_5474 g r, inferInstance, this, aux_sym_6546, ?_, aux_lem_18165 hL fun f hf => (List.mem_map.1 hf).imp fun _ h => h.2,
    fun _ _ => inj, aux_sym_1733 hL, aux_sym_3409, fun b hb T => aux_lem_245 hb⟩
  have := card_le_lem_153 g
  have := card_le_lem_153 r
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end AuxNs893.C.aux_sym_8136
