import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixComplexEventuallyLe
import Proofs.MvPolynomial.MvpolyMatrixComplex61
import Proofs.Matrix.MatrixDetLinearMapLe6

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs2087
open aux_sym_6671 aux_sym_6671.Z Matrix
open aux_sym_10665 (aux_decl_156)
open H (aux_sym_192)
variable {F : ℕ → ℕ} {S : aux_sym_10109} {D : AuxStruct54} {C : D.AuxNs171} {R a b c d e k : ℕ} {x y : aux_sym_3583 D.n ℝ}

def AuxStruct23 (a b : ℕ) : Prop := 9 ≤ a ∧ 4 * a + 4 ≤ b ∧ a * (a * a) ≤ b ∧ (a * (1 + a)) ^ a ≤ b ∧ a * a ^ a ≤ b
theorem aux_sym_8541 (h : 9 ≤ a) : AuxStruct23 a (AuxNs924.aux_sym_9569^[2] a) := by
  have l1 : AuxNs924.aux_sym_9569 a ≤ AuxNs924.aux_sym_9569^[2] a := AuxNs924.aux_le_lem_10351 _
  have aux_sym_1247 := AuxNs924.aux_le_lem_4 a
  refine ⟨h, le_trans (le_trans (by nlinarith only) aux_sym_1247) l1, le_trans ((pow_three a).ge.trans (AuxNs924.aux_sym_32 (Nat.le_add_right _ _)
    (Nat.add_le_add_right (le_trans (by decide) h) 2))) l1, AuxNs924.aux_sym_32 (x := AuxNs924.aux_sym_9569 a) (le_trans (le_trans (by nlinarith only) aux_sym_1247)
      (Nat.le_add_right _ _)) ((AuxNs924.aux_le_lem_10351 a).trans (Nat.le_add_right _ _)), le_trans ((pow_succ' a a).ge.trans
        (AuxNs924.aux_sym_32 (Nat.le_add_right _ _) (Nat.le_succ _))) l1⟩
theorem AuxStruct23.up (h : AuxStruct23 a b) (l : b ≤ c) : AuxStruct23 a c := ⟨h.1, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.trans l⟩
theorem aux_sym_212 (g : AuxStruct114 F) (s : aux_sym_2788 D R) (j : ℕ) : AuxStruct23 (F^[j] R) (F^[j + 1] R) :=
  have B := (aux_lem_3922 g s j).1
  (aux_sym_8541 (le_trans (by decide) B)).up ((AuxNs924.aux_le_lem_5047 B).trans (aux_le_lem_3118 g R))
theorem aux_sym_554 (g : AuxStruct114 F) (aux_sym_3555 : aux_sym_4729.auxDef_12687 F) (aux_sym_1945 : auxDef_764 F) : AuxNs1785 (aux_sym_8270 F) := fun D R b s l y m =>
  let ⟨γ, p, q⟩ := (aux_sym_3555 D R s).1 y m; ⟨γ, p, aux_sym_1945 D _ b (aux_lem_3922 g s 1) (aux_le_lem_3286 (j := 2) g l) _ q⟩
theorem aux_lem_2099 (g : AuxStruct114 F) (aux_sym_1945 : auxDef_764 F) (cn : aux_sym_2962 F) : auxDef_11655 (aux_sym_8270 F) := fun D R b s l y m γ p => by
  obtain ⟨a, q, r⟩ := aux_sym_1945 D R _ s le_rfl y m
  have := (cn D _ b (aux_lem_3922 g s 1) (aux_le_lem_3286 (j := 2) g l) a q).sys _ (aux_sym_10665.P.aux_sym_9938 p (aux_sym_9554.aux_mem_lem_2212 r)) γ⁻¹
    (aux_sym_9554.aux_decl_416 (M := 1) (inv_mem (Subgroup.subset_closure ⟨p, fun _ _ => by simp⟩)))
  rw [← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel, aux_sym_10665.P.aux_sym_324] at this
  exact this r
theorem aux_lem_27342 (h : AuxStruct23 a b) (up : normExpDef_6 a C) : normExpDef_2 b C := fun y m Y aux_sym_3415 e => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  have a1 : (9 : ℝ) ≤ a := by exact_mod_cast h.1
  have := (e.trans q).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp] at this
  refine ⟨γ, p, ((div_le_iff₀' (by positivity)).1 (show _ / (a : ℝ) ≤ a + Y by linarith)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2.2.1) (by positivity)))⟩
  push_cast
  rw [mul_assoc]
  have : (1 : ℝ) ≤ a * a := by nlinarith
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
theorem aux_sym_2765 (g : AuxStruct114 F) (up : AuxStruct134 F S) : aux_sym_9774 (aux_sym_8270 F) S := fun D R _ s l => aux_lem_27342 ((aux_sym_212 g s 1).up (aux_le_lem_3286 g l)) (up D R _ s le_rfl)
theorem aux_lem_20612 (aux_sym_9324 : R ≤ a) (h1 : AuxStruct23 a c) (h2 : AuxStruct23 d e) (ad : a ≤ d) (h3 : AuxStruct23 e k) (h4 : AuxStruct23 k b) (up : normExpDef_6 a C) (lo : normExpDef_3 a C) (cn : auxDef_8978 D c d) :
    auxDef_9874 R b C := by
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, d1, -, -, d2⟩ := h2
  obtain ⟨-, e1, e2, -⟩ := h3
  obtain ⟨aux_sym_5270, aux_sym_5336, -, -, aux_sym_5555⟩ := h4
  refine ⟨d.factorial, (d.factorial_le_pow.trans (Nat.le_mul_of_pos_left _ (by omega))).trans (d2.trans (by omega)), d.factorial_pos,
    fun m l y hy => ?_⟩
  obtain ⟨γ, p, u, q, r, t⟩ := up y hy
  obtain ⟨α, i, w⟩ := (cn u (aux_lem_1425 q (by omega))).aux_sym_2728
  refine ⟨α * aux_sym_5088 γ, aux_sym_4567.aux_lem_28067 ⟨i.1, fun j j' => let ⟨_, z, _, z', h_step_48239⟩ := i.2 j j'; Nat.dvd_factorial (α j j').den_pos (K.AuxNs6209.den z z' h_step_48239)⟩
    (aux_sym_9554.aux_decl_416 p), t.trans ?_⟩
  rw [aux_sym_4567.aux_eq_lem_7574]
  have aux_sym_1352 : a * Real.exp k ≤ b := by
    rw [← Real.exp_one_pow]
    exact (mul_le_mul (Nat.cast_le.2 (show a ≤ k by omega)) (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans
      (le_trans (by norm_num) (Nat.cast_le.2 aux_sym_5270))) k) (by positivity) k.cast_nonneg).trans (by exact_mod_cast aux_sym_5555)
  refine le_trans ?_ (mul_le_mul aux_sym_1352 (pow_le_pow_left₀ (Real.exp_pos _).le (lo _ (i.1.2.2.2 _ (aux_sym_9554.aux_mem_lem_2212 r))) m) (by positivity) b.cast_nonneg)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) a.cast_nonneg
  have v1 := mul_le_mul_of_nonneg_left (w _ r) (by positivity : (0 : ℝ) ≤ m * a)
  have v2 : (m : ℝ) * (a * (1 + d)) ≤ k := by
    exact_mod_cast (Nat.mul_le_mul (show m ≤ e by omega) (Nat.mul_le_mul (show a ≤ e by omega) (show 1 + d ≤ e by omega))).trans e2
  have v3 : (m : ℝ) * a * (‖aux_sym_47 γ y‖ / c) ≤ ‖aux_sym_47 γ y‖ / a := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), mul_right_comm, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mul_le_mul_right _ (l.trans aux_sym_9324)).trans a3) (norm_nonneg _)
  change _ ≤ k + m * -(a * (1 + ‖aux_sym_192 D α (aux_sym_47 γ y)‖))
  linarith
theorem aux_sym_242 (g : AuxStruct114 F) (up : AuxStruct134 F S) (lo : aux_sym_2277 F S) (cn : aux_sym_2962 F) : auxDef_5346 (aux_sym_8270 F) S := fun D R _ s l =>
  aux_lem_20612 (J.aux_lem_28344 g zero_le_one R) (aux_sym_212 g s 1) (aux_sym_212 g s 3) (J.aux_lem_28344 g (by omega) R) (aux_sym_212 g s 4) ((aux_sym_212 g s 5).up (aux_le_lem_3286 g l)) (up D R _ s le_rfl)
    (lo D R _ s le_rfl) (cn.at g s 2 3)
variable (cn : aux_sym_10665.auxDef_10560)
include cn
theorem aux_lem_14459 (m : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 * aux_decl_156 D y ^ k ≤ ‖C.θ 3 y‖ ^ 2 :=
  let ⟨_, _, g, _⟩ := (cn D).2.2.2.2; mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1)
theorem aux_eq_lem_9802 (f : ∀ i, D.AuxStruct153 3 k (C.θ 3 · i)) {γ : aux_sym_5527 D.n} (p : γ ∈ D.aux_sym_5807 3) (m : y ∈ D.X) :
    ‖C.θ 3 (aux_sym_47 γ y)‖ ^ 2 * aux_decl_156 D (aux_sym_47 γ y) ^ k = ‖C.θ 3 y‖ ^ 2 * aux_decl_156 D y ^ k := by
  rw [show C.θ 3 (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ^ k • C.θ 3 y from funext fun i => (f i).2 γ p y m, ← (aux_sym_10665.P.aux_sym_8275 cn (aux_sym_9554.aux_decl_416 p) m).2.2,
    norm_smul, norm_pow]
  ring
theorem aux_lem_19829 (aux_sym_9324 : R ≤ a) (h1 : AuxStruct23 a c) (h2 : AuxStruct23 c d) (h3 : AuxStruct23 d b) (up : normExpDef_6 a C) (nu : normDef_40 a C) : normDef_13 R b C := fun k f y m => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, c2, aux_sym_10146, -⟩ := h2
  have m' := aux_sym_10665.P.aux_sym_9938 (aux_sym_9554.aux_decl_416 p) m
  refine ⟨γ, p, ?_⟩
  rw [← aux_eq_lem_9802 cn f p m]
  have aux_sym_6713 : 0 ≤ aux_decl_156 D (aux_sym_47 γ y) := norm_nonneg _
  have v1 := (aux_lem_14459 (C := C) (k := k) cn m').trans ((pow_le_pow_left₀ (norm_nonneg _) (nu _ m').1 2).trans ((sq _).trans_le (aux_lem_1213 le_rfl)))
  generalize aux_sym_47 γ y = z at *
  have v2 : (1 + ‖z‖) * (1 + ‖C.θ 3 z‖ ^ 2 * aux_decl_156 D z ^ k) ≤ aux_sym_68 (2 + (a + a)) z := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (norm_le_lem_228 one_le_two) aux_lt_lem_489.le).trans (aux_lem_1213 le_rfl))
    rw [mul_comm (_ : ℝ) (1 + ‖z‖), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith [aux_le_lem_1824 (b := a + a) (y := z)]) (by positivity)
  have a0 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 (by omega)
  have c0 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have v3 : 1 + ‖z‖ ≤ a * c * Real.exp (‖z‖ / (a * c)) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; nlinarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  refine (mul_le_mul q ((pow_le_pow_left₀ (by positivity) v2 R).trans ((aux_le_lem_637 (b := c) (le_trans (by nlinarith) a3)).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v3 c.cast_nonneg) c))) (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc (c : ℝ), mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add,
    show -(‖z‖ / a) + c * (‖z‖ / (a * c)) = 0 by field_simp; ring, Real.exp_zero, mul_one]
  exact_mod_cast (Nat.mul_le_mul (show a ≤ d by omega) ((Nat.pow_le_pow_left ((Nat.mul_le_mul_left c (Nat.mul_le_mul_right c
    (show a ≤ c by omega))).trans aux_sym_10146) c).trans (Nat.pow_le_pow_right (by omega) (show c ≤ d by omega)))).trans h3.2.2.2.2
theorem aux_sym_525 (g : AuxStruct114 F) (up : AuxStruct134 F S) (nu : aux_sym_3030 F S) : auxDef_1268 (aux_sym_8270 F) S := fun D R _ s l =>
  aux_lem_19829 cn (J.aux_lem_28344 g zero_le_one R) (aux_sym_212 g s 1) (aux_sym_212 g s 2) ((aux_sym_212 g s 3).up (aux_le_lem_3286 g l)) (up D R _ s le_rfl) (nu D R _ s le_rfl)
omit cn in
theorem aux_lem_30008 (bs : aux_sym_2962.AuxStruct50 3 k (C.θ 3)) (aux_sym_5702 : k ≤ a) (h1 : AuxStruct23 a c) (h2 : AuxStruct23 c d) (h3 : AuxStruct23 d e) (aux_sym_3644 : normDef_17 D a c) (hk : normDef_39 c d C)
    (co : normDef_15 D c) (m : x ∈ aux_sym_9652 D a) (n : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 ≤ e * (‖C.θ 3 x‖ ^ 2 * aux_decl_156 D x ^ k) * aux_sym_68 c y ^ 2 := by
  obtain ⟨a1, a2, -⟩ := h1
  obtain ⟨-, c2, -, aux_sym_10146, -⟩ := h2
  have aux_sym_6713 : ∀ x, 0 ≤ aux_decl_156 D x := fun _ => norm_nonneg _
  have w : 0 ≤ ‖C.θ 3 x‖ ^ 2 * aux_decl_156 D x ^ k := mul_nonneg (sq_nonneg _) (pow_nonneg (aux_sym_6713 x) k)
  rw [← Real.sq_sqrt (mul_nonneg e.cast_nonneg w), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) aux_lt_lem_489.le)).2 fun i =>
    aux_sym_3644 k aux_sym_5702 _ _ (bs.2.2.1 i) x m (fun α p q => (norm_le_pi_norm _ i).trans (Real.le_sqrt_of_sq_le ?_)) y n) 2
  have v1 := hk α p k (by omega) bs x m.1
  have v2 := (co.1 _ (p.1.2.2.2 x m.1)).2.1
  have v3 : ‖aux_sym_192 D α x‖ ≤ c := (norm_le_insert' _ x).trans ((add_le_add m.2 (q.trans (div_le_one_of_le₀ (Nat.one_le_cast.2 (by omega))
    a.cast_nonneg))).trans (by exact_mod_cast (show a + 1 ≤ c by omega)))
  have aux_sym_5719 := one_le_pow₀ (n := k) (v2.trans (mul_le_mul_of_nonneg_right (aux_lem_31275 v3 aux_sym_10146) (aux_sym_6713 _)))
  refine (le_mul_of_one_le_right (sq_nonneg _) aux_sym_5719).trans ?_
  rw [mul_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left v1 (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ w))
  exact_mod_cast (mul_comm _ _).trans_le ((Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (show k ≤ d by omega))).trans h3.2.2.2.2)
theorem aux_sym_10686 {r : ℕ → ℕ} (h : ∀ j, AuxStruct23 (r j) (r (j + 1))) (l : r 10 ≤ b) (nm : AuxStruct196 C 3 (r 1)) (hk : ∀ j, normDef_39 (r j) (r (j + 1)) C)
    (aux_sym_3644 : normDef_17 D (r 5) (r 6)) (aux_sym_1945 : auxDef_8918 D (r 1)) (c1 : ∀ j, auxDef_8978 D (r j) (r (j + 1))) (co : normDef_15 D (r 6)) (aux_sym_3129 : ‖D.y₀‖ ≤ r 5) :
    normDef_40 b C := fun y m => by
  obtain ⟨k, aux_sym_5336, bs⟩ := nm.bs
  have o : ∀ j, 4 * r j + 4 ≤ r (j + 1) := fun j => (h j).2.1
  have aux_sym_9003 : 4 * r 1 + 4 ≤ r 2 := o 1
  have aux_sym_6212 : 4 * r 2 + 4 ≤ r 3 := o 2
  have aux_sym_2337 : 4 * r 3 + 4 ≤ r 4 := o 3
  have aux_sym_4882 : 4 * r 4 + 4 ≤ r 5 := o 4
  have aux_sym_2799 : 4 * r 5 + 4 ≤ r 6 := o 5
  have aux_sym_10425 : 4 * r 6 + 4 ≤ r 7 := o 6
  have aux_sym_6012 : 4 * r 7 + 4 ≤ r 8 := o 7
  have aux_sym_7354 : 4 * r 8 + 4 ≤ r 9 := o 8
  have aux_sym_8881 : 4 * r 9 + 4 ≤ r 10 := o 9
  have s : ∀ x ∈ aux_sym_9652 D (r 5), ∀ y ∈ D.X, _ ≤ (r 8 : ℝ) * _ * _ := fun x p y q => aux_lem_30008 bs (by omega) (h 5) (h 6) (h 7) aux_sym_3644 (hk 6) co p q
  have w : ∀ x, 0 ≤ ‖C.θ 3 x‖ ^ 2 * aux_decl_156 D x ^ k := fun x => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) k)
  have ind : ∀ j : ℕ, ∀ y ∈ D.X, ‖y‖ ≤ 2 ^ j * r 5 → 1 ≤ r 9 * (r 5 ^ j * (‖C.θ 3 y‖ ^ 2 * aux_decl_156 D y ^ k)) := fun j => by
    induction j with
    | zero =>
      intro y m q
      have := s y ⟨m, by simpa using q⟩ _ aux_sym_10665.P.aux_sym_4150
      rw [nm.sc, one_pow, mul_right_comm] at this
      rw [pow_zero, one_mul]
      refine this.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_lt_lem_489.le (aux_lem_31275 (b := r 8)
        (aux_sym_3129.trans (Nat.cast_le.2 (show r 5 ≤ r 6 by omega))) ((h 6).2.2.2.1.trans (show r 7 ≤ r 8 by omega))) 2) (Nat.cast_nonneg _)).trans ?_) (w y))
      rw [sq]
      exact_mod_cast (h 8).2.2.1
    | succ j ih =>
      intro y m q
      obtain ⟨γ, p, u, t, v⟩ := aux_sym_1945 y m
      obtain ⟨α, i, z⟩ := (c1 3 u (aux_lem_1425 t (by omega))).aux_sym_2728
      have v1 : ‖aux_sym_47 γ y‖ / r 3 ≤ (1 + ‖y‖) / 4 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) four_pos]
        refine (mul_le_mul_of_nonneg_right ((c1 1 u t).sys y m γ (aux_sym_9554.aux_decl_416 p) v) zero_le_four).trans ?_
        rw [mul_right_comm, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show r 2 * 4 ≤ r 3 by omega)) (by positivity)
      have v2 : (4 : ℝ) * r 4 + 4 ≤ 2 ^ j * r 5 := le_trans (by exact_mod_cast aux_sym_4882) (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
      have v3 : ‖aux_sym_192 D α (aux_sym_47 γ y)‖ ≤ r 4 + _ := z _ v
      have aux_sym_5719 : (0 : ℝ) ≤ r 4 := Nat.cast_nonneg _
      rw [pow_succ, mul_right_comm] at q
      refine (ih (aux_sym_192 D α (aux_sym_47 γ y)) (i.1.2.2.2 _ (aux_sym_9554.aux_mem_lem_2212 v)) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [pow_succ _ j, mul_assoc, ← aux_eq_lem_9802 cn bs.2.2.1 p m]
      exact mul_le_mul_of_nonneg_left (hk 4 α i k (by omega) bs _ (aux_sym_9554.aux_mem_lem_2212 v)) (pow_nonneg (Nat.cast_nonneg _) j)
  refine ⟨le_trans (le_of_sq_le_sq ((s _ ⟨aux_sym_10665.P.aux_sym_4150, aux_sym_3129⟩ y m).trans ?_) (mul_pos aux_lt_lem_489 aux_lt_lem_489).le) (aux_lem_1213 (a := r 8) (a' := r 6) (by omega)), ?_⟩
  · rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) ((aux_lem_14459 cn aux_sym_10665.P.aux_sym_4150).trans_eq (by rw [nm.sc, one_pow]))).trans
      ((aux_le_lem_5865 (by omega)).trans (le_self_pow₀ aux_le_lem_1824 two_ne_zero))) (sq_nonneg _)
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := exists_nat_pow_near (aux_sym_10665.P.aux_sym_95 y) one_lt_two
  have v1 : (r 5 : ℝ) ^ j ≤ aux_sym_68 (r 5) y := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (r 5).lt_two_pow_self.le) j).trans
    ((pow_right_comm 2 (r 5) j).trans_le (pow_le_pow_left₀ (by positivity) (aux_sym_7167.trans (le_mul_of_one_le_left (zero_le_one.trans (aux_sym_10665.P.aux_sym_95 y))
      (Nat.one_le_cast.2 (by omega)))) _))
  have v2 := (ind j y m ((le_add_of_nonneg_left zero_le_one).trans (aux_sym_4350.le.trans ((pow_succ _ _).trans_le (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show 2 ≤ r 5 by omega)) (by positivity)))))).trans (mul_le_mul (aux_le_lem_5865 (y := y) (by omega))
      (mul_le_mul v1 (aux_lem_14459 cn m) (w y) aux_lt_lem_489.le) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (w y)) aux_lt_lem_489.le)
  refine le_of_sq_le_sq ((one_pow 2).trans_le (v2.trans ?_)) (mul_nonneg aux_lt_lem_489.le (norm_nonneg _))
  rw [← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right ((aux_lem_1213 (by omega)).trans (le_self_pow₀ aux_le_lem_1824 two_ne_zero)) (sq_nonneg _)
theorem aux_sym_344 (g : AuxStruct114 F) (nm : AuxNs3439 F S) (hk : aux_sym_7685 F S) (aux_sym_3644 : auxDef_2806 F) (aux_sym_1945 : AuxNs1785 F) (c1 : aux_sym_2962 F) (co : auxDef_10560 F) (sz : auxDef_3535 F) : aux_sym_3030 (aux_sym_8270 F) S :=
  fun D R _ s l => aux_sym_10686 cn (r := fun j => F^[j] R) (aux_sym_212 g s) (aux_le_lem_3286 g l) (nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩)
    (fun j => AuxNs1431.at hk g s j (j + 1)) (aux_sym_3644.at g s 5 6) (aux_sym_1945 D R _ s le_rfl) (fun j => c1.at g s j (j + 1)) (co.at g s 0 6) (sz.at g s 0 5).2.1
end aux_sym_4729.aux_sym_3388.AuxNs2087
