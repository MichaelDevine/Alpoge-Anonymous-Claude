import Proofs.Convex.ConvexPolyMatrix2
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_4729.AuxNs475.aux_sym_8252
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n R : ℕ} {z : V a} {j : Fin a} {ξ : ℂ} {M T : aux_sym_9930 n}

def aux_sym_5701 {l k : Type} (c : ℝ) (M : Matrix l k ℂ) : Prop := ∀ i j, ‖M i j‖ ≤ c
theorem aux_sym_5701.mono {l k : Type} {c c' : ℝ} {M : Matrix l k ℂ} (h : aux_sym_5701 c M) (u : c ≤ c') : aux_sym_5701 c' M := fun i j => (h i j).trans u
theorem aux_sym_5701.mul {l k : Type} {t : ℕ} {c c' : ℝ} {M : Matrix l (Fin t) ℂ} {M' : Matrix (Fin t) k ℂ} (h : aux_sym_5701 c M) (h' : aux_sym_5701 c' M') (u : t ≤ R)
    (p : 0 ≤ c) (p' : 0 ≤ c') : aux_sym_5701 (R * (c * c')) (M * M') := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le_of_le _ (n := fun _ => c * c') fun s _ => (norm_mul_le _ _).trans (mul_le_mul (h i s) (h' s j) (norm_nonneg _) p)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 u) (mul_nonneg p p')
theorem aux_lem_5066 : aux_sym_5701 1 (1 : aux_sym_9930 n) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem complex_analytic_of_matrix_lem_7 {l k : Type} {t : ℕ} {P : V a → Matrix l (Fin t) ℂ} {Q : V a → Matrix (Fin t) k ℂ} (p : ∀ i j, AnalyticAt ℂ (P · i j) z)
    (q : ∀ i j, AnalyticAt ℂ (Q · i j) z) (i : l) (j : k) : AnalyticAt ℂ (fun w => (P w * Q w) i j) z := by
  simp only [Matrix.mul_apply]; exact Finset.analyticAt_fun_sum _ fun s _ => (p i s).mul (q s j)
theorem aux_lem_11905 (j : Fin a) : AnalyticAt ℂ (fun w : V a => w j) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z
def aux_sym_2678 (M : aux_sym_9930 n) (ξ : ℂ) : aux_sym_9930 n := 1 + ξ • M + (ξ * (ξ - 1) * 2⁻¹) • (M * M)
theorem aux_lem_32162 (h : M ^ 3 = 0) (ξ η : ℂ) : aux_sym_2678 M (ξ + η) = aux_sym_2678 M ξ * aux_sym_2678 M η := by
  have h3 : M * (M * M) = 0 := by rw [← h, pow_three]
  simp only [aux_sym_2678, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, h3, mul_zero, smul_zero, add_zero]
  module
theorem of_complex_lem_759 (h : Commute T M) (ξ : ℂ) : Commute T (aux_sym_2678 M ξ) :=
  ((Commute.one_right _).add_right (h.smul_right _)).add_right ((h.mul_right h).smul_right _)
theorem aux_lem_14433 (b : aux_sym_6058 R) (u : n ≤ R) (h : aux_sym_5701 (2 * R) M) {t : ℝ} (p : 0 ≤ t) (x : ‖ξ‖ ≤ 6 + t) : aux_sym_5701 (R ^ 4 * Real.exp (2 * t)) (aux_sym_2678 M ξ) := fun i k => by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have s := Real.add_one_le_exp t
  have e : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  generalize Real.exp t = σ at s e
  have x1 : ‖ξ‖ ≤ 7 * σ := by linarith
  have aux_sym_9368 : ‖ξ - 1‖ ≤ 7 * σ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have s1 : 1 ≤ σ := by linarith
  have aux_sym_1252 : (R : ℝ) ≤ R ^ 3 := le_self_pow₀ (by linarith) (by decide)
  have aux_sym_2778 : ‖ξ‖ * ‖M i k‖ ≤ 7 * (σ * σ) * (2 * R ^ 3) := mul_le_mul (by nlinarith) ((h i k).trans (by linarith)) (norm_nonneg _) (by positivity)
  have y2 : ‖ξ‖ * ‖ξ - 1‖ * 2⁻¹ * ‖(M * M) i k‖ ≤ 7 * σ * (7 * σ) * 2⁻¹ * (R * (2 * R * (2 * R))) := by
    gcongr; exact h.mul h u (by positivity) (by positivity) i k
  have aux_sym_3129 : 1 ≤ σ * σ * R ^ 3 := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
  simp only [aux_sym_2678, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e]
  refine norm_add₃_le.trans ?_
  simp only [norm_mul, norm_inv, Complex.norm_ofNat]
  nlinarith [aux_lem_5066 i k]
theorem aux_sym_153 (b : aux_sym_6058 R) (u : n ≤ R) {N : Fin a → aux_sym_9930 n} (h : ∀ j, N j ^ 3 = 0 ∧ (∀ l, Commute (N j) (N l)) ∧ aux_sym_5701 (2 * R) (N j)) (S : Finset (Fin a)) :
    ∃ Θ : V a → aux_sym_9930 n, (∀ z w, Θ (z + w) = Θ z * Θ w) ∧ (∀ j ξ, Θ (Pi.single j ξ) = if j ∈ S then aux_sym_2678 (N j) ξ else 1) ∧ (∀ j z, Commute (N j) (Θ z)) ∧
      (∀ z i k, AnalyticAt ℂ (Θ · i k) z) ∧ Θ 0 = 1 ∧
        ∀ z (t : Fin a → ℝ), (∀ j, 0 ≤ t j ∧ ‖z j‖ ≤ 6 + t j) → aux_sym_5701 ((R ^ 5) ^ S.card * Real.exp (2 * ∑ j ∈ S, t j)) (Θ z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp, by simp, fun _ _ _ => analyticAt_const, rfl, fun _ _ _ => by simpa using aux_lem_5066⟩
  | insert l S c v =>
    obtain ⟨Θ, h1, h2, h3, h4, h5, aux_sym_10106⟩ := v
    refine ⟨fun z => aux_sym_2678 (N l) (z l) * Θ z, fun z w => ?_, fun j ξ => ?_, fun j z => (of_complex_lem_759 ((h j).2.1 l) _).mul_right (h3 j z),
      fun z => complex_analytic_of_matrix_lem_7 (fun i k => ?_) (h4 z), by simp [aux_sym_2678, h5], fun z t x => ?_⟩
    · simp only [Pi.add_apply, aux_lem_32162 (h l).1, h1]
      exact (of_complex_lem_759 (h3 l z).symm _).symm.mul_mul_mul_comm _ _
    · by_cases e : j = l
      · subst e; simp [h2, c]
      · simp [h2, e, Ne.symm e, show aux_sym_2678 (N l) 0 = 1 by simp [aux_sym_2678]]
    · exact (analyticAt_const.add ((aux_lem_11905 l).mul analyticAt_const)).add
        ((((aux_lem_11905 l).mul ((aux_lem_11905 l).sub analyticAt_const)).mul analyticAt_const).mul analyticAt_const)
    · refine ((aux_lem_14433 b u (h l).2.2 (x l).1 (x l).2).mul (aux_sym_10106 z t x) u (by positivity) (by positivity)).mono (le_of_eq ?_)
      rw [card_insert_of_notMem c, sum_insert c, mul_add, Real.exp_add]; ring
theorem aux_sym_27 {X : Type} {H : V a → X} (p : ∀ z ∈ U a, ∀ j, H (z + Pi.single j 1) = H z) (c : z ∈ U a) :
    ∃ w ∈ U a, (∀ j, (w j).im = (z j).im) ∧ (∀ j, |(w j).re| ≤ 1) ∧ H w = H z := by
  have u : ∀ k : V a, (∀ j, (k j).im = 0) → ∀ z ∈ U a, z + k ∈ U a := fun k x z y j => by simpa [x] using y j
  let Λ : AddSubgroup (V a) :=
    { carrier := {k | (∀ j, (k j).im = 0) ∧ ∀ z ∈ U a, H (z + k) = H z}
      zero_mem' := by simp
      add_mem' := fun x y => ⟨by simp [x.1, y.1], fun z c => by rw [← add_assoc, y.2 _ (u _ x.1 z c), x.2 z c]⟩
      neg_mem' := fun {k} x => ⟨by simp [x.1], fun z c => by rw [← x.2 _ (u (-k) (by simp [x.1]) z c), neg_add_cancel_right]⟩ }
  have k : ∑ j, (-round (z j).re) • (Pi.single j 1 : V a) ∈ Λ := Λ.sum_mem fun j _ => Λ.zsmul_mem
    ⟨fun l => by rw [Pi.single_apply]; split_ifs <;> rfl, fun z c => p z c j⟩ _
  refine ⟨_, u _ k.1 z c, fun j => by rw [Pi.add_apply, add_im, k.1, add_zero], fun j => ?_, k.2 z c⟩
  simpa [Finset.sum_apply, Pi.single_apply, ← sub_eq_add_neg] using (abs_sub_round (z j).re).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
theorem aux_sym_8521 (η : ℂ) : update z j (ξ + η) = update z j ξ + Pi.single j η := funext fun l => by
  by_cases c : l = j
  exacts [by subst c; simp, by simp [c]]
theorem aux_eq_lem_10965 {W : V a → aux_sym_9930 n} (p : ∀ z ∈ U a, W (z + Pi.single j 1) = T * W z) (c : z ∈ U a) (i k : Fin n) (r : ℕ) (x : -(3 / 4) < ξ.im) :
    (fwdDiff 1)^[r] (aux_sym_120 (W · i k) z j) ξ = ((T - 1) ^ r * W (update z j ξ)) i k := by
  induction r generalizing ξ with
  | zero => simp [aux_sym_120]
  | succ r h =>
    rw [iterate_succ_apply', fwdDiff, h x, h (by simpa using x), aux_sym_8521, p _ (aux_sym_8579 c j x), pow_succ, mul_assoc, sub_mul, mul_sub, one_mul, Matrix.sub_apply]
theorem aux_lem_1309 {Y : ℕ} (h : 10 ≤ Y) : 9 * (Y ^ 2 + 1) ≤ 2 ^ Y := by
  induction Y, h using Nat.le_induction with
  | base => norm_num
  | succ Y h u => rw [pow_succ 2]; nlinarith
open AuxNs924 in
theorem aux_sym_373 (b : aux_sym_6058 R) (h : a ≤ R) : ∃ X L : ℕ, R ≤ X ∧ aux_sym_8248 3 (3 + 2 * R + 9) ≤ X ∧ (R ^ 5) ^ a ≤ X ∧ 3 ^ (8 * R ^ 2) ≤ X ∧
    X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L ∧ a * L * R + a * (R * R) + a * ((3 * (2 * R + 2) + 1 + 3) * R) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  have t : ∀ {x y}, x ≤ y → 2 ^ x ≤ aux_sym_9569 y := fun l => aux_sym_32 (by omega) (by omega)
  have s := aux_le_lem_4 R
  have aux_sym_1252 : R ^ 3 ≤ aux_sym_9569 R := aux_sym_32 (by omega) (by omega)
  have aux_sym_1726 : R ^ 5 ≤ aux_sym_9569 R := aux_sym_32 (by omega) (by omega)
  have aux_sym_9368 : aux_sym_9569 (aux_sym_9569 R) ≤ aux_sym_9569^[4] R := aux_lem_25700 (k := 2) (by decide) R
  have x1 : aux_sym_9569 R ≤ aux_sym_9569^[4] R := aux_lem_25700 (k := 1) (by decide) R
  have x0 := aux_le_lem_10351 R
  have aux_sym_8301 : aux_sym_9569^[4] (aux_sym_9569^[4] R) ≤ A 1 R := aux_le_lem_5047 (k := 8) b
  have k : aux_sym_8248 3 (3 + 2 * R + 9) ≤ aux_sym_9569^[4] R := t (t (t (show 3 + 2 * R + 9 ≤ aux_sym_9569 R by nlinarith)))
  generalize aux_sym_9569^[4] R = X at x1 aux_sym_9368 aux_sym_8301 k
  have z : X ^ (a + 13) ≤ aux_sym_9569 X := aux_sym_32 (by omega) (by nlinarith)
  refine ⟨X, (aux_sym_9569 X + R) ^ 2, x0.trans x1, k, (aux_sym_32 (by omega) (by omega)).trans aux_sym_9368, (aux_sym_32 (by omega) (by nlinarith)).trans aux_sym_9368, ?_, le_trans ?_ aux_sym_8301⟩
  · refine (Nat.mul_le_mul (z.trans Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (aux_lem_1309 (by omega)) a)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (aux_sym_9569 X + R) h])
  · have aux_sym_2778 := aux_le_lem_10351 X
    have y2 : aux_sym_9569 X + R ≤ aux_sym_9569 (aux_sym_9569 X) := by nlinarith [aux_le_lem_4 (aux_sym_9569 X)]
    have h_step_28263 : (aux_sym_9569 X + R) ^ 2 ≤ aux_sym_9569 (aux_sym_9569 (aux_sym_9569 X)) := aux_sym_32 (by omega) (by omega)
    have aux_sym_9215 : 7 * R ≤ aux_sym_9569 (aux_sym_9569 (aux_sym_9569 X)) := le_trans (by nlinarith) h_step_28263
    show _ ≤ aux_sym_9569 (aux_sym_9569 (aux_sym_9569 (aux_sym_9569 X)))
    generalize (aux_sym_9569 X + R) ^ 2 = L at h_step_28263
    generalize aux_sym_9569 (aux_sym_9569 (aux_sym_9569 X)) = W at h_step_28263 aux_sym_9215
    calc _ ≤ W * W * W + W * (W * W) + W * (W * W) := by gcongr <;> omega
      _ = 3 * W ^ 3 := by ring
      _ ≤ W * W ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := (pow_succ' W 3).ge.trans (aux_sym_32 (by omega) (by omega))

end aux_sym_4729.AuxNs475.aux_sym_8252
