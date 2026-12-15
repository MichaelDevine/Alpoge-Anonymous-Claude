import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrixPart2
import Proofs.WittSubspace.FixedDegreeMonoLe116Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open Arithmetic2.RelativeForm.WittSubspaceNs546 WittSubspaceNs910
open AbcStatement (ht)
open Fintype (card)

namespace WittSubspaceNs728
variable {F : Type} [Field F] [NumberField F]

theorem log_height_le_lem_88 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mvpoly_poly_sum_ne_zero_lem_2 : ht (0 : F) = 0 := by simp [ht]

theorem log_height_log_eq_zero_lem_2 : ht (1 : F) = 0 := by simp [ht]

theorem log_height_eq_lem_14 (x : F) : ht x⁻¹ = ht x := by rw [ht, ht, Height.logHeight₁_inv]

theorem log_height_le_lem_20 (x : F) : ht (-x) = ht x := by rw [ht, ht, Height.logHeight₁_neg]

theorem finrank_ne_zero_lem_20 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem log_height_le_lem_132 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem log_height_le_lem_150 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← log_height_eq_lem_14 y]
  exact log_height_le_lem_132 x y⁻¹

theorem log_le_lem_156 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem log_sum_le_lem_126 {ι : Type} (t : Finset ι) (f : ι → F) :
    ht (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ht (f i) + t.card * Real.log 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mvpoly_poly_sum_ne_zero_lem_2]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := log_le_lem_156 (f a) (∑ i ∈ t, f i)
    push_cast
    linarith

theorem abs_le_lem_358 (x : F) (m : ℤ) : ht (x ^ m) ≤ m.natAbs * ht x := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp [finrank_ne_zero_lem_20]
  · simp [log_height_eq_lem_14, finrank_ne_zero_lem_20]

theorem log_le_lem_392 (n : ℕ) : ht (n : F) ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  induction n with
  | zero => simp [mvpoly_poly_sum_ne_zero_lem_2]
  | succ n ih =>
    push_cast
    have := log_le_lem_156 (n : F) 1
    rw [log_height_log_eq_zero_lem_2] at this
    linarith

theorem log_height_finrank_le_of_abs_lem_2 (n : ℤ) : ht (n : F) ≤ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using log_le_lem_392 (F := F) m
  · simpa [log_height_le_lem_20] using log_le_lem_392 (F := F) m

theorem finrank_log_le_lem_24 (n : ℕ) : ht (n : F) ≤ Real.log n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    simpa using fin_place_ne_zero_lem_6 w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  have core_arithmetic_eq_lem_15176 (v : InfinitePlace F) : v (n : F) = n := by simp
  simp only [hfin, finsum_zero, add_zero, core_arithmetic_eq_lem_15176, Real.log_of_nat_eq_posLog]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ hd.ne']

theorem inf_place_fin_place_exp_ne_zero_lem {a : ℝ} (ha : 0 ≤ a) : Real.posLog (max 1 a) = Real.posLog a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, Real.posLog_one, eq_comm, Real.posLog_eq_zero_iff, abs_of_nonneg ha]
    exact h
  · rw [max_eq_right h]

theorem witt_subspace_le_of_inf_place_fin_place_lem_4 {x u : F} {B : ℝ} (hu : u ≠ 0) (hB : 0 ≤ B)
    (hinf : ∀ w : InfinitePlace F, w x ≤ Real.exp B)
    (hfin : ∀ w : FinitePlace F, w x ≤ max 1 (w u⁻¹)) : ht x ≤ B + ht u := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) ≤ finrank ℚ F * B := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * B :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            ((Real.posLog_le_posLog (by linarith [apply_nonneg v x]) (hinf v)).trans
              (by rw [Real.posLog_eq_log
                    (by rw [abs_of_pos (Real.exp_pos B)]; exact Real.one_le_exp hB),
                Real.log_exp])) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hsum]
  have hle : ∀ w : FinitePlace F, Real.posLog (w x) ≤ Real.posLog (w u⁻¹) := fun w =>
    (Real.posLog_le_posLog (by linarith [apply_nonneg w x]) (hfin w)).trans
      (le_of_eq (inf_place_fin_place_exp_ne_zero_lem (apply_nonneg w _)))
  have hg : (fun w : FinitePlace F => Real.posLog (w u⁻¹)).HasFiniteSupport := by
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero hu)).subset fun w hw => ?_
    intro h1
    apply hw
    simp only [h1, Real.posLog_one]
  have hf : (fun w : FinitePlace F => Real.posLog (w x)).HasFiniteSupport := by
    refine hg.subset fun w hw => ?_
    intro h0
    apply hw
    exact le_antisymm (h0 ▸ hle w) Real.posLog_nonneg
  have hF := finsum_le_finsum hf hg hle
  have hU : ∑ᶠ w : FinitePlace F, Real.posLog (w u⁻¹) ≤ Height.logHeight₁ u⁻¹ := by
    rw [NumberField.logHeight₁_eq]
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v u⁻¹) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    linarith
  rw [← log_height_eq_lem_14 u, ht, ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne',
    NumberField.logHeight₁_eq]
  linarith

theorem combinatorics_graph_le_lem_1630 (hF : IsCoreArithmeticLePred296) (g : ℕ) :
    1000 ≤ (coreArithmeticDef_1626 0)^[10] g ∧ g ≤ (coreArithmeticDef_1626 0)^[10] g ∧ artinGaloisDef_40 0 1 ((g + 1) ^ 3) ≤ (coreArithmeticDef_1626 0)^[10] g ∧
      ((coreArithmeticDef_1626 0)^[10] g) ^ 16 ≤ artinGaloisDef_40 0 2 g := by
  obtain ⟨h_le_hyp_5482, -, h_step_hyp_28838⟩ := hF 0
  obtain ⟨hmono, deriv_coeff_nat_deg_le_lem_6, hmul, -⟩ := h_step_hyp_28838 (coreArithmeticDef_1626 0) h_le_hyp_5482
  have hQ : ∀ i j, i ≤ j → (coreArithmeticDef_1626 0)^[i] g ≤ (coreArithmeticDef_1626 0)^[j] g := fun i j h =>
    hmono i j g g h le_rfl
  have hsq : ∀ i x, x ≤ (coreArithmeticDef_1626 0)^[i] g → x ^ 2 ≤ (coreArithmeticDef_1626 0)^[i + 1] g := fun i x hx => by
    have h := (hmul i g x x hx hx).1
    have : x ^ 2 ≤ 1000 * (x + x + x * x + 1) := by nlinarith
    exact this.trans h
  have h_step_hyp_54196 : 1000 ≤ (coreArithmeticDef_1626 0)^[1] g := by
    have h := (hmul 0 g 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
    have e : 1000 * (0 + 0 + 0 * 0 + 1) = 1000 := by norm_num
    rw [e] at h
    exact h
  have h_step_hyp_36490 : (g + 1) ^ 3 ≤ (coreArithmeticDef_1626 0)^[1] g := by
    refine deriv_coeff_nat_deg_le_lem_6 0 g (g + 1) 3 ?_ (by norm_num)
    rw [Function.iterate_zero, id]
    omega
  have hH : artinGaloisDef_40 0 1 ((g + 1) ^ 3) ≤ (coreArithmeticDef_1626 0)^[10] g := by
    calc artinGaloisDef_40 0 1 ((g + 1) ^ 3) = (coreArithmeticDef_1626 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (coreArithmeticDef_1626 0)^[9] ((coreArithmeticDef_1626 0)^[1] g) := hmono _ _ _ _ le_rfl h_step_hyp_36490
      _ = (coreArithmeticDef_1626 0)^[9 + 1] g := (Function.iterate_add_apply _ 9 1 g).symm
  refine ⟨h_step_hyp_54196.trans (hQ 1 10 (by norm_num)), hQ 0 10 (by norm_num), hH, ?_⟩
  have h_norm_lt_hyp_22 := hsq 13 _ (hsq 12 _ (hsq 11 _ (hsq 10 _ le_rfl)))
  have e : ((coreArithmeticDef_1626 0)^[10] g) ^ 16 = (((((coreArithmeticDef_1626 0)^[10] g) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  exact h_norm_lt_hyp_22.trans (hQ 14 81 (by norm_num))

omit [NumberField F] in
theorem abs_le_lem_2438 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (⌈a / b⌉₊ : ℝ) * b ≤ a + b := by
  rcases hb.eq_or_lt with h | h
  · subst h; simp [ha]
  · have := Nat.ceil_lt_add_one (div_nonneg ha hb)
    calc (⌈a / b⌉₊ : ℝ) * b ≤ (a / b + 1) * b := mul_le_mul_of_nonneg_right this.le hb
      _ = a + b := by field_simp

theorem witt_subspace_le_of_matrix_lem_18 (hQ : IsSumLePred28 (artinGaloisDef_40 0 1)) (h_step_hyp_40528 : ArtinGaloisNs58) {n : ℕ} {ι : Type}
    [Fintype ι] (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ l k, ht (M l k) ≤ B) :
    (∀ l i, ht ((MatrixCardStruct M τ).1 l i) ≤ artinGaloisDef_40 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B) ∧
      ∀ i k, ht ((MatrixCardStruct M τ).2 i k) ≤ artinGaloisDef_40 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := by
  have hG : (0 : ℝ) ≤ artinGaloisDef_40 0 1 ((n + 1) ^ 2) := Nat.cast_nonneg _
  have hsum : ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ card ι * n * B := by
    calc ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ ∑ _q : ι × Fin n, B :=
          Finset.sum_le_sum fun q _ => hM q.1 q.2
      _ = card ι * n * B := by simp [Fintype.card_prod]
  have hquot : ∀ x : F, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) x →
      ht x ≤ artinGaloisDef_40 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := fun x hx =>
    ((hQ _ F (ι × Fin n) _ x hx).trans (mul_le_mul_of_nonneg_left (by linarith) hG)).trans
      (le_add_of_nonneg_right hB)
  have h_eq_hyp_5226 : (0 : ℝ) ≤ 1 + card ι * n * B := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card ι)) (Nat.cast_nonneg n)) hB
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x : F, ht x ≤ B → ht x ≤ artinGaloisDef_40 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B :=
    fun x hx => hx.trans (le_add_of_nonneg_left (mul_nonneg hG h_eq_hyp_5226))
  unfold MatrixCardStruct
  split_ifs with h
  · obtain ⟨Y, B', h_step_hyp_56102⟩ := h_step_hyp_40528 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
      PolynomialRingsNs46 M τ p.1 p.2) ⟨(Y, B'), h_step_hyp_56102⟩
    exact ⟨fun l i => hquot _ (hF.2.2.2.1 l i), fun i k => hquot _ (hF.2.2.2.2.1 i k)⟩
  · refine ⟨fun l i => polynomial_rings_le_of_mvpoly_poly_lem_152 _ (hM l i), fun i k => polynomial_rings_le_of_mvpoly_poly_lem_152 _ ?_⟩
    change ht ((1 : Matrix (Fin n) (Fin n) F) i k) ≤ B
    rw [Matrix.one_apply]
    split_ifs <;> simp [log_height_log_eq_zero_lem_2, mvpoly_poly_sum_ne_zero_lem_2, hB]

theorem witt_subspace_le_lem_1344 {ι : Type} [Fintype ι] [DecidableEq ι] {κ : WittSubspaceNs8 ι} {u : F} {W : ℕ}
    (hu : u ≠ 0) (h_step_hyp_4362 : κ.IsLinearRecurrenceEqZeroPred W) (a b : ι) : ht (finPlaceMatrixDef_2 κ u a b) ≤ ht u + 2 * W := by
  have hu0 := log_height_le_lem_88 u
  have he : ∀ l, ht (κ.e l : F) ≤ W := fun l =>
    (log_height_finrank_le_of_abs_lem_2 _).trans (by exact_mod_cast h_step_hyp_4362.1 l)
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have matrix_linear_le_lem_796 : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ ht u + 2 * W := by
    rintro x (rfl | rfl) <;> simp [mvpoly_poly_sum_ne_zero_lem_2, log_height_log_eq_zero_lem_2] <;> positivity
  by_cases hk : κ.kind = 1
  · have hM := matrix_eq_lem_216 (Int.cast_ne_zero.2 (h_step_hyp_4362.2.2 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [finPlaceMatrixDef_2, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixDef_252,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · linarith [log_height_le_lem_150 u (κ.e κ.i₀ : F), he κ.i₀]
    · linarith [log_height_le_lem_150 (-(κ.e a : F)) (κ.e κ.i₀ : F), log_height_le_lem_20 (κ.e a : F), he a, he κ.i₀]
    · rw [Matrix.one_apply]
      exact matrix_linear_le_lem_796 _ (by split_ifs <;> simp)
  · simp only [finPlaceMatrixDef_2, hk, ↓reduceIte, Matrix.one_apply]
    exact matrix_linear_le_lem_796 _ (by split_ifs <;> simp)

variable {s r : ℕ} {φ : Type}

theorem log_le_lem_1562 (d : WittSubspaceFactorsNs F s r) (matrix_eq_zero_lem_168 : 0 ≤ d.J) (h_abs_le_hyp_20 : 1 ≤ 10 * (d.K : ℝ) * d.T) :
    0 ≤ d.logDef_26 ∧ d.logDef_26 ≤ d.J + Real.log 2 := by
  have hy0 : 0 ≤ d.J / (10 * d.K * d.T) := div_nonneg matrix_eq_zero_lem_168 (by linarith)
  have h_step_hyp_6362 : d.J / (10 * d.K * d.T) ≤ d.J := div_le_self matrix_eq_zero_lem_168 h_abs_le_hyp_20
  have hpos : 0 < d.tensorLiouvilleDef_6 := Nat.ceil_pos.2 (Real.exp_pos _)
  have hle : (d.tensorLiouvilleDef_6 : ℝ) ≤ 2 * Real.exp (d.J / (10 * d.K * d.T)) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (d.J / (10 * d.K * d.T))).le
    have h2 := Real.one_le_exp hy0
    unfold WittSubspaceFactorsNs.tensorLiouvilleDef_6
    linarith
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  unfold WittSubspaceFactorsNs.logDef_26
  calc Real.log d.tensorLiouvilleDef_6 ≤ Real.log (2 * Real.exp (d.J / (10 * d.K * d.T))) :=
        Real.log_le_log (by exact_mod_cast hpos) hle
    _ = Real.log 2 + d.J / (10 * d.K * d.T) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ d.J + Real.log 2 := by linarith

theorem log_le_lem_580 (d : WittSubspaceFactorsNs F s r) (b : Bool) (j : ℕ) (k : Fin (s + r)) {Λ : ℝ}
    (hΛ : ∀ a, d.L a ≤ Λ) (h_le_hyp_6862 : 0 ≤ Λ) (hS : 0 ≤ d.logDef_26) :
    ht (d.computableDef_40 b ^ d.size j k) ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logDef_26 := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  cases b
  · simp only [WittSubspaceFactorsNs.computableDef_40, Bool.false_eq_true, ↓reduceIte, one_pow, log_height_log_eq_zero_lem_2]
    linarith
  · simp only [WittSubspaceFactorsNs.computableDef_40, ↓reduceIte]
    rw [finrank_ne_zero_lem_20, log_height_eq_lem_14]
    have mvpoly_poly_supp_mem_lem_114 : ht (d.tensorLiouvilleDef_6 : F) ≤ d.logDef_26 := finrank_log_le_lem_24 (F := F) d.tensorLiouvilleDef_6
    have log_height_finrank_log_le_lem_8 : (d.size j k : ℝ) * d.logDef_26 ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logDef_26 := by
      unfold WittSubspaceFactorsNs.size
      split_ifs with h
      · refine (abs_le_lem_2438 (add_nonneg (le_max_right _ _) polynomial_rings_mem_of_mvpoly_poly_lem_170) hS).trans ?_
        have := max_le (hΛ ⟨k, h.2⟩) h_le_hyp_6862
        linarith
      · exact (abs_le_lem_2438 polynomial_rings_mem_of_mvpoly_poly_lem_170 hS).trans (by linarith)
    calc (d.size j k : ℝ) * ht (d.tensorLiouvilleDef_6 : F) ≤ d.size j k * d.logDef_26 :=
          mul_le_mul_of_nonneg_left mvpoly_poly_supp_mem_lem_114 (Nat.cast_nonneg _)
      _ ≤ _ := log_height_finrank_log_le_lem_8

theorem witt_subspace_le_lem_542 (d : WittSubspaceFactorsNs F s r) (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hν : ∀ l a, ht (d.ν l a) ≤ B) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.matrixDef_10 π j l k) ≤ B := by
  unfold WittSubspaceFactorsNs.matrixDef_10
  split_ifs
  · exact hν _ _
  · rwa [log_height_log_eq_zero_lem_2]
  · rwa [mvpoly_poly_sum_ne_zero_lem_2]

theorem log_le_lem_1594 (d : WittSubspaceFactorsNs F s r) (ch : WittSubspaceStruct172 s r φ)
    (κ : WittSubspaceNs8 (Fin s ⊕ Fin r)) (j : ℕ) {ComplexAnalyticNs18 h_step_hyp_52906 IsPolynomialRingsNeZeroPred10 : ℝ} (h_le_hyp_8808 : 0 ≤ h_step_hyp_52906)
    (hs : ∀ a b, ht (finPlaceMatrixDef_2 κ (d.u κ.real) a b) ≤ ComplexAnalyticNs18) (hν : ∀ l a, ht (d.ν l a) ≤ h_step_hyp_52906)
    (core_arithmetic_eq_lem_15176 : ∀ k, ht (d.computableDef_40 κ.real ^ d.size j k) ≤ IsPolynomialRingsNeZeroPred10) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.matrixDef_386 ch κ j l k) ≤ (s + r) * (ComplexAnalyticNs18 + h_step_hyp_52906 + Real.log 2) + IsPolynomialRingsNeZeroPred10 := by
  unfold WittSubspaceFactorsNs.matrixDef_386
  rw [Matrix.mul_diagonal]
  refine (log_height_le_lem_132 _ _).trans (add_le_add ?_ (core_arithmetic_eq_lem_15176 k))
  rw [Matrix.mul_apply]
  refine (log_sum_le_lem_126 _ _).trans ?_
  have h : ∑ m, ht (finPlaceMatrixDef_2 κ (d.u κ.real) l m * d.matrixDef_10 (ch.π j) j m k) ≤
      ∑ _m : Fin s ⊕ Fin r, (ComplexAnalyticNs18 + h_step_hyp_52906) := Finset.sum_le_sum fun m _ =>
    (log_height_le_lem_132 _ _).trans (add_le_add (hs l m) (witt_subspace_le_lem_542 d _ j h_le_hyp_8808 hν m k))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linarith

theorem witt_subspace_le_of_inf_place_fin_place_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] {m K D W : ℕ} {x : ι → F} {J : ℝ}
    {u : Bool → F} {inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι} {κ₁ : FinitePlace F → WittSubspaceNs8 ι}
    {S : Finset (FinitePlace F)} {V : Matrix (Fin m) ι F} {ν : Matrix ι (Fin m) F}
    {L : Fin m → ℝ} (hK : IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S)
    (hMin : IsFinPlaceMatrixPropPred6 x V (fun w => finPlaceMatrixDef_2 (κ₁ w) (u false)) ν L) (hL : ∀ a, 0 ≤ L a)
    (l : ι) (a : Fin m) : ht (ν l a) ≤ L a + ht (u false) := by
  obtain ⟨hu, -, hfin, -⟩ := hK
  have hu0 := (hu false).1
  refine witt_subspace_le_of_inf_place_fin_place_lem_4 hu0 (hL a) (fun w => (hMin.2.2.1 l a).2 w) fun w => ?_
  obtain ⟨h_step_hyp_4362, -, -, -, -, -⟩ := hfin w
  have hΦ : ∀ i, w ((finPlaceMatrixDef_2 (κ₁ w) (u false) * ν) i a) ≤ 1 := fun i => (hMin.2.2.1 i a).1 w
  by_cases hk : (κ₁ w).kind = 1
  · have hM := matrix_eq_lem_216
      (Int.cast_ne_zero.2 (h_step_hyp_4362.2.2 hk) : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0) hu0
    have hs : finPlaceMatrixDef_2 (κ₁ w) (u false) = matrixDef_252 (κ₁ w).i₀ (κ₁ w).e (u false) := by
      simp only [finPlaceMatrixDef_2, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    rw [hs] at hΦ
    have hν : ν = Matrix.updateCol 1 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) *
        (matrixDef_252 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) := by
      rw [← Matrix.mul_assoc, hM, Matrix.one_mul]
    have hl : ν l a = (if l = (κ₁ w).i₀ then 0 else
        (matrixDef_252 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) l a) +
        ((κ₁ w).e l : F) / u false * (matrixDef_252 (κ₁ w).i₀ (κ₁ w).e (u false) * ν)
            (κ₁ w).i₀ a := by
      conv_lhs => rw [hν]
      exact matrix_eq_lem_2350 _ _ (fun i =>
          (matrixDef_252 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) i a) l
    rw [hl]
    refine (w.add_le _ _).trans (max_le_max ?_ ?_)
    · split_ifs
      · simp
      · exact hΦ l
    · rw [map_mul, map_div₀, div_eq_mul_inv, ← map_inv₀]
      calc w ((κ₁ w).e l : F) * w (u false)⁻¹ *
            w ((matrixDef_252 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) (κ₁ w).i₀ a)
          ≤ 1 * w (u false)⁻¹ * 1 := by
            gcongr
            · exact fin_place_ne_zero_lem_6 w _
            · exact hΦ _
        _ = w (u false)⁻¹ := by ring
  · have hs : finPlaceMatrixDef_2 (κ₁ w) (u false) = 1 := by simp [finPlaceMatrixDef_2, hk]
    rw [hs] at hΦ
    simpa using (hΦ l).trans (le_max_left _ _)

omit [NumberField F] in
theorem witt_subspace_le_lem_116 {N J : ℝ} (hN : 1000 ≤ N) (matrix_eq_zero_lem_168 : 0 ≤ J) (a : ℕ) :
    1000 * (N ^ a * J) ≤ N ^ (a + 1) * J := by
  have h0 : 0 ≤ N ^ a * J := mul_nonneg (pow_nonneg (by linarith) a) matrix_eq_zero_lem_168
  rw [pow_succ, mul_comm (N ^ a) N, mul_assoc]
  exact mul_le_mul_of_nonneg_right hN h0

end WittSubspaceNs728
open WittSubspaceNs728

theorem witt_subspace_eq_lem_1956 : WittSubspaceNs728 := by
  intro hF hQ h_step_hyp_40528 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨hk, hs, -, hK, h_step_hyp_27566, -, hKW, -, -, h_nat_deg_le_hyp_114, -, -, matrix_eq_zero_lem_168, hsum, -, h_eq_hyp_646, h_step_hyp_3712, hMin, hL, -⟩ := hP
  obtain ⟨h_step_hyp_54196, h_le_hyp_7400, hHN, h_dvd_hyp_186⟩ := combinatorics_graph_le_lem_1630 hF g
  generalize (coreArithmeticDef_1626 0)^[10] g = CoreArithmeticNs3504 at h_step_hyp_54196 h_le_hyp_7400 hHN h_dvd_hyp_186
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : ℝ, N = CoreArithmeticNs3504 := ⟨_, rfl⟩
  have hN : (1000 : ℝ) ≤ N := by rw [h_step_hyp_57466]; exact_mod_cast h_step_hyp_54196
  have val_fld_4070 : (0 : ℝ) ≤ N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hG : N ^ 16 ≤ (artinGaloisDef_40 0 2 g : ℝ) := by rw [h_step_hyp_57466]; exact_mod_cast h_dvd_hyp_186
  have h_le_hyp_4416 : d.K ≤ g := (Nat.lt_pow_self (by omega : 1 < d.K + 1)).le.trans (hKW.trans h_nat_deg_le_hyp_114)
  have hKN : (d.K : ℝ) ≤ N := by rw [h_step_hyp_57466]; exact_mod_cast h_le_hyp_4416.trans h_le_hyp_7400
  have h_le_hyp_8788 : (d.W : ℝ) ≤ N := by rw [h_step_hyp_57466]; exact_mod_cast h_nat_deg_le_hyp_114.trans h_le_hyp_7400
  have hnN : (s : ℝ) + r ≤ N := by rw [h_step_hyp_57466]; exact_mod_cast (hK.trans h_le_hyp_4416).trans h_le_hyp_7400
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ s + r := add_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg r)
  have hsN : (s : ℝ) ≤ N := by
    have : (s : ℝ) ≤ s + r := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  have h_le_hyp_1256 : (artinGaloisDef_40 0 1 ((g + 1) ^ 3) : ℝ) ≤ N := by rw [h_step_hyp_57466]; exact_mod_cast hHN
  have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfe : 0 ≤ finrankLogDef_14 F := by
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have h2 : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (Real.log_nonneg hD') (Nat.cast_nonneg _)
    unfold finrankLogDef_14
    positivity
  have hc1 : 1 ≤ height_2 c := by
    have h : 0 ≤ ∑ i, ht (c i) := Finset.sum_nonneg fun i _ => log_height_le_lem_88 (c i)
    unfold height_2
    linarith
  have val_fld_2938 : (1 : ℝ) ≤ artinGaloisDef_40 0 2 g := le_trans (one_le_pow₀ hN1) hG
  have h_step_hyp_17692 : height_2 c + finrankLogDef_14 F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) val_fld_2938) matrix_eq_zero_lem_168
  have hJ1 : 1 ≤ d.J := by linarith
  have h_lt_hyp_1466 : 0 ≤ d.J := by linarith
  have hst : ∀ a b : ℕ, a + 1 = b → 1000 * (N ^ a * d.J) ≤ N ^ b * d.J := fun a b h =>
    h ▸ witt_subspace_le_lem_116 hN h_lt_hyp_1466 a
  have hmo : ∀ {a b : ℕ}, a ≤ b → N ^ a * d.J ≤ N ^ b * d.J := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 h) h_lt_hyp_1466
  have hP0 : ∀ a : ℕ, 0 ≤ N ^ a * d.J := fun a => mul_nonneg (pow_nonneg val_fld_4070 a) h_lt_hyp_1466
  have h_le_hyp_12792 : ∀ a : ℕ, d.J ≤ N ^ a * d.J := fun a => by simpa using hmo (Nat.zero_le a)
  have hxs : ∑ l, ht (d.x l) ≤ N ^ 1 * d.J :=
    hsum.trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hKN h_lt_hyp_1466)
  have hx : ∀ l, ht (d.x l) ≤ N ^ 1 * d.J := fun l =>
    (Finset.single_le_sum (fun i _ => log_height_le_lem_88 (d.x i)) (Finset.mem_univ l)).trans hxs
  have hu : ∀ a, ht (d.u a) ≤ N ^ 2 * d.J := by
    intro a
    have h := (h_step_hyp_3712.1 a).2
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right hKN h_lt_hyp_1466
    have e : (6 * (d.K : ℝ) + 1) * d.J = 6 * (d.K * d.J) + d.J := by ring
    linarith [hst 1 2 rfl, hP0 1, h_le_hyp_12792 1]
  have h_step_hyp_15584 : ∀ a l, ht (V a l) ≤ N ^ 3 * d.J := by
    intro a l
    have hq := hQ _ F _ _ _ (h_eq_hyp_646 a l)
    rw [Fintype.sum_sum_type] at hq
    simp only [Sum.elim_inl, Sum.elim_inr] at hq
    have hc : 1 + ∑ i, ht (c i) ≤ d.J := by unfold height_2 at h_step_hyp_17692; linarith
    have hB : 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) ≤ N ^ 1 * d.J + N ^ 1 * d.J := by
      linarith [h_le_hyp_12792 1]
    have h0 : 0 ≤ 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => log_height_le_lem_88 (c i),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => log_height_le_lem_88 (d.x i)]
    have h1 := mul_le_mul h_le_hyp_1256 hB h0 val_fld_4070
    have h2 : N * (N ^ 1 * d.J + N ^ 1 * d.J) = 2 * (N ^ 2 * d.J) := by ring
    linarith [hst 2 3 rfl, hP0 2]
  have hlc : ∀ l b, ht (matrixMatrixDef_194 d.x V l b) ≤ N ^ 4 * d.J := fun l b => by
    have := log_height_le_lem_150 (V b l) (d.x l)
    unfold matrixMatrixDef_194
    linarith [h_step_hyp_15584 b l, hx l, hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hP0 3]
  have h_le_hyp_4022 : ∀ a, 0 ≤ d.L a := fun a =>
    le_trans (div_nonneg h_lt_hyp_1466 (Nat.cast_nonneg k)) (hL a).le
  have h_ne_zero_hyp_1758 : ∀ a, d.L a ≤ N ^ 7 * d.J := by
    intro a
    have h := hMin.2.2.2.1 a
    have hs1 : ∀ l, ∑ b, ht (matrixMatrixDef_194 d.x V l b) ≤ N * (N ^ 4 * d.J) := fun l =>
      (Finset.sum_le_sum fun b _ => hlc l b).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsN (hP0 4))
    have det_eq_lem_132 : ∑ l, ∑ b, ht (matrixMatrixDef_194 d.x V l b) ≤ N * (N * (N ^ 4 * d.J)) :=
      (Finset.sum_le_sum fun l _ => hs1 l).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        exact mul_le_mul_of_nonneg_right hnN (mul_nonneg val_fld_4070 (hP0 4)))
    have core_arithmetic_eq_lem_18972 : N * (N * (N ^ 4 * d.J)) = N ^ 6 * d.J := by ring
    linarith [hst 6 7 rfl, h_le_hyp_12792 6, hP0 6]
  have hν : ∀ l a, ht (d.ν l a) ≤ N ^ 8 * d.J := fun l a => by
    have := witt_subspace_le_of_inf_place_fin_place_lem_8 h_step_hyp_3712 hMin h_le_hyp_4022 l a
    linarith [h_ne_zero_hyp_1758 a, hu false, hmo (show 2 ≤ 7 by norm_num), hst 7 8 rfl, hP0 7]
  have h_abs_le_hyp_20 : 1 ≤ 10 * (d.K : ℝ) * d.T := by
    have h1 : (1 : ℝ) ≤ d.K := by exact_mod_cast (show 1 ≤ d.K by omega)
    have h2 : (1 : ℝ) ≤ d.T := by exact_mod_cast (show 1 ≤ d.T by omega)
    have := mul_le_mul h1 h2 zero_le_one (by linarith)
    linarith
  obtain ⟨hS0, hS1⟩ := log_le_lem_1562 d h_lt_hyp_1466 h_abs_le_hyp_20
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have core_arithmetic_eq_lem_15176 : ∀ b, ht (d.computableDef_40 b) ≤ N ^ 1 * d.J := by
    intro b
    cases b
    · simp only [WittSubspaceFactorsNs.computableDef_40, Bool.false_eq_true, ↓reduceIte, log_height_log_eq_zero_lem_2]; exact hP0 1
    · simp only [WittSubspaceFactorsNs.computableDef_40, ↓reduceIte, log_height_eq_lem_14]
      have := finrank_log_le_lem_24 (F := F) d.tensorLiouvilleDef_6
      have : Real.log d.tensorLiouvilleDef_6 = d.logDef_26 := rfl
      linarith [h_le_hyp_12792 0, hst 0 1 rfl, hP0 0]
  have hvp : ∀ b j IsCoreArithmeticLePred110, ht (d.computableDef_40 b ^ d.size j IsCoreArithmeticLePred110) ≤ N ^ 8 * d.J := by
    intro b j IsCoreArithmeticLePred110
    have h := log_le_lem_580 d b j IsCoreArithmeticLePred110 h_ne_zero_hyp_1758 (hP0 7) hS0
    have hsq : (((s + r) ^ 2 : ℕ) : ℝ) ≤ N ^ 2 := by
      push_cast; exact pow_le_pow_left₀ core_arithmetic_le_lem_1142 hnN 2
    have h2 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ N ^ 2 * d.J :=
      mul_le_mul hsq (polynomial_rings_mem_of_mvpoly_poly_lem_170.trans hJ1) (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hmo (show 2 ≤ 7 by norm_num), h_le_hyp_12792 7, hst 7 8 rfl, hP0 7]
  have hsF : ∀ f a b, ht (finPlaceMatrixDef_2 (ch.shape f) (d.u (ch.shape f).real) a b) ≤ N ^ 3 * d.J := by
    intro f a b
    have := witt_subspace_le_lem_1344 (h_step_hyp_3712.1 (ch.shape f).real).1 (hC.1 f) a b
    have val_fld_2744 : 2 * (d.W : ℝ) ≤ 2 * (N ^ 1 * d.J) := by
      have h := mul_le_mul_of_nonneg_right h_le_hyp_8788 h_lt_hyp_1466
      have h' : (d.W : ℝ) ≤ d.W * d.J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
      linarith
    linarith [hu (ch.shape f).real, hmo (show 1 ≤ 2 by norm_num), hst 2 3 rfl, hP0 2]
  have hM : ∀ f j l IsCoreArithmeticLePred110, ht (d.matrixDef_386 ch (ch.shape f) j l IsCoreArithmeticLePred110) ≤ N ^ 10 * d.J := by
    intro f j l IsCoreArithmeticLePred110
    have h := log_le_lem_1594 d ch (ch.shape f) j (hP0 8) (hsF f) hν (hvp _ j) l IsCoreArithmeticLePred110
    have hB : N ^ 3 * d.J + N ^ 8 * d.J + Real.log 2 ≤ 3 * (N ^ 8 * d.J) := by
      linarith [hmo (show 3 ≤ 8 by norm_num), h_le_hyp_12792 8]
    have h1 := mul_le_mul hnN hB (by linarith [hP0 3, hP0 8, h_log_eq_hyp_6]) val_fld_4070
    have core_arithmetic_eq_lem_2660 : N * (3 * (N ^ 8 * d.J)) = 3 * (N ^ 9 * d.J) := by ring
    linarith [hmo (show 8 ≤ 9 by norm_num), hst 9 10 rfl, hP0 9]
  have hfac : ∀ f (j : ℕ), (∀ l i, ht ((d.matrixDef_744 ch f j).1 l i) ≤ N ^ 14 * d.J) ∧
      ∀ i IsCoreArithmeticLePred110, ht ((d.matrixDef_744 ch f j).2 i IsCoreArithmeticLePred110) ≤ N ^ 14 * d.J := by
    intro f j
    have h := witt_subspace_le_of_matrix_lem_18 hQ h_step_hyp_40528 (d.matrixDef_386 ch (ch.shape f) j)
      (ch.order f (Fin.ofNat _ j)) (hP0 10) (hM f j)
    have hlv : (artinGaloisDef_40 0 1 ((s + r + 1) ^ 2) : ℝ) ≤ N := by
      refine le_trans ?_ h_le_hyp_1256
      have : (s + r + 1) ^ 2 ≤ (g + 1) ^ 3 := by
        have h1 : s + r + 1 ≤ g + 1 := by omega
        calc (s + r + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact_mod_cast ((hF 0).2.2 (coreArithmeticDef_1626 0) (hF 0).1).1 (9 ^ 1) (9 ^ 1) _ _ le_rfl this
    have hcard : (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
        N ^ 12 * d.J := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      have := mul_le_mul (mul_le_mul hnN hnN core_arithmetic_le_lem_1142 val_fld_4070) (le_refl (N ^ 10 * d.J))
        (hP0 10) (mul_nonneg val_fld_4070 val_fld_4070)
      have e : N * N * (N ^ 10 * d.J) = N ^ 12 * d.J := by ring
      linarith
    have hB : (artinGaloisDef_40 0 1 ((s + r + 1) ^ 2) : ℝ) *
        (1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J)) + N ^ 10 * d.J ≤
        N ^ 14 * d.J := by
      have h1 : 1 + (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
          2 * (N ^ 12 * d.J) := by linarith [h_le_hyp_12792 12, hP0 12]
      have hc0 : (0 : ℝ) ≤ 1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) := by
        have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card (Fin s ⊕ Fin r)))
          (Nat.cast_nonneg (s + r))) (hP0 10)
        linarith
      have h2 := mul_le_mul hlv h1 hc0 val_fld_4070
      have e : N * (2 * (N ^ 12 * d.J)) = 2 * (N ^ 13 * d.J) := by ring
      linarith [hmo (show 10 ≤ 13 by norm_num), hst 13 14 rfl, hP0 13]
    unfold WittSubspaceFactorsNs.matrixDef_744
    exact ⟨fun l i => (h.1 l i).trans hB, fun i IsCoreArithmeticLePred110 => (h.2 i IsCoreArithmeticLePred110).trans hB⟩
  have key : ∀ a : ℕ, a ≤ 14 → ∀ y : F, ht y ≤ N ^ a * d.J → ht y ≤ artinGaloisDef_40 0 2 g * d.J :=
    fun a ha y hy => hy.trans ((hmo (ha.trans (by norm_num : 14 ≤ 16))).trans
      (mul_le_mul_of_nonneg_right hG h_lt_hyp_1466))
  refine ⟨fun l => ⟨key 1 (by norm_num) _ (hx l), fun IsCoreArithmeticLePred110 => key 8 (by norm_num) _ (hν l IsCoreArithmeticLePred110)⟩,
    fun a => ⟨key 2 (by norm_num) _ (hu a), key 1 (by norm_num) _ (core_arithmetic_eq_lem_15176 a)⟩, fun j f i => ?_⟩
  have h_step_hyp_4362 := hC.1 f
  have hu' : ∀ l, ht (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)) ≤ N ^ 4 * d.J := by
    intro l
    have h1 := log_height_le_lem_132 (d.x l) (d.u (ch.shape f).real ^ (-(ch.shape f).e l))
    have h2 := abs_le_lem_358 (d.u (ch.shape f).real) (-(ch.shape f).e l)
    have h3 : ((-(ch.shape f).e l).natAbs : ℝ) ≤ N := by
      rw [Int.natAbs_neg]; exact le_trans (by exact_mod_cast h_step_hyp_4362.1 l) h_le_hyp_8788
    have h4 := mul_le_mul h3 (hu (ch.shape f).real) (log_height_le_lem_88 _) val_fld_4070
    have matrix_linear_eq_lem_9940 : N * (N ^ 2 * d.J) = N ^ 3 * d.J := by ring
    linarith [hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hx l, hP0 3]
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · refine key 2 (by norm_num) _ ?_
    simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef] using hu (ch.shape f).real
  · refine key 4 (by norm_num) _ ?_
    simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef] using hu' l
  · refine key 5 (by norm_num) _ ?_
    simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, Sum.elim_inl, Sum.elim_inr]
    refine (log_height_le_lem_150 _ _).trans ?_
    have h1 : ht (d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0)) ≤
        N ^ 2 * d.J := by
      split_ifs
      · rw [pow_one]; exact hu _
      · rw [pow_zero, log_height_log_eq_zero_lem_2]; exact hP0 2
    linarith [hu' l, hmo (show 2 ≤ 4 by norm_num), hst 4 5 rfl, hP0 4]
  · refine key 14 le_rfl _ ?_
    simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · exact (hfac f _).1 _ _
    · rw [mvpoly_poly_sum_ne_zero_lem_2]; exact hP0 14
  · refine key 14 le_rfl _ ?_
    simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · rw [mvpoly_poly_sum_ne_zero_lem_2]; exact hP0 14
    · exact (hfac f _).1 _ _
  · refine key 1 (by norm_num) _ ?_
    simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef] using core_arithmetic_eq_lem_15176 (ch.shape f).real
  · refine key 14 le_rfl _ ?_
    simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef] using (hfac f _).2 q.1 q.2

end Arithmetic2.FixedDegree
