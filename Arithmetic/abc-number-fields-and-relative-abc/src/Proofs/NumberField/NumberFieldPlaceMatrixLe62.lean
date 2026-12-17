import Proofs.NumberField.NumberFieldPlaceMvpoly144
import Proofs.NumberField.NumberFieldPlaceMatrixMono4

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_5167.AuxNs108.AuxNs3317 AuxNs5225
open aux_sym_4157 (ht)
open Fintype (card)

namespace AuxNs4299
variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_6339 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_sym_2091 : ht (0 : F) = 0 := by simp [ht]

theorem aux_sym_7452 : ht (1 : F) = 0 := by simp [ht]

theorem aux_lem_7544 (x : F) : ht x⁻¹ = ht x := by rw [ht, ht, Height.logHeight₁_inv]

theorem aux_sym_1665 (x : F) : ht (-x) = ht x := by rw [ht, ht, Height.logHeight₁_neg]

theorem aux_eq_lem_12976 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem aux_sym_8418 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem aux_le_lem_9477 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← aux_lem_7544 y]
  exact aux_sym_8418 x y⁻¹

theorem aux_le_lem_992 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem sum_le_of_finset_lem_83 {ι : Type} (t : Finset ι) (f : ι → F) :
    ht (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ht (f i) + t.card * Real.log 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [aux_sym_2091]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := aux_le_lem_992 (f a) (∑ i ∈ t, f i)
    push_cast
    linarith

theorem aux_le_lem_1599 (x : F) (m : ℤ) : ht (x ^ m) ≤ m.natAbs * ht x := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp [aux_eq_lem_12976]
  · simp [aux_lem_7544, aux_eq_lem_12976]

theorem aux_sym_2843 (n : ℕ) : ht (n : F) ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  induction n with
  | zero => simp [aux_sym_2091]
  | succ n ih =>
    push_cast
    have := aux_le_lem_992 (n : F) 1
    rw [aux_sym_7452] at this
    linarith

theorem aux_le_lem_4174 (n : ℤ) : ht (n : F) ≤ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using aux_sym_2843 (F := F) m
  · simpa [aux_sym_1665] using aux_sym_2843 (F := F) m

theorem log_le_lem_310 (n : ℕ) : ht (n : F) ≤ Real.log n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    simpa using aux_le_lem_6103 w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  have aux_sym_6589 (v : InfinitePlace F) : v (n : F) = n := by simp
  simp only [hfin, finsum_zero, add_zero, aux_sym_6589, Real.log_of_nat_eq_posLog]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ hd.ne']

theorem aux_eq_lem_4158 {a : ℝ} (ha : 0 ≤ a) : Real.posLog (max 1 a) = Real.posLog a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, Real.posLog_one, eq_comm, Real.posLog_eq_zero_iff, abs_of_nonneg ha]
    exact h
  · rw [max_eq_right h]

theorem le_of_place_exp_lem_5 {x u : F} {B : ℝ} (hu : u ≠ 0) (hB : 0 ≤ B)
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
      (le_of_eq (aux_eq_lem_4158 (apply_nonneg w _)))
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
  rw [← aux_lem_7544 u, ht, ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne',
    NumberField.logHeight₁_eq]
  linarith

theorem aux_le_lem_5541 (hF : auxDef_8382) (g : ℕ) :
    1000 ≤ (aux_sym_6031 0)^[10] g ∧ g ≤ (aux_sym_6031 0)^[10] g ∧ aux_sym_217 0 1 ((g + 1) ^ 3) ≤ (aux_sym_6031 0)^[10] g ∧
      ((aux_sym_6031 0)^[10] g) ^ 16 ≤ aux_sym_217 0 2 g := by
  obtain ⟨h_step_19720, -, h_step_25479⟩ := hF 0
  obtain ⟨hmono, aux_sym_5406, hmul, -⟩ := h_step_25479 (aux_sym_6031 0) h_step_19720
  have hQ : ∀ i j, i ≤ j → (aux_sym_6031 0)^[i] g ≤ (aux_sym_6031 0)^[j] g := fun i j h =>
    hmono i j g g h le_rfl
  have hsq : ∀ i x, x ≤ (aux_sym_6031 0)^[i] g → x ^ 2 ≤ (aux_sym_6031 0)^[i + 1] g := fun i x hx => by
    have h := (hmul i g x x hx hx).1
    have : x ^ 2 ≤ 1000 * (x + x + x * x + 1) := by nlinarith
    exact this.trans h
  have h_step_47979 : 1000 ≤ (aux_sym_6031 0)^[1] g := by
    have h := (hmul 0 g 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
    have e : 1000 * (0 + 0 + 0 * 0 + 1) = 1000 := by norm_num
    rw [e] at h
    exact h
  have h_step_32201 : (g + 1) ^ 3 ≤ (aux_sym_6031 0)^[1] g := by
    refine aux_sym_5406 0 g (g + 1) 3 ?_ (by norm_num)
    rw [Function.iterate_zero, id]
    omega
  have hH : aux_sym_217 0 1 ((g + 1) ^ 3) ≤ (aux_sym_6031 0)^[10] g := by
    calc aux_sym_217 0 1 ((g + 1) ^ 3) = (aux_sym_6031 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (aux_sym_6031 0)^[9] ((aux_sym_6031 0)^[1] g) := hmono _ _ _ _ le_rfl h_step_32201
      _ = (aux_sym_6031 0)^[9 + 1] g := (Function.iterate_add_apply _ 9 1 g).symm
  refine ⟨h_step_47979.trans (hQ 1 10 (by norm_num)), hQ 0 10 (by norm_num), hH, ?_⟩
  have h_step_17156 := hsq 13 _ (hsq 12 _ (hsq 11 _ (hsq 10 _ le_rfl)))
  have e : ((aux_sym_6031 0)^[10] g) ^ 16 = (((((aux_sym_6031 0)^[10] g) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  exact h_step_17156.trans (hQ 14 81 (by norm_num))

omit [NumberField F] in
theorem aux_le_lem_10601 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (⌈a / b⌉₊ : ℝ) * b ≤ a + b := by
  rcases hb.eq_or_lt with h | h
  · subst h; simp [ha]
  · have := Nat.ceil_lt_add_one (div_nonneg ha hb)
    calc (⌈a / b⌉₊ : ℝ) * b ≤ (a / b + 1) * b := mul_le_mul_of_nonneg_right this.le hb
      _ = a + b := by field_simp

theorem card_le_of_matrix_lem_5 (hQ : numberFieldSumDef_3 (aux_sym_217 0 1)) (h_step_35789 : AuxNs277) {n : ℕ} {ι : Type}
    [Fintype ι] (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ l k, ht (M l k) ≤ B) :
    (∀ l i, ht ((aux_decl_115 M τ).1 l i) ≤ aux_sym_217 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B) ∧
      ∀ i k, ht ((aux_decl_115 M τ).2 i k) ≤ aux_sym_217 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := by
  have hG : (0 : ℝ) ≤ aux_sym_217 0 1 ((n + 1) ^ 2) := Nat.cast_nonneg _
  have hsum : ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ card ι * n * B := by
    calc ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ ∑ _q : ι × Fin n, B :=
          Finset.sum_le_sum fun q _ => hM q.1 q.2
      _ = card ι * n * B := by simp [Fintype.card_prod]
  have hquot : ∀ x : F, AuxNs6360 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) x →
      ht x ≤ aux_sym_217 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := fun x hx =>
    ((hQ _ F (ι × Fin n) _ x hx).trans (mul_le_mul_of_nonneg_left (by linarith) hG)).trans
      (le_add_of_nonneg_right hB)
  have h_step_30259 : (0 : ℝ) ≤ 1 + card ι * n * B := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card ι)) (Nat.cast_nonneg n)) hB
    linarith
  have aux_sym_8976 : ∀ x : F, ht x ≤ B → ht x ≤ aux_sym_217 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B :=
    fun x hx => hx.trans (le_add_of_nonneg_left (mul_nonneg hG h_step_30259))
  unfold aux_decl_115
  split_ifs with h
  · obtain ⟨Y, B', h_step_49671⟩ := h_step_35789 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
      AuxNs169 M τ p.1 p.2) ⟨(Y, B'), h_step_49671⟩
    exact ⟨fun l i => hquot _ (hF.2.2.2.1 l i), fun i k => hquot _ (hF.2.2.2.2.1 i k)⟩
  · refine ⟨fun l i => aux_sym_8976 _ (hM l i), fun i k => aux_sym_8976 _ ?_⟩
    change ht ((1 : Matrix (Fin n) (Fin n) F) i k) ≤ B
    rw [Matrix.one_apply]
    split_ifs <;> simp [aux_sym_7452, aux_sym_2091, hB]

theorem aux_le_lem_10678 {ι : Type} [Fintype ι] [DecidableEq ι] {κ : AuxNs38 ι} {u : F} {W : ℕ}
    (hu : u ≠ 0) (h_step_3829 : κ.auxDef_3529 W) (a b : ι) : ht (matrixDef_245 κ u a b) ≤ ht u + 2 * W := by
  have hu0 := aux_sym_6339 u
  have he : ∀ l, ht (κ.e l : F) ≤ W := fun l =>
    (aux_le_lem_4174 _).trans (by exact_mod_cast h_step_3829.1 l)
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have aux_sym_3753 : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ ht u + 2 * W := by
    rintro x (rfl | rfl) <;> simp [aux_sym_2091, aux_sym_7452] <;> positivity
  by_cases hk : κ.kind = 1
  · have hM := matrix_eq_lem_28 (Int.cast_ne_zero.2 (h_step_3829.2.2 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [matrixDef_245, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixDef_89,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · linarith [aux_le_lem_9477 u (κ.e κ.i₀ : F), he κ.i₀]
    · linarith [aux_le_lem_9477 (-(κ.e a : F)) (κ.e κ.i₀ : F), aux_sym_1665 (κ.e a : F), he a, he κ.i₀]
    · rw [Matrix.one_apply]
      exact aux_sym_3753 _ (by split_ifs <;> simp)
  · simp only [matrixDef_245, hk, ↓reduceIte, Matrix.one_apply]
    exact aux_sym_3753 _ (by split_ifs <;> simp)

variable {s r : ℕ} {φ : Type}

theorem aux_le_lem_10084 (d : aux_sym_3910 F s r) (aux_sym_5952 : 0 ≤ d.J) (h_step_2236 : 1 ≤ 10 * (d.K : ℝ) * d.T) :
    0 ≤ d.logDef_37 ∧ d.logDef_37 ≤ d.J + Real.log 2 := by
  have hy0 : 0 ≤ d.J / (10 * d.K * d.T) := div_nonneg aux_sym_5952 (by linarith)
  have h_step_5562 : d.J / (10 * d.K * d.T) ≤ d.J := div_le_self aux_sym_5952 h_step_2236
  have hpos : 0 < d.aux_sym_226 := Nat.ceil_pos.2 (Real.exp_pos _)
  have hle : (d.aux_sym_226 : ℝ) ≤ 2 * Real.exp (d.J / (10 * d.K * d.T)) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (d.J / (10 * d.K * d.T))).le
    have h2 := Real.one_le_exp hy0
    unfold aux_sym_3910.aux_sym_226
    linarith
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  unfold aux_sym_3910.logDef_37
  calc Real.log d.aux_sym_226 ≤ Real.log (2 * Real.exp (d.J / (10 * d.K * d.T))) :=
        Real.log_le_log (by exact_mod_cast hpos) hle
    _ = Real.log 2 + d.J / (10 * d.K * d.T) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ d.J + Real.log 2 := by linarith

theorem log_le_lem_290 (d : aux_sym_3910 F s r) (b : Bool) (j : ℕ) (k : Fin (s + r)) {Λ : ℝ}
    (hΛ : ∀ a, d.L a ≤ Λ) (h_step_24673 : 0 ≤ Λ) (hS : 0 ≤ d.logDef_37) :
    ht (d.aux_sym_9852 b ^ d.size j k) ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logDef_37 := by
  have aux_sym_7560 : 0 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  cases b
  · simp only [aux_sym_3910.aux_sym_9852, Bool.false_eq_true, ↓reduceIte, one_pow, aux_sym_7452]
    linarith
  · simp only [aux_sym_3910.aux_sym_9852, ↓reduceIte]
    rw [aux_eq_lem_12976, aux_lem_7544]
    have aux_sym_9897 : ht (d.aux_sym_226 : F) ≤ d.logDef_37 := log_le_lem_310 (F := F) d.aux_sym_226
    have aux_sym_2965 : (d.size j k : ℝ) * d.logDef_37 ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logDef_37 := by
      unfold aux_sym_3910.size
      split_ifs with h
      · refine (aux_le_lem_10601 (add_nonneg (le_max_right _ _) aux_sym_7560) hS).trans ?_
        have := max_le (hΛ ⟨k, h.2⟩) h_step_24673
        linarith
      · exact (aux_le_lem_10601 aux_sym_7560 hS).trans (by linarith)
    calc (d.size j k : ℝ) * ht (d.aux_sym_226 : F) ≤ d.size j k * d.logDef_37 :=
          mul_le_mul_of_nonneg_left aux_sym_9897 (Nat.cast_nonneg _)
      _ ≤ _ := aux_sym_2965

theorem aux_le_lem_4273 (d : aux_sym_3910 F s r) (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hν : ∀ l a, ht (d.ν l a) ≤ B) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.aux_sym_288 π j l k) ≤ B := by
  unfold aux_sym_3910.aux_sym_288
  split_ifs
  · exact hν _ _
  · rwa [aux_sym_7452]
  · rwa [aux_sym_2091]

theorem log_le_lem_853 (d : aux_sym_3910 F s r) (ch : AuxStruct183 s r φ)
    (κ : AuxNs38 (Fin s ⊕ Fin r)) (j : ℕ) {AuxStruct50 h_step_46847 aux_sym_1942 : ℝ} (h_step_31519 : 0 ≤ h_step_46847)
    (hs : ∀ a b, ht (matrixDef_245 κ (d.u κ.real) a b) ≤ AuxStruct50) (hν : ∀ l a, ht (d.ν l a) ≤ h_step_46847)
    (aux_sym_6589 : ∀ k, ht (d.aux_sym_9852 κ.real ^ d.size j k) ≤ aux_sym_1942) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.aux_sym_3876 ch κ j l k) ≤ (s + r) * (AuxStruct50 + h_step_46847 + Real.log 2) + aux_sym_1942 := by
  unfold aux_sym_3910.aux_sym_3876
  rw [Matrix.mul_diagonal]
  refine (aux_sym_8418 _ _).trans (add_le_add ?_ (aux_sym_6589 k))
  rw [Matrix.mul_apply]
  refine (sum_le_of_finset_lem_83 _ _).trans ?_
  have h : ∑ m, ht (matrixDef_245 κ (d.u κ.real) l m * d.aux_sym_288 (ch.π j) j m k) ≤
      ∑ _m : Fin s ⊕ Fin r, (AuxStruct50 + h_step_46847) := Finset.sum_le_sum fun m _ =>
    (aux_sym_8418 _ _).trans (add_le_add (hs l m) (aux_le_lem_4273 d _ j h_step_31519 hν m k))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linarith

theorem le_of_place_matrix_lem_7 {ι : Type} [Fintype ι] [DecidableEq ι] {m K D W : ℕ} {x : ι → F} {J : ℝ}
    {u : Bool → F} {aux_sym_6518 : InfinitePlace F → AuxNs38 ι} {κ₁ : FinitePlace F → AuxNs38 ι}
    {S : Finset (FinitePlace F)} {V : Matrix (Fin m) ι F} {ν : Matrix ι (Fin m) F}
    {L : Fin m → ℝ} (hK : placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S)
    (hMin : placeMatrixDetDef_7 x V (fun w => matrixDef_245 (κ₁ w) (u false)) ν L) (hL : ∀ a, 0 ≤ L a)
    (l : ι) (a : Fin m) : ht (ν l a) ≤ L a + ht (u false) := by
  obtain ⟨hu, -, hfin, -⟩ := hK
  have hu0 := (hu false).1
  refine le_of_place_exp_lem_5 hu0 (hL a) (fun w => (hMin.2.2.1 l a).2 w) fun w => ?_
  obtain ⟨h_step_3829, -, -, -, -, -⟩ := hfin w
  have hΦ : ∀ i, w ((matrixDef_245 (κ₁ w) (u false) * ν) i a) ≤ 1 := fun i => (hMin.2.2.1 i a).1 w
  by_cases hk : (κ₁ w).kind = 1
  · have hM := matrix_eq_lem_28
      (Int.cast_ne_zero.2 (h_step_3829.2.2 hk) : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0) hu0
    have hs : matrixDef_245 (κ₁ w) (u false) = matrixDef_89 (κ₁ w).i₀ (κ₁ w).e (u false) := by
      simp only [matrixDef_245, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    rw [hs] at hΦ
    have hν : ν = Matrix.updateCol 1 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) *
        (matrixDef_89 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) := by
      rw [← Matrix.mul_assoc, hM, Matrix.one_mul]
    have hl : ν l a = (if l = (κ₁ w).i₀ then 0 else
        (matrixDef_89 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) l a) +
        ((κ₁ w).e l : F) / u false * (matrixDef_89 (κ₁ w).i₀ (κ₁ w).e (u false) * ν)
            (κ₁ w).i₀ a := by
      conv_lhs => rw [hν]
      exact matrix_eq_lem_269 _ _ (fun i =>
          (matrixDef_89 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) i a) l
    rw [hl]
    refine (w.add_le _ _).trans (max_le_max ?_ ?_)
    · split_ifs
      · simp
      · exact hΦ l
    · rw [map_mul, map_div₀, div_eq_mul_inv, ← map_inv₀]
      calc w ((κ₁ w).e l : F) * w (u false)⁻¹ *
            w ((matrixDef_89 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) (κ₁ w).i₀ a)
          ≤ 1 * w (u false)⁻¹ * 1 := by
            gcongr
            · exact aux_le_lem_6103 w _
            · exact hΦ _
        _ = w (u false)⁻¹ := by ring
  · have hs : matrixDef_245 (κ₁ w) (u false) = 1 := by simp [matrixDef_245, hk]
    rw [hs] at hΦ
    simpa using (hΦ l).trans (le_max_left _ _)

omit [NumberField F] in
theorem aux_lem_3561 {N J : ℝ} (hN : 1000 ≤ N) (aux_sym_5952 : 0 ≤ J) (a : ℕ) :
    1000 * (N ^ a * J) ≤ N ^ (a + 1) * J := by
  have h0 : 0 ≤ N ^ a * J := mul_nonneg (pow_nonneg (by linarith) a) aux_sym_5952
  rw [pow_succ, mul_comm (N ^ a) N, mul_assoc]
  exact mul_le_mul_of_nonneg_right hN h0

end AuxNs4299
open AuxNs4299

theorem aux_lem_18260 : AuxNs4299 := by
  intro hF hQ h_step_35789 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨hk, hs, -, hK, h_step_24382, -, hKW, -, -, h_step_53399, -, -, aux_sym_5952, hsum, -, h_step_3948, h_step_3267, hMin, hL, -⟩ := hP
  obtain ⟨h_step_47979, h_step_26496, hHN, h_step_41074⟩ := aux_le_lem_5541 hF g
  generalize (aux_sym_6031 0)^[10] g = aux_sym_9563 at h_step_47979 h_step_26496 hHN h_step_41074
  obtain ⟨N, h_step_50861⟩ : ∃ N : ℝ, N = aux_sym_9563 := ⟨_, rfl⟩
  have hN : (1000 : ℝ) ≤ N := by rw [h_step_50861]; exact_mod_cast h_step_47979
  have aux_sym_6804 : (0 : ℝ) ≤ N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hG : N ^ 16 ≤ (aux_sym_217 0 2 g : ℝ) := by rw [h_step_50861]; exact_mod_cast h_step_41074
  have h_step_16155 : d.K ≤ g := (Nat.lt_pow_self (by omega : 1 < d.K + 1)).le.trans (hKW.trans h_step_53399)
  have hKN : (d.K : ℝ) ≤ N := by rw [h_step_50861]; exact_mod_cast h_step_16155.trans h_step_26496
  have h_step_31419 : (d.W : ℝ) ≤ N := by rw [h_step_50861]; exact_mod_cast h_step_53399.trans h_step_26496
  have hnN : (s : ℝ) + r ≤ N := by rw [h_step_50861]; exact_mod_cast (hK.trans h_step_16155).trans h_step_26496
  have aux_sym_1930 : (0 : ℝ) ≤ s + r := add_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg r)
  have hsN : (s : ℝ) ≤ N := by
    have : (s : ℝ) ≤ s + r := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  have h_step_4610 : (aux_sym_217 0 1 ((g + 1) ^ 3) : ℝ) ≤ N := by rw [h_step_50861]; exact_mod_cast hHN
  have h_step_11388 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfe : 0 ≤ aux_sym_7889 F := by
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have h2 : 0 ≤ numberFieldFinrankLogDef_102 F := div_nonneg (Real.log_nonneg hD') (Nat.cast_nonneg _)
    unfold aux_sym_7889
    positivity
  have hc1 : 1 ≤ aux_decl_136 c := by
    have h : 0 ≤ ∑ i, ht (c i) := Finset.sum_nonneg fun i _ => aux_sym_6339 (c i)
    unfold aux_decl_136
    linarith
  have aux_sym_4939 : (1 : ℝ) ≤ aux_sym_217 0 2 g := le_trans (one_le_pow₀ hN1) hG
  have h_step_15598 : aux_decl_136 c + aux_sym_7889 F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) aux_sym_4939) aux_sym_5952
  have hJ1 : 1 ≤ d.J := by linarith
  have h_step_35628 : 0 ≤ d.J := by linarith
  have hst : ∀ a b : ℕ, a + 1 = b → 1000 * (N ^ a * d.J) ≤ N ^ b * d.J := fun a b h =>
    h ▸ aux_lem_3561 hN h_step_35628 a
  have hmo : ∀ {a b : ℕ}, a ≤ b → N ^ a * d.J ≤ N ^ b * d.J := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 h) h_step_35628
  have hP0 : ∀ a : ℕ, 0 ≤ N ^ a * d.J := fun a => mul_nonneg (pow_nonneg aux_sym_6804 a) h_step_35628
  have h_step_45966 : ∀ a : ℕ, d.J ≤ N ^ a * d.J := fun a => by simpa using hmo (Nat.zero_le a)
  have hxs : ∑ l, ht (d.x l) ≤ N ^ 1 * d.J :=
    hsum.trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hKN h_step_35628)
  have hx : ∀ l, ht (d.x l) ≤ N ^ 1 * d.J := fun l =>
    (Finset.single_le_sum (fun i _ => aux_sym_6339 (d.x i)) (Finset.mem_univ l)).trans hxs
  have hu : ∀ a, ht (d.u a) ≤ N ^ 2 * d.J := by
    intro a
    have h := (h_step_3267.1 a).2
    have aux_sym_10106 := mul_le_mul_of_nonneg_right hKN h_step_35628
    have e : (6 * (d.K : ℝ) + 1) * d.J = 6 * (d.K * d.J) + d.J := by ring
    linarith [hst 1 2 rfl, hP0 1, h_step_45966 1]
  have h_step_13759 : ∀ a l, ht (V a l) ≤ N ^ 3 * d.J := by
    intro a l
    have hq := hQ _ F _ _ _ (h_step_3948 a l)
    rw [Fintype.sum_sum_type] at hq
    simp only [Sum.elim_inl, Sum.elim_inr] at hq
    have hc : 1 + ∑ i, ht (c i) ≤ d.J := by unfold aux_decl_136 at h_step_15598; linarith
    have hB : 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) ≤ N ^ 1 * d.J + N ^ 1 * d.J := by
      linarith [h_step_45966 1]
    have h0 : 0 ≤ 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => aux_sym_6339 (c i),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => aux_sym_6339 (d.x i)]
    have h1 := mul_le_mul h_step_4610 hB h0 aux_sym_6804
    have h2 : N * (N ^ 1 * d.J + N ^ 1 * d.J) = 2 * (N ^ 2 * d.J) := by ring
    linarith [hst 2 3 rfl, hP0 2]
  have hlc : ∀ l b, ht (matrixDef_226 d.x V l b) ≤ N ^ 4 * d.J := fun l b => by
    have := aux_le_lem_9477 (V b l) (d.x l)
    unfold matrixDef_226
    linarith [h_step_13759 b l, hx l, hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hP0 3]
  have h_step_14704 : ∀ a, 0 ≤ d.L a := fun a =>
    le_trans (div_nonneg h_step_35628 (Nat.cast_nonneg k)) (hL a).le
  have h_step_47151 : ∀ a, d.L a ≤ N ^ 7 * d.J := by
    intro a
    have h := hMin.2.2.2.1 a
    have hs1 : ∀ l, ∑ b, ht (matrixDef_226 d.x V l b) ≤ N * (N ^ 4 * d.J) := fun l =>
      (Finset.sum_le_sum fun b _ => hlc l b).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsN (hP0 4))
    have aux_sym_4074 : ∑ l, ∑ b, ht (matrixDef_226 d.x V l b) ≤ N * (N * (N ^ 4 * d.J)) :=
      (Finset.sum_le_sum fun l _ => hs1 l).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        exact mul_le_mul_of_nonneg_right hnN (mul_nonneg aux_sym_6804 (hP0 4)))
    have aux_sym_8197 : N * (N * (N ^ 4 * d.J)) = N ^ 6 * d.J := by ring
    linarith [hst 6 7 rfl, h_step_45966 6, hP0 6]
  have hν : ∀ l a, ht (d.ν l a) ≤ N ^ 8 * d.J := fun l a => by
    have := le_of_place_matrix_lem_7 h_step_3267 hMin h_step_14704 l a
    linarith [h_step_47151 a, hu false, hmo (show 2 ≤ 7 by norm_num), hst 7 8 rfl, hP0 7]
  have h_step_2236 : 1 ≤ 10 * (d.K : ℝ) * d.T := by
    have h1 : (1 : ℝ) ≤ d.K := by exact_mod_cast (show 1 ≤ d.K by omega)
    have h2 : (1 : ℝ) ≤ d.T := by exact_mod_cast (show 1 ≤ d.T by omega)
    have := mul_le_mul h1 h2 zero_le_one (by linarith)
    linarith
  obtain ⟨hS0, hS1⟩ := aux_le_lem_10084 d h_step_35628 h_step_2236
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have aux_sym_6589 : ∀ b, ht (d.aux_sym_9852 b) ≤ N ^ 1 * d.J := by
    intro b
    cases b
    · simp only [aux_sym_3910.aux_sym_9852, Bool.false_eq_true, ↓reduceIte, aux_sym_7452]; exact hP0 1
    · simp only [aux_sym_3910.aux_sym_9852, ↓reduceIte, aux_lem_7544]
      have := log_le_lem_310 (F := F) d.aux_sym_226
      have : Real.log d.aux_sym_226 = d.logDef_37 := rfl
      linarith [h_step_45966 0, hst 0 1 rfl, hP0 0]
  have hvp : ∀ b j aux_sym_2730, ht (d.aux_sym_9852 b ^ d.size j aux_sym_2730) ≤ N ^ 8 * d.J := by
    intro b j aux_sym_2730
    have h := log_le_lem_290 d b j aux_sym_2730 h_step_47151 (hP0 7) hS0
    have hsq : (((s + r) ^ 2 : ℕ) : ℝ) ≤ N ^ 2 := by
      push_cast; exact pow_le_pow_left₀ aux_sym_1930 hnN 2
    have h2 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ N ^ 2 * d.J :=
      mul_le_mul hsq (aux_sym_7560.trans hJ1) (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hmo (show 2 ≤ 7 by norm_num), h_step_45966 7, hst 7 8 rfl, hP0 7]
  have hsF : ∀ f a b, ht (matrixDef_245 (ch.shape f) (d.u (ch.shape f).real) a b) ≤ N ^ 3 * d.J := by
    intro f a b
    have := aux_le_lem_10678 (h_step_3267.1 (ch.shape f).real).1 (hC.1 f) a b
    have aux_sym_4620 : 2 * (d.W : ℝ) ≤ 2 * (N ^ 1 * d.J) := by
      have h := mul_le_mul_of_nonneg_right h_step_31419 h_step_35628
      have h' : (d.W : ℝ) ≤ d.W * d.J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
      linarith
    linarith [hu (ch.shape f).real, hmo (show 1 ≤ 2 by norm_num), hst 2 3 rfl, hP0 2]
  have hM : ∀ f j l aux_sym_2730, ht (d.aux_sym_3876 ch (ch.shape f) j l aux_sym_2730) ≤ N ^ 10 * d.J := by
    intro f j l aux_sym_2730
    have h := log_le_lem_853 d ch (ch.shape f) j (hP0 8) (hsF f) hν (hvp _ j) l aux_sym_2730
    have hB : N ^ 3 * d.J + N ^ 8 * d.J + Real.log 2 ≤ 3 * (N ^ 8 * d.J) := by
      linarith [hmo (show 3 ≤ 8 by norm_num), h_step_45966 8]
    have h1 := mul_le_mul hnN hB (by linarith [hP0 3, hP0 8, h_step_11388]) aux_sym_6804
    have aux_sym_1340 : N * (3 * (N ^ 8 * d.J)) = 3 * (N ^ 9 * d.J) := by ring
    linarith [hmo (show 8 ≤ 9 by norm_num), hst 9 10 rfl, hP0 9]
  have hfac : ∀ f (j : ℕ), (∀ l i, ht ((d.matrixDef_282 ch f j).1 l i) ≤ N ^ 14 * d.J) ∧
      ∀ i aux_sym_2730, ht ((d.matrixDef_282 ch f j).2 i aux_sym_2730) ≤ N ^ 14 * d.J := by
    intro f j
    have h := card_le_of_matrix_lem_5 hQ h_step_35789 (d.aux_sym_3876 ch (ch.shape f) j)
      (ch.order f (Fin.ofNat _ j)) (hP0 10) (hM f j)
    have hlv : (aux_sym_217 0 1 ((s + r + 1) ^ 2) : ℝ) ≤ N := by
      refine le_trans ?_ h_step_4610
      have : (s + r + 1) ^ 2 ≤ (g + 1) ^ 3 := by
        have h1 : s + r + 1 ≤ g + 1 := by omega
        calc (s + r + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact_mod_cast ((hF 0).2.2 (aux_sym_6031 0) (hF 0).1).1 (9 ^ 1) (9 ^ 1) _ _ le_rfl this
    have hcard : (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
        N ^ 12 * d.J := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      have := mul_le_mul (mul_le_mul hnN hnN aux_sym_1930 aux_sym_6804) (le_refl (N ^ 10 * d.J))
        (hP0 10) (mul_nonneg aux_sym_6804 aux_sym_6804)
      have e : N * N * (N ^ 10 * d.J) = N ^ 12 * d.J := by ring
      linarith
    have hB : (aux_sym_217 0 1 ((s + r + 1) ^ 2) : ℝ) *
        (1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J)) + N ^ 10 * d.J ≤
        N ^ 14 * d.J := by
      have h1 : 1 + (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
          2 * (N ^ 12 * d.J) := by linarith [h_step_45966 12, hP0 12]
      have hc0 : (0 : ℝ) ≤ 1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) := by
        have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card (Fin s ⊕ Fin r)))
          (Nat.cast_nonneg (s + r))) (hP0 10)
        linarith
      have h2 := mul_le_mul hlv h1 hc0 aux_sym_6804
      have e : N * (2 * (N ^ 12 * d.J)) = 2 * (N ^ 13 * d.J) := by ring
      linarith [hmo (show 10 ≤ 13 by norm_num), hst 13 14 rfl, hP0 13]
    unfold aux_sym_3910.matrixDef_282
    exact ⟨fun l i => (h.1 l i).trans hB, fun i aux_sym_2730 => (h.2 i aux_sym_2730).trans hB⟩
  have key : ∀ a : ℕ, a ≤ 14 → ∀ y : F, ht y ≤ N ^ a * d.J → ht y ≤ aux_sym_217 0 2 g * d.J :=
    fun a ha y hy => hy.trans ((hmo (ha.trans (by norm_num : 14 ≤ 16))).trans
      (mul_le_mul_of_nonneg_right hG h_step_35628))
  refine ⟨fun l => ⟨key 1 (by norm_num) _ (hx l), fun aux_sym_2730 => key 8 (by norm_num) _ (hν l aux_sym_2730)⟩,
    fun a => ⟨key 2 (by norm_num) _ (hu a), key 1 (by norm_num) _ (aux_sym_6589 a)⟩, fun j f i => ?_⟩
  have h_step_3829 := hC.1 f
  have hu' : ∀ l, ht (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)) ≤ N ^ 4 * d.J := by
    intro l
    have h1 := aux_sym_8418 (d.x l) (d.u (ch.shape f).real ^ (-(ch.shape f).e l))
    have h2 := aux_le_lem_1599 (d.u (ch.shape f).real) (-(ch.shape f).e l)
    have h3 : ((-(ch.shape f).e l).natAbs : ℝ) ≤ N := by
      rw [Int.natAbs_neg]; exact le_trans (by exact_mod_cast h_step_3829.1 l) h_step_31419
    have h4 := mul_le_mul h3 (hu (ch.shape f).real) (aux_sym_6339 _) aux_sym_6804
    have aux_sym_7858 : N * (N ^ 2 * d.J) = N ^ 3 * d.J := by ring
    linarith [hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hx l, hP0 3]
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · refine key 2 (by norm_num) _ ?_
    simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77] using hu (ch.shape f).real
  · refine key 4 (by norm_num) _ ?_
    simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77] using hu' l
  · refine key 5 (by norm_num) _ ?_
    simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, Sum.elim_inl, Sum.elim_inr]
    refine (aux_le_lem_9477 _ _).trans ?_
    have h1 : ht (d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0)) ≤
        N ^ 2 * d.J := by
      split_ifs
      · rw [pow_one]; exact hu _
      · rw [pow_zero, aux_sym_7452]; exact hP0 2
    linarith [hu' l, hmo (show 2 ≤ 4 by norm_num), hst 4 5 rfl, hP0 4]
  · refine key 14 le_rfl _ ?_
    simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · exact (hfac f _).1 _ _
    · rw [aux_sym_2091]; exact hP0 14
  · refine key 14 le_rfl _ ?_
    simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · rw [aux_sym_2091]; exact hP0 14
    · exact (hfac f _).1 _ _
  · refine key 1 (by norm_num) _ ?_
    simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77] using aux_sym_6589 (ch.shape f).real
  · refine key 14 le_rfl _ ?_
    simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77] using (hfac f _).2 q.1 q.2

end aux_sym_5167.AuxNs1036
