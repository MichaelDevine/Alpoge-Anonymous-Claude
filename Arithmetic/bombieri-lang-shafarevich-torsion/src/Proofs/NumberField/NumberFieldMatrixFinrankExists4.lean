import Proofs.NumberField.NumberFieldMatrixFinrankLe10

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Height Module aux_sym_1701

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem complex_sum_exists_lem_2 (h : aux_sym_4990 Ω) : ∃ c : aux_sym_6119 (Fin g) 2 → ℚ, ∀ a : Fin 4 → V (Fin g),
    (2 : ℂ) ^ g * ∏ i, aux_sym_4578 Ω (a i - (2 : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (aux_sym_283 b) (∑ j, a j)) * ∏ i, aux_sym_4578 Ω (a i + aux_sym_283 b) := by
  obtain ⟨c, hc⟩ : ∃ c : aux_sym_6119 (Fin g) 2 → ℚ, ∀ a : Fin 4 → aux_sym_9092 (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, aux_sym_4578 Ω (aux_sym_152 (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + aux_sym_4960 (aux_sym_9366 b) (∑ j, a j) : ℚ) * ∏ i, aux_sym_4578 Ω (aux_sym_152 (a i + aux_sym_9366 b)) := (aux_lem_20576 h two_ne_zero).aux_sym_9317
  have one : DenseRange fun (x : Fin g → ℚ) i => (x i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have dense : DenseRange fun (a : Fin 4 → aux_sym_9092 (Fin g)) i => aux_sym_152 (a i) := DenseRange.piMap fun _ => one.prodMap one
  have hT := h.aux_sym_5811.continuous_lem_6
  have hE := complex_deriv_lem_148.continuous
  refine ⟨c, fun a => dense.induction_on a (isClosed_eq (by fun_prop) ?_) fun a => ?_⟩
  · unfold sym
    fun_prop
  · have e₁ (i) : aux_sym_152 (a i - (2 : ℚ)⁻¹ • ∑ j, a j) = aux_sym_152 (a i) - (2 : ℝ)⁻¹ • ∑ j, aux_sym_152 (a j) := by
      ext <;> simp [aux_sym_152, Fin.sum_univ_four]
    have e₂ (i) (b : aux_sym_6119 (Fin g) 2) : aux_sym_152 (a i + aux_sym_9366 b) = aux_sym_152 (a i) + aux_sym_283 b := by ext <;> simp [aux_sym_152, aux_sym_9366, aux_sym_283]
    have e₃ (b : aux_sym_6119 (Fin g) 2) : ((aux_sym_4960 (aux_sym_9366 b) (∑ j, a j) : ℚ) : ℂ) = sym (aux_sym_283 b) (∑ j, aux_sym_152 (a j)) := by
      simp [aux_sym_4960, sym, aux_sym_152, aux_sym_9366, aux_sym_283, dotProduct, Fin.sum_univ_four]
    simpa only [e₁, e₂, e₃, Rat.cast_add, Nat.cast_ofNat, Fintype.card_fin] using hc a

private theorem complex_sum_eq_lem_16 (h : aux_sym_4990 Ω) : ∃ c : aux_sym_6119 (Fin g) 2 → ℚ, ∀ x y β₁ β₂ β₃ h_step_44666 σ : V (Fin g),
    β₁ + β₂ + β₃ + h_step_44666 = σ + σ →
      (2 : ℂ) ^ g * (aux_sym_79 1 β₁ (aux_sym_4578 Ω) (x + y) * aux_sym_79 1 β₂ (aux_sym_4578 Ω) (x - y) * (aux_sym_4578 Ω β₃ * aux_sym_4578 Ω h_step_44666)) =
        ∑ b, ex (c b) * ex ((-2 : ℤ) * sym (aux_sym_283 b) σ) *
          (aux_sym_79 1 (β₁ - σ + aux_sym_283 b) (aux_sym_4578 Ω) y * aux_sym_79 1 (-(β₂ - σ + aux_sym_283 b)) (aux_sym_4578 Ω) y *
            (aux_sym_79 1 (-(β₃ - σ + aux_sym_283 b)) (aux_sym_4578 Ω) x * aux_sym_79 1 (-(h_step_44666 - σ + aux_sym_283 b)) (aux_sym_4578 Ω) x)) := by
  obtain ⟨c, hc⟩ := complex_sum_exists_lem_2 h
  refine ⟨c, fun x y β₁ β₂ β₃ h_step_44666 σ hσ => ?_⟩
  obtain rfl : h_step_44666 = σ + σ - β₁ - β₂ - β₃ := by rw [← hσ]; abel
  have e := hc ![y + β₁ - σ, -y + β₂ - σ, -x + β₃ - σ, -x + (σ + σ - β₁ - β₂ - β₃) - σ]
  have sum : y + β₁ - σ + (-y + β₂ - σ) + (-x + β₃ - σ) + (-x + (σ + σ - β₁ - β₂ - β₃) - σ) =
      (2 : ℝ) • (-x - σ) := by module
  have neg (u γ : V (Fin g)) (b : aux_sym_6119 (Fin g) 2) : aux_sym_4578 Ω (-u + γ - σ + aux_sym_283 b) = aux_sym_4578 Ω (u + -(γ - σ + aux_sym_283 b)) := by
    rw [← aux_eq_lem_15567]
    congr 1
    abel
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum, inv_smul_smul₀ (two_ne_zero (α := ℝ)),
    neg] at e
  rw [show y + β₁ - σ - (-x - σ) = x + y + β₁ by abel, show -y + β₂ - σ - (-x - σ) = x - y + β₂ by abel,
    show -x + β₃ - σ - (-x - σ) = β₃ by abel,
    show -x + (σ + σ - β₁ - β₂ - β₃) - σ - (-x - σ) = σ + σ - β₁ - β₂ - β₃ by abel] at e
  simp only [aux_sym_79, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * _) ?_ ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [aux_eq_lem_2536, aux_eq_lem_16444, ← aux_eq_lem_2536, aux_eq_lem_2536]
  have phase : ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * ex (c b + sym (aux_sym_283 b) ((2 : ℝ) • (-x - σ))) =
      ex (c b) * ex ((-2 : ℤ) * sym (aux_sym_283 b) σ) * (ex (sym (β₁ - σ + aux_sym_283 b) y) * ex (sym (-(β₂ - σ + aux_sym_283 b)) y) *
        (ex (sym (-(β₃ - σ + aux_sym_283 b)) x) * ex (sym (-(σ + σ - β₁ - β₂ - β₃ - σ + aux_sym_283 b)) x))) := by
    simp only [← aux_lem_32162]
    congr 1
    simp only [sub_eq_add_neg, aux_eq_lem_12285, aux_eq_lem_11325, aux_eq_lem_16444, aux_eq_lem_9227, minus]
    push_cast
    ring
  rw [← mul_assoc, phase, show y + β₁ - σ + aux_sym_283 b = y + (β₁ - σ + aux_sym_283 b) by abel]
  ring

private theorem aux_ne_zero_lem_102 (h : aux_sym_4990 Ω) (β : V (Fin g)) : ∃ p : aux_sym_6119 (Fin g) 2, aux_sym_4578 Ω (β + aux_sym_283 p) ≠ 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h even_two two_ne_zero β)
  rw [aux_eq_lem_13289 h, aux_sym_79] at hp
  exact ⟨p, right_ne_zero_of_mul hp⟩

private theorem complex_sum_ne_zero_lem_3 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : aux_sym_6119 (Fin g) N → aux_sym_6119 (Fin g) N,
    (∀ b, aux_sym_296 N Ω 0 (w b) ≠ 0) ∧ ∀ x y (b : aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N), ∃ (u : aux_sym_6119 (Fin g) 2 → ℂ)
      (t : _ → (aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N) × aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * (aux_sym_296 N Ω (x + y) b.1 * aux_sym_296 N Ω 0 (w b.1) * (aux_sym_296 N Ω (x - y) b.2 * aux_sym_296 N Ω 0 (w b.2))) =
        ∑ d, u d * (aux_sym_296 N Ω y (t d).1.1 * aux_sym_296 N Ω y (t d).1.2 *
          (aux_sym_296 N Ω x (t d).2.1 * aux_sym_296 N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (aux_decl_185 N) fun l l' => by rw [aux_decl_185, aux_lem_8507, smul_add, aux_decl_185, aux_decl_185]).range
  have mem (b : aux_sym_6119 (Fin g) N) : aux_sym_283 b ∈ S := ⟨up b, (aux_sym_10726 b).symm⟩
  have aux_sym_8482 (p : aux_sym_6119 (Fin g) 2) : (2 : ℝ)⁻¹ • aux_sym_283 p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, aux_decl_185, aux_eq_lem_10001, aux_sym_10726, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : aux_sym_6119 (Fin g) 2) : aux_sym_283 p = (2 : ℝ)⁻¹ • aux_sym_283 p + (2 : ℝ)⁻¹ • aux_sym_283 p := by module
  have two (p : aux_sym_6119 (Fin g) 2) : aux_sym_283 p ∈ S := double p ▸ add_mem (aux_sym_8482 p) (aux_sym_8482 p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : aux_sym_6119 (Fin g) N), IsOfFinOrder u ∧
      ∀ a, aux_sym_79 1 β (aux_sym_4578 Ω) a = u * aux_sym_296 N Ω a r := hβ.elim fun l e => e ▸ complex_eq_lem_403 h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : aux_sym_6119 (Fin g) N => aux_ne_zero_lem_102 h (aux_sym_283 b)
  choose v w aux_sym_6589 e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : aux_sym_4578 Ω (aux_sym_283 b + aux_sym_283 (p b)) = v b * aux_sym_296 N Ω 0 (w b) := by simpa [aux_sym_79, sym, aux_eq_lem_5043] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (aux_sym_6589 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := complex_sum_eq_lem_16 h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun x y ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, aux_sym_283 b₁ + aux_sym_283 b₂ + (aux_sym_283 b₁ + aux_sym_283 (p b₁)) + (aux_sym_283 b₂ + aux_sym_283 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (aux_sym_8482 (p b₁)) (aux_sym_8482 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : aux_sym_6119 (Fin g) 2) : β - σ + aux_sym_283 d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose aux_sym_2424 r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← aux_eq_lem_13289 h] at key
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((aux_lem_26483 (c d)).mul (aux_lem_21206 (aux_lem_7882 d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

private theorem aux_le_lem_10414 {h : ℕ → ℝ} {C : ℝ} (C₀ : 0 ≤ C) (k : ∀ j, h (j + 2) + h j ≤ 2 * h (j + 1) + C) (j : ℕ) :
    h j ≤ h 0 + (h 1 - h 0) * j + C * j ^ 2 := by
  have step (j : ℕ) : h (j + 1) - h j ≤ h 1 - h 0 + C * j := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [k j]
  induction j with
  | zero => simp
  | succ j ih => push_cast; nlinarith [step j, mul_nonneg C₀ j.cast_nonneg]

theorem AuxNs6058.exists_of_number_field_lem_4 {L : Type} [Field L] [NumberField L] (o : AuxNs6058 g N L)
    (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ η, o.AuxNs6367 η := by
  obtain ⟨w, hw, rel⟩ := complex_sum_ne_zero_lem_3 o.aux_sym_5808 N₀ hN
  choose κ aux_sym_6518 hκ using o.aux_sym_8965
  have val (j b) : aux_sym_296 N o.Ω (j • o.a) b = κ j * o.i (o.y j b) := congrFun (hκ j) b
  have ne (j) : o.y j ≠ 0 := fun e => aux_ne_zero_lem_1156 o.aux_sym_5808 (even_iff_two_dvd.2 (.trans (by decide) hN)) N₀ (j • o.a)
    (funext fun b => by rw [val, e, Pi.zero_apply, map_zero, mul_zero, Pi.zero_apply])
  have zero (b) : aux_sym_296 N o.Ω 0 b = κ 0 * o.i (o.y 0 b) := by rw [← val, zero_smul]
  let z : aux_sym_6119 (Fin g) N → L := fun b => o.y 0 (w b)
  have z₀ (b) : z b ≠ 0 := fun e => hw b (by rw [zero, show o.y 0 (w b) = 0 from e, map_zero, mul_zero])
  have cancel (j) : o.y j * z * z⁻¹ = o.y j := funext fun b => mul_inv_cancel_right₀ (z₀ b) _
  have ne' (j) : o.y j * z ≠ 0 := fun e => ne j (by rw [← cancel, e, zero_mul])
  have pair (j) : (fun t : aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N => o.y j t.1 * o.y j t.2) ≠ 0 :=
    (Function.ne_iff.1 (ne j)).elim fun b hb => Function.ne_iff.2 ⟨(b, b), mul_ne_zero hb hb⟩
  have step (j : ℕ) : logHeight (o.y (j + 2)) + logHeight (o.y j) ≤ 2 * logHeight (o.y (j + 1)) +
      (2 * logHeight (o.y 1) + 2 * logHeight z⁻¹ + Fintype.card (aux_sym_6119 (Fin g) 2) * finrank ℚ L) := by
    have k := finrank_card_le_of_ring_hom_lem (δ := aux_sym_6119 (Fin g) 2) o.i
      (X := fun b : aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N => (o.y (j + 2) * z) b.1 * (o.y j * z) b.2)
      (Y := fun t : (aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N) × aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N =>
        o.y 1 t.1.1 * o.y 1 t.1.2 * (o.y (j + 1) t.2.1 * o.y (j + 1) t.2.2))
      ((Function.ne_iff.1 (pair 1)).elim fun s hs => (Function.ne_iff.1 (pair (j + 1))).elim fun t ht =>
        Function.ne_iff.2 ⟨(s, t), mul_ne_zero hs ht⟩)
      (c := 2 ^ g * (κ (j + 2) * κ 0 * (κ j * κ 0)) / (κ 1 * κ 1 * (κ (j + 1) * κ (j + 1))))
      (by simp [aux_sym_6518]) fun b => by
        obtain ⟨u, t, hu, e⟩ := rel ((j + 1) • o.a) (1 • o.a) b
        rw [← add_smul, show (j + 1) • o.a - 1 • o.a = j • o.a by rw [add_smul, add_sub_cancel_right]] at e
        simp only [val, zero] at e
        refine ⟨u, t, hu, ?_⟩
        rw [div_mul_eq_mul_div, div_eq_iff (by simp [aux_sym_6518]), Finset.sum_mul]
        simp only [Pi.mul_apply, map_mul, z]
        exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))
    rw [logHeight_fun_mul_eq (ne' _) (ne' _), logHeight_fun_mul_eq (pair 1) (pair (j + 1)),
      logHeight_fun_mul_eq (ne _) (ne _), logHeight_fun_mul_eq (ne _) (ne _)] at k
    have k₁ (j) : logHeight (o.y j) ≤ logHeight (o.y j * z) + logHeight z⁻¹ :=
      (congrArg _ (cancel j).symm).trans_le (logHeight_mul_le _ _)
    linarith [k₁ (j + 2), k₁ j]
  have C₀ := add_nonneg (add_nonneg (mul_nonneg zero_le_two (logHeight_nonneg (o.y 1)))
    (mul_nonneg zero_le_two (logHeight_nonneg z⁻¹)))
    (mul_nonneg (Fintype.card (aux_sym_6119 (Fin g) 2)).cast_nonneg (finrank ℚ L).cast_nonneg)
  have bound := aux_le_lem_10414 (h := fun j => logHeight (o.y j)) C₀ step
  generalize 2 * logHeight (o.y 1) + _ + _ = C at bound
  refine ⟨logHeight (o.y 0) + logHeight (o.y 1) + C, fun ε hε => (Filter.eventually_ge_atTop 1).mono fun j hj => ?_⟩
  have j₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
  have h₀ := logHeight_nonneg (o.y 0)
  have h₁ := logHeight_nonneg (o.y 1)
  have j₂ : (j : ℝ) ≤ j ^ 2 := le_self_pow₀ j₁ two_ne_zero
  nlinarith [bound j, mul_le_mul_of_nonneg_left j₂ h₁, mul_le_mul_of_nonneg_left (j₁.trans j₂) h₀,
    mul_nonneg h₀ j.cast_nonneg, mul_nonneg hε.le (sq_nonneg (j : ℝ))]

end AuxNs4304
