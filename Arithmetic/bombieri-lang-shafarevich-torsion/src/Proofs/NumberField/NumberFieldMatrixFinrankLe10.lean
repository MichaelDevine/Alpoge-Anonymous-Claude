import Proofs.NumberField.NumberFieldMvpolyMatrixDefs7
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankEq2
import Proofs.Matrix.MatrixComplexFinset11

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Height Module Matrix aux_sym_1701

variable {g N : ℕ} {L : Type} [Field L] [NumberField L] {o : AuxNs6058 g N L} {η : ℝ}

theorem finrank_card_le_of_ring_hom_lem {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] [Nonempty δ] (i : L →+* ℂ)
    {X : α → L} {Y : β → L} (hY : Y ≠ 0) {c : ℂ} (c₀ : c ≠ 0)
    (h : ∀ a, ∃ (u : δ → ℂ) (t : δ → β), (∀ d, IsOfFinOrder (u d)) ∧ c * i (X a) = ∑ d, u d * i (Y (t d))) :
    logHeight X ≤ logHeight Y + Fintype.card δ * finrank ℚ L := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [logHeight_zero]
    positivity
  choose u t hu h using h
  obtain ⟨K, _, _, j, f, -, z, hf, -, hz⟩ := aux_lem_7612 i i (x := Function.uncurry u) fun ⟨a, d⟩ => by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hu a d)
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  have k := finrank_card_le_of_sum_lem_3 (θ := fun b => f (Y b)) (n := 1)
    (fun e => hY (funext fun b => (map_eq_zero f).1 (congrFun e b))) (u := fun a d => z (a, d))
    (fun a d => (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 (hz _ ▸ hu a d :
      IsOfFinOrder (j (z (a, d))))) (s := fun a d _ => t a d) fun _ => rfl
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hX
  obtain ⟨c, rfl⟩ : ∃ b, j b = c := ⟨(∑ d, z (a, d) * f (Y (t a d))) / f (X a), by
    rw [map_div₀, hf, div_eq_iff ((map_ne_zero i).2 ha), h]
    simp [hz, hf]⟩
  rw [show (fun a => ∑ d, z (a, d) * ∏ _ : Fin 1, f (Y (t a d))) = c • fun a => f (X a) from
    funext fun a => j.injective (by simpa [hz, hf] using (h a).symm),
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 c₀), Nat.cast_one, one_mul] at k
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  rw [← div_le_div_iff_of_pos_right d₁, add_div, mul_div_cancel_right₀ _ d₁.ne', ← aux_sym_9224.aux_sym_4554.finrank_of_ring_hom_lem f, ← aux_sym_9224.aux_sym_4554.finrank_of_ring_hom_lem f,
    div_le_iff₀ d₀, add_mul, div_mul_cancel₀ _ d₀.ne']
  linarith

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem sum_lem_256 (h : aux_sym_4990 Ω) : ∃ c : aux_sym_6119 (Fin g) 2 → ℚ, ∀ x, 2 ^ g * aux_sym_4578 Ω x ^ 4 =
    ∑ b, ex (c b) * (aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) (x + x) * aux_sym_4578 Ω (aux_sym_283 b) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : aux_sym_6119 (Fin g) 2 → ℚ, ∀ a : Fin 4 → aux_sym_9092 (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, aux_sym_4578 Ω (aux_sym_152 (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + aux_sym_4960 (aux_sym_9366 b) (∑ j, a j) : ℚ) * ∏ i, aux_sym_4578 Ω (aux_sym_152 (a i + aux_sym_9366 b)) := (aux_lem_20576 h two_ne_zero).aux_sym_9317
  have dense : DenseRange (aux_sym_152 : aux_sym_9092 (Fin g) → V (Fin g)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  refine ⟨c, fun x => dense.induction_on x (isClosed_eq ?_ (continuous_finsetSum _ fun b _ => ?_)) fun y => ?_⟩
  · exact (h.aux_sym_5811.continuous_lem_6.pow 4).const_mul _
  · exact (((h.aux_sym_5811.aux_sym_79 h _).continuous_lem_6.comp (continuous_id.add continuous_id)).mul_const _).const_mul _
  have e := hc ![y + y, 0, 0, 0]
  have aux_sym_8482 : (2 : ℚ)⁻¹ • (y + y) = y := by rw [← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  have even : aux_sym_4578 Ω (aux_sym_152 (-y)) = aux_sym_4578 Ω (aux_sym_152 y) := (aux_lem_20576 h two_ne_zero).even _
  have real (b : aux_sym_6119 (Fin g) 2) : aux_sym_152 (aux_sym_9366 b) = aux_sym_283 b := by ext <;> simp [aux_sym_152, aux_sym_9366, aux_sym_283]
  have sum (b : aux_sym_6119 (Fin g) 2) : aux_sym_152 (y + y + aux_sym_9366 b) = aux_sym_152 y + aux_sym_152 y + aux_sym_283 b := by ext <;> simp [aux_sym_152, aux_sym_9366, aux_sym_283]
  have form (b : aux_sym_6119 (Fin g) 2) : ((aux_sym_4960 (aux_sym_9366 b) (y + y) : ℚ) : ℂ) = sym (aux_sym_283 b) (aux_sym_152 y + aux_sym_152 y) := by
    simp [aux_sym_4960, sym, aux_sym_152, aux_sym_9366, aux_sym_283, dotProduct]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, aux_sym_8482, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, Fintype.card_fin, Rat.cast_add, form, aux_lem_32162, Nat.cast_ofNat] at e
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  simp only [aux_sym_79, Complex.ofReal_one, one_mul]
  ring

theorem complex_eq_lem_403 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (u : ℂ) (r : aux_sym_6119 (Fin g) N), IsOfFinOrder u ∧ ∀ a, aux_sym_79 1 (aux_decl_185 N l) (aux_sym_4578 Ω) a = u * aux_sym_296 N Ω a r := by
  have := NeZero.mk N₀
  obtain ⟨r, hr⟩ := aux_sym_27 (m := N) l
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : aux_sym_6119 (Fin g) N) = 0 from rfl, zero_add, zero_add] at hq
  have e : aux_decl_185 N l = aux_sym_283 r + aux_sym_5846 q := by
    rw [aux_decl_185, hq, aux_lem_8507, aux_eq_lem_10001, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← aux_sym_10726]
  refine ⟨ex ((-1 : ℤ) * sym (aux_sym_5846 q) (aux_sym_283 r)) * ex ((q.1 ⬝ᵥ q.2 : ℤ) : ℚ), r,
    (aux_lem_21206 (aux_lem_4014 q) (aux_lem_7882 r) _).mul (aux_lem_26483 _), fun a => ?_⟩
  have k := congrFun (eq_of_complex_lem_1000 1 (aux_sym_283 r) (aux_sym_5846 q) (aux_sym_4578 Ω)) a
  rw [h.complex_eq_lem_402, aux_eq_lem_401, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← aux_lem_5761] at k
  rw [aux_eq_lem_13289 h, e, Rat.cast_intCast, mul_assoc, k, ← mul_assoc, ← aux_lem_32162]
  simp [aux_eq_lem_5043]

theorem complex_sum_eq_lem_58 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (hN : Even N) (a : V (Fin g)) (r : aux_sym_6119 (Fin g) N) :
    ∃ (u : aux_sym_6119 (Fin g) 2 → ℂ) (t : _ → aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * aux_sym_296 N Ω a r ^ 4 = ∑ d, u d * (aux_sym_296 N Ω (2 • a) (t d).1 * aux_sym_296 N Ω 0 (t d).2 ^ 3) := by
  obtain ⟨c, hc⟩ := sum_lem_256 h
  obtain ⟨j, hj⟩ := even_iff_two_dvd.1 hN
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ N₀))
  have aux_sym_8482 (b : aux_sym_6119 (Fin g) 2) : aux_decl_185 N ((j : ℤ) • up b) = aux_sym_283 b := by
    rw [aux_decl_185, aux_sym_10726, aux_eq_lem_10001, smul_smul, hj]
    congr 1
    push_cast
    field_simp
  have sum (b : aux_sym_6119 (Fin g) 2) : aux_decl_185 N (up r + up r + (j : ℤ) • up b) = aux_sym_283 r + aux_sym_283 r + aux_sym_283 b := by
    rw [← aux_sym_8482, aux_decl_185, aux_decl_185, aux_lem_8507, aux_lem_8507, smul_add, smul_add, ← aux_sym_10726]
  choose u s hu k using fun b : aux_sym_6119 (Fin g) 2 => complex_eq_lem_403 h N₀ (up r + up r + (j : ℤ) • up b)
  choose u' t hu' k' using fun b : aux_sym_6119 (Fin g) 2 => complex_eq_lem_403 h N₀ ((j : ℤ) • up b)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (aux_sym_283 d) (aux_sym_283 r)) * u d * u' d ^ 3, fun d => (s d, t d), fun d =>
    (((aux_lem_26483 _).mul (aux_lem_21206 (aux_lem_7882 d) (aux_lem_7882 r) 2)).mul (hu d)).mul (hu' d).pow, ?_⟩
  rw [aux_eq_lem_13289 h, aux_sym_79, mul_pow, mul_left_comm, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e₁ := k d (2 • a)
  have e₂ := k' d 0
  simp only [sum, aux_sym_8482, aux_sym_79, aux_eq_zero_lem_719, zero_add, Complex.ofReal_zero, mul_zero, aux_eq_lem_5043, one_mul,
    Complex.ofReal_one] at e₁ e₂
  have phase : ex (sym (aux_sym_283 r) a) ^ 4 * ex (sym (aux_sym_283 d) (a + aux_sym_283 r + (a + aux_sym_283 r))) =
      ex ((2 : ℤ) * sym (aux_sym_283 d) (aux_sym_283 r)) * ex (sym (aux_sym_283 r + aux_sym_283 r + aux_sym_283 d) (2 • a)) := by
    rw [← zpow_natCast, ← eq_of_complex_lem_414, ← aux_lem_32162, ← aux_lem_32162, two_smul]
    simp only [aux_eq_lem_12285, aux_eq_lem_11325]
    push_cast
    ring_nf
  rw [aux_sym_79, Complex.ofReal_one, one_mul, one_mul, e₂,
    show a + aux_sym_283 r + (a + aux_sym_283 r) + aux_sym_283 d = 2 • a + (aux_sym_283 r + aux_sym_283 r + aux_sym_283 d) by rw [two_smul]; abel]
  linear_combination ex (c d) * (u' d * aux_sym_296 N Ω 0 (t d)) ^ 3 *
    (aux_sym_4578 Ω (2 • a + (aux_sym_283 r + aux_sym_283 r + aux_sym_283 d)) * phase + ex ((2 : ℤ) * sym (aux_sym_283 d) (aux_sym_283 r)) * e₁)

end

theorem finrank_le_of_matrix_ring_hom_lem {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (hN : Even N) {i : L →+* ℂ}
    {a : V (Fin g)} {x x' w : aux_sym_6119 (Fin g) N → L} (hx : AuxNs352 i x (aux_sym_296 N Ω a))
    (hx' : AuxNs352 i x' (aux_sym_296 N Ω (2 • a))) (hw : AuxNs352 i w (aux_sym_296 N Ω 0)) :
    4 * logHeight x ≤ logHeight x' + 3 * logHeight w + 4 ^ g * finrank ℚ L := by
  have ne : ∀ {y : aux_sym_6119 (Fin g) N → L} {b}, AuxNs352 i y (aux_sym_296 N Ω b) → ∃ r, y r ≠ 0 := fun ⟨κ, _, e⟩ =>
    Function.ne_iff.1 fun z => aux_ne_zero_lem_1156 h hN N₀ _ (e.trans (by ext; simp [z]))
  obtain ⟨r, hr⟩ := ne hx'
  obtain ⟨r', hr'⟩ := ne hw
  obtain ⟨κ, aux_sym_6518, e⟩ := hx
  obtain ⟨μ, μ₀, e'⟩ := hx'
  obtain ⟨ν, h_step_20693, e''⟩ := hw
  have k := finrank_card_le_of_ring_hom_lem (δ := aux_sym_6119 (Fin g) 2) i (X := x ^ 4) (Y := fun p : _ × _ => x' p.1 * (w ^ 3) p.2)
    (Function.ne_iff.2 ⟨(r, r'), mul_ne_zero hr (pow_ne_zero 3 hr')⟩) (c := 2 ^ g * κ ^ 4 / (μ * ν ^ 3))
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ aux_sym_6518)) (mul_ne_zero μ₀ (pow_ne_zero _ h_step_20693)))
    fun b => by
      obtain ⟨u, t, hu, k⟩ := complex_sum_eq_lem_58 h N₀ hN a b
      refine ⟨u, t, hu, ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero μ₀ (pow_ne_zero _ h_step_20693)), Finset.sum_mul]
      simp only [e, e', e'', Pi.smul_apply, Function.comp_apply, smul_eq_mul] at k
      simp only [Pi.pow_apply, map_mul, map_pow]
      exact (Eq.trans (by ring) k).trans (Finset.sum_congr rfl fun d _ => by ring)
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨r, hr⟩) (Function.ne_iff.2 ⟨r', pow_ne_zero 3 hr'⟩), logHeight_pow,
    logHeight_pow] at k
  simpa [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] using k

theorem AuxNs6058.AuxNs6367.aux_sym_189 (h : o.AuxNs6367 η) : 0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem AuxNs6058.AuxNs6367.aux_lem_1237 (h : o.AuxNs6367 η) (N₀ : N ≠ 0) (hN : Even N) (j : ℕ) :
    logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := finrank_le_of_matrix_ring_hom_lem o.aux_sym_5808 N₀ hN (o.aux_sym_8965 n) (mul_smul 2 n o.a ▸ o.aux_sym_8965 (2 * n))
    (zero_smul ℕ o.a ▸ o.aux_sym_8965 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

end AuxNs4304
