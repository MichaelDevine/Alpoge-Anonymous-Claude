import Proofs.Measure.MeasureIntegralMatrixDefs

namespace AuxNs2092.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

namespace aux_sym_6445

theorem aux_lem_32162 (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, exp_add]

theorem aux_eq_lem_5043 : ex 0 = 1 := by simp [ex]

theorem aux_ne_zero_lem_866 (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem aux_lem_5761 (k : ℤ) : ex k = (-1) ^ k := by rw [ex, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem eq_of_complex_lem_13 {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : ex s = ex t := by
  rw [h, aux_lem_32162, show (2 * k : ℂ) = (2 * k : ℤ) by push_cast; rfl, aux_lem_5761, _root_.zpow_mul]
  simp

theorem aux_lem_23223 (r : ℚ) : IsAlgebraic ℚ (ex r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [ex, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num * (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ), ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : V n) (l l' : (n → ℤ) × (n → ℤ))

theorem aux_eq_lem_12285 : sym (a + b) c = sym a c + sym b c := by simp [sym]; ring
theorem aux_eq_lem_11325 : sym a (b + c) = sym a b + sym a c := by simp [sym]; ring
theorem aux_eq_lem_6377 (t : ℝ) : sym (t • a) b = t * sym a b := by simp [sym]; ring
theorem aux_eq_lem_9227 (t : ℝ) : sym a (t • b) = t * sym a b := by simp [sym]; ring
theorem aux_eq_lem_16444 : sym (-a) b = -sym a b := by simp [sym]; ring
theorem aux_eq_lem_2536 : sym a b = -sym b a := by simp [sym, dotProduct_comm]
theorem aux_eq_zero_lem_1624 : sym a a = 0 := by simp [sym, dotProduct_comm]

theorem aux_eq_lem_5543 : sym (aux_sym_5846 l) (aux_sym_5846 l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [sym, aux_sym_5846, dotProduct]

omit [Fintype n] in
theorem aux_lem_8507 : aux_sym_5846 (l + l') = aux_sym_5846 l + aux_sym_5846 l' := by ext <;> simp [aux_sym_5846]

omit [Fintype n] in
theorem aux_eq_lem_10001 (k : ℤ) : aux_sym_5846 (k • l) = (k : ℝ) • aux_sym_5846 l := by ext <;> simp [aux_sym_5846]

omit [Fintype n] in
theorem aux_eq_zero_lem_1117 : aux_sym_5846 (0 : (n → ℤ) × (n → ℤ)) = 0 := by ext <;> simp [aux_sym_5846]

theorem aux_eq_lem_9178 (F : V n → ℂ) : aux_sym_79 1 0 F = F := by funext a; simp [aux_sym_79, sym, ex]

theorem aux_eq_lem_401 (z : ℂ) (F : V n → ℂ) : aux_sym_79 1 a (z • F) = z • aux_sym_79 1 a F := by
  funext a; simp [aux_sym_79]; ring

theorem aux_lem_25693 {ι : Type} (s : Finset ι) (F : ι → V n → ℂ) :
    aux_sym_79 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, aux_sym_79 1 a (F i) := by
  funext a; simp [aux_sym_79, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : V n}

theorem aux_lem_4014 (l : (n → ℤ) × (n → ℤ)) : IsRat (aux_sym_5846 l) := ⟨1, l, one_ne_zero, by simp⟩

theorem aux_lem_3293 (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [aux_lem_8507, aux_eq_lem_10001, aux_eq_lem_10001, ← h₂, ← h₄]
  push_cast
  module

theorem aux_lem_31831 (ha : IsRat a) (k : ℤ) : IsRat ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [aux_eq_lem_10001, ← h₂, smul_comm]⟩

def up (b : aux_sym_6119 n m) : (n → ℤ) × (n → ℤ) := (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

theorem aux_sym_10726 (b : aux_sym_6119 n m) : aux_sym_283 b = (m : ℝ)⁻¹ • aux_sym_5846 (up b) := by
  ext <;> simp [aux_sym_283, aux_sym_5846, up, div_eq_inv_mul]

theorem aux_sym_9272 (b : aux_sym_6119 n m) : ∃ l, (m : ℝ) • aux_sym_283 b = aux_sym_5846 l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, aux_eq_zero_lem_1117]⟩
  · exact ⟨up b, by rw [aux_sym_10726, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem aux_lem_7882 (b : aux_sym_6119 n m) : IsRat (aux_sym_283 b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by rw [aux_sym_10726]; simp [h, aux_eq_zero_lem_1117]⟩
  · exact (aux_sym_9272 b).elim fun l hl => ⟨m, l, h, hl⟩

theorem aux_sym_27 [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : aux_sym_6119 n m, ∀ c, ∃ l', up c + l = up (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem sum_lem_243 [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : aux_sym_6119 n m, φ (up c + l) = ∑ c : aux_sym_6119 n m, φ (up c) := by
  obtain ⟨r, hr⟩ := aux_sym_27 (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : aux_sym_6119 n m => φ (up c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem aux_lem_29474 {a b : V n} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsAlgebraic ℚ (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := aux_eq_lem_5543 l l'
  rw [← h₂, ← h₄, aux_eq_lem_6377, aux_eq_lem_9227] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have aux_sym_3336 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert aux_lem_23223 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem aux_sym_8686 [NeZero m] {c : aux_sym_6119 n m} (hc : c ≠ 0) :
    ∑ b : aux_sym_6119 n m, ex (-2 * sym (aux_sym_283 b) (aux_sym_5846 (up c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      sym (aux_sym_5846 l) (aux_sym_5846 (up c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by rw [aux_eq_lem_5543]; simp [up]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by rw [aux_eq_lem_5543]; simp [up]⟩
  have k := sum_lem_243 (m := m) (fun l => ex (-2 * sym ((m : ℝ)⁻¹ • aux_sym_5846 l) (aux_sym_5846 (up c))))
    (fun l l' => eq_of_complex_lem_13 (-(l'.1 ⬝ᵥ (up c).2 - l'.2 ⬝ᵥ (up c).1)) (by
      rw [aux_lem_8507, aux_eq_lem_10001, smul_add, Int.cast_natCast, inv_smul_smul₀ m0, aux_eq_lem_12285, aux_eq_lem_5543]
      push_cast
      ring)) l
  simp only [aux_lem_8507, smul_add, aux_eq_lem_12285, ofReal_add, mul_add, aux_lem_32162, ← Finset.sum_mul,
    ← aux_sym_10726] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [aux_eq_lem_6377, x₁, ex, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def S (l : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) : V n → ℂ :=
  ex (l.1 ⬝ᵥ l.2 : ℤ) • aux_sym_79 1 (aux_sym_5846 l) F

theorem eq_of_complex_lem_657 (l l' : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) :
    aux_sym_79 1 (aux_sym_5846 l) (S l' F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • S (l' + l) F := by
  rw [S, S, aux_eq_lem_401, eq_of_complex_lem_1000, smul_smul, smul_smul, ← aux_lem_32162, ← aux_lem_32162, aux_lem_8507, add_comm (aux_sym_5846 l),
    aux_eq_lem_5543]
  congr 1
  refine eq_of_complex_lem_13 (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem aux_eq_lem_3535 (hm : Even m) (hl : ∀ l, aux_sym_79 1 ((m : ℝ) • aux_sym_5846 l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : S (l + (m : ℤ) • l') F = S l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [S, ← hl l', eq_of_complex_lem_1000, smul_smul, ← aux_lem_32162]
  rw [S, aux_lem_8507, aux_eq_lem_10001, Int.cast_natCast, aux_eq_lem_6377, aux_eq_lem_5543]
  congr 1
  refine eq_of_complex_lem_13 (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def P (b : aux_sym_6119 n m) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : aux_sym_6119 n m, ex (-2 * sym (aux_sym_283 b) (aux_sym_5846 (up c))) • S (up c) F

theorem complex_card_eq_lem_9 [NeZero m] : ∑ b : aux_sym_6119 n m, P b F = (Fintype.card (aux_sym_6119 n m) : ℂ) • F := by
  simp only [P]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, aux_sym_8686 hc, zero_smul]) (by simp)]
  have : up (0 : aux_sym_6119 n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, S, aux_eq_zero_lem_1117, aux_eq_lem_9178, sym, aux_eq_lem_5043]

theorem aux_sym_5281 [NeZero m] (h : aux_sym_4990 Ω) (hm : Even m) (hF : aux_sym_8435 Ω 1 F)
    (hl : ∀ l, aux_sym_79 1 ((m : ℝ) • aux_sym_5846 l) F = F) (b : aux_sym_6119 n m) :
    ∃ c : ℂ, P b F = c • aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) := by
  have h₁ : aux_sym_8435 Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => aux_sym_8435.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.aux_sym_79 h _).smul _).smul _
  obtain ⟨u, hu⟩ := aux_sym_9272 b
  have h₂ : ∀ l, aux_sym_79 1 (aux_sym_5846 l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (aux_sym_283 b) (aux_sym_5846 l)) • P b F := by
    intro l
    rw [P, aux_lem_25693, ← sum_lem_243 (fun c => ex (-2 * sym (aux_sym_283 b) (aux_sym_5846 c)) • S c F) (fun c c' => by
      rw [aux_eq_lem_3535 hm hl]
      congr 1
      refine eq_of_complex_lem_13 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [aux_lem_8507, aux_eq_lem_10001, aux_eq_lem_11325, aux_eq_lem_9227, ← aux_eq_lem_6377, Int.cast_natCast, hu,
        aux_eq_lem_5543]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [aux_eq_lem_401, eq_of_complex_lem_657, smul_comm, smul_smul (ex (2 * _)), ← aux_lem_32162, aux_lem_8507, aux_eq_lem_11325]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.aux_lem_392 (h₁.aux_sym_79 h (-aux_sym_283 b)) fun l => by
    have e := congrArg (aux_sym_79 1 (-aux_sym_283 b)) (h₂ l)
    rw [eq_of_complex_lem_1000, aux_eq_lem_401, aux_eq_lem_401, aux_lem_5761, smul_comm, ← inv_smul_eq_iff₀ (aux_ne_zero_lem_866 _)] at e
    rw [← e, eq_of_complex_lem_1000, add_comm, smul_smul, aux_eq_lem_2536 (aux_sym_5846 l), aux_eq_lem_16444]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (aux_ne_zero_lem_866 _), ← aux_lem_32162]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← aux_eq_lem_401, ← hc, eq_of_complex_lem_1000, aux_eq_lem_16444, aux_eq_zero_lem_1624, add_neg_cancel, aux_eq_lem_9178]
  simp [aux_eq_lem_5043]

section
variable (h : aux_sym_4990 Ω) (h' : aux_sym_4990 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
  (hM : ∀ a, aux_sym_5201 Ω' (T a) = M *ᵥ aux_sym_5201 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)

include h h' hM hs in
theorem aux_lem_3007 : aux_sym_8435 Ω 1 fun a => aux_sym_4578 Ω' (T a) := by
  simpa using aux_sym_8435.aux_decl_100 h (α := Unit) (k := 1) (l := fun _ => 1) (fun _ => h') (fun _ => h'.aux_sym_5811)
    (fun _ => T) (fun _ => M) (fun _ => hM) (by simpa using hs)

include h' hs in
theorem aux_lem_2256 : (fun a => aux_sym_4578 Ω' (T a)) ≠ 0 := fun e => h'.aux_ne_zero_lem_255 (funext fun y => by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  obtain ⟨a, rfl⟩ := LinearMap.injective_iff_surjective.1 this y
  exact congrFun e a)

include h' hs in
theorem aux_sym_1426 {u : V n} {l l' : (n → ℤ) × (n → ℤ)} (e : T u = aux_sym_5846 l + (2 : ℝ) • aux_sym_5846 l') :
    (aux_sym_79 1 u fun a => aux_sym_4578 Ω' (T a)) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • fun a => aux_sym_4578 Ω' (T a) := by
  funext a
  have k := congrFun (h'.complex_eq_lem_402 (l + (2 : ℤ) • l')) (T a)
  rw [aux_lem_8507, aux_eq_lem_10001, Int.cast_ofNat, ← e, aux_sym_79, hs, ← map_add, ← aux_lem_5761,
    eq_of_complex_lem_13 (s := ((l + (2 : ℤ) • l').1 ⬝ᵥ _ : ℤ)) (t := (l.1 ⬝ᵥ l.2 : ℤ))
      (l.1 ⬝ᵥ l'.2 + l'.1 ⬝ᵥ l.2 + 2 * (l'.1 ⬝ᵥ l'.2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add,
        Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring), aux_lem_5761] at k
  exact k

end

end aux_sym_6445

open aux_sym_6445

theorem aux_sym_4990.aux_decl_369 (h : aux_sym_4990 Ω) (hm : Even m) (h0 : m ≠ 0) (hF : aux_sym_8435 Ω 1 F)
    (hl : ∀ l, aux_sym_79 1 ((m : ℝ) • aux_sym_5846 l) F = F) :
    ∃ c : aux_sym_6119 n m → ℂ, F = ∑ b, c b • aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) := by
  have := NeZero.mk h0
  choose c hc using aux_sym_5281 h hm hF hl
  have k : (Fintype.card (aux_sym_6119 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (aux_sym_6119 n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, complex_card_eq_lem_9, inv_smul_smul₀ k]

theorem aux_sym_4990.aux_lem_21800 (h : aux_sym_4990 Ω) (h0 : m ≠ 0) (hF : aux_sym_8435 Ω 1 F) (hn : F ≠ 0)
    (hl : ∀ l, aux_sym_79 1 ((m : ℝ) • aux_sym_5846 l) F = F) (ha : AuxNs4146 F) : AuxNs4146 (aux_sym_4578 Ω) := by
  have := NeZero.mk (mul_ne_zero two_ne_zero h0)
  have k : (Fintype.card (aux_sym_6119 n (2 * m)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((complex_card_eq_lem_9 (m := 2 * m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c, hc⟩ := aux_sym_5281 h (even_two_mul m) hF (fun l => by
    convert hl ((2 : ℤ) • l) using 2
    rw [aux_eq_lem_10001, smul_smul, mul_comm]
    simp) b
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  obtain ⟨d, hd⟩ := ha
  refine ⟨d / c, fun a r => ?_⟩
  have r₁ : IsRat (a - aux_sym_283 b) := by
    simpa [sub_eq_add_neg] using aux_lem_3293 r (aux_lem_31831 (aux_lem_7882 b) (-1))
  choose x x₁ x₂ using fun l : aux_sym_6119 n (2 * m) => hd _ (aux_lem_3293 r₁ (aux_lem_4014 (up l)))
  have e := congrFun hc (a - aux_sym_283 b)
  simp only [P, S, aux_sym_79, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x₂, sub_add_cancel] at e
  refine ⟨(∑ l : aux_sym_6119 n (2 * m), ex (-2 * sym (aux_sym_283 b) (aux_sym_5846 (up l))) * (ex ((up l).1 ⬝ᵥ (up l).2 : ℤ) *
    (ex ((1 : ℝ) * sym (aux_sym_5846 (up l)) (a - aux_sym_283 b)) * x l))) / ex ((1 : ℝ) * sym (aux_sym_283 b) (a - aux_sym_283 b)), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    refine IsAlgebraic.mul (Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero
      fun l _ => IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (x₁ l)))) (IsAlgebraic.inv ?_)
    · simpa using aux_lem_29474 (aux_lem_7882 b) (aux_lem_4014 _) (-2)
    · simpa only [Rat.cast_intCast] using aux_lem_23223 ((up l).1 ⬝ᵥ (up l).2 : ℤ)
    · simpa using aux_lem_29474 (aux_lem_4014 _) r₁ 1
    · simpa using aux_lem_29474 (aux_lem_7882 b) r₁ 1
  · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero c0 (aux_ne_zero_lem_866 _)), mul_comm, mul_assoc, ← e,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem aux_sym_4990.of_matrix_linear_map_lem_10 (h : aux_sym_4990 Ω) (h' : aux_sym_4990 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, aux_sym_5201 Ω' (T a) = M *ᵥ aux_sym_5201 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ a, IsRat a → IsRat (T a)) (ha : AuxNs4146 (aux_sym_4578 Ω')) : AuxNs4146 (aux_sym_4578 Ω) := by
  obtain ⟨s, hs'⟩ := Module.Finite.fg_top (R := ℤ) (M := (n → ℤ) × (n → ℤ))
  choose D u D₀ hD using fun l => hT _ (aux_lem_4014 l)
  have key : ∀ l, ∃ l', ((∏ i ∈ s, D i : ℕ) : ℝ) • T (aux_sym_5846 l) = aux_sym_5846 l' := fun l => by
    have : l ∈ Submodule.span ℤ (s : Set _) := hs' ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem D hx
      exact ⟨(k : ℤ) • u x, by rw [hk, aux_eq_lem_10001, ← hD, smul_smul, mul_comm]; simp⟩
    | zero => exact ⟨0, by simp [aux_eq_zero_lem_1117]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [aux_lem_8507, aux_lem_8507, map_add, smul_add, hx, hy]⟩
    | smul k x _ hx =>
      obtain ⟨x', hx⟩ := hx
      exact ⟨k • x', by rw [aux_eq_lem_10001, aux_eq_lem_10001, map_smul, smul_comm, hx]⟩
  refine h.aux_lem_21800 (m := 2 * ∏ i ∈ s, D i)
    (mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => D₀ i)) (aux_lem_3007 h h' T M hM hs)
    (aux_lem_2256 h' T hs) (fun l => ?_) (ha.imp fun c hc a r => hc _ (hT a r))
  obtain ⟨l', e⟩ := key l
  rw [aux_sym_1426 h' T hs (l := 0) (l' := l') (by
    rw [aux_eq_zero_lem_1117, zero_add, ← e, map_smul, smul_smul, Nat.cast_mul, Nat.cast_ofNat])]
  simp

theorem aux_sym_4990.aux_sym_4634 (h : aux_sym_4990 Ω) (h' : aux_sym_4990 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, aux_sym_5201 Ω' (T a) = M *ᵥ aux_sym_5201 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ l, ∃ l', T (aux_sym_5846 l) = aux_sym_5846 l + (2 : ℝ) • aux_sym_5846 l') :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ a, aux_sym_4578 Ω' (T a) = c * aux_sym_4578 Ω a) ∧ ∀ m : ℕ,
      (∀ l, ∃ l', T (aux_sym_5846 l) = aux_sym_5846 l + (2 * m ^ 2 : ℝ) • aux_sym_5846 l') →
        ∀ a, aux_sym_317 m Ω' (T a) = c • aux_sym_317 m Ω a := by
  obtain ⟨c, hc⟩ := h.aux_lem_392 (aux_lem_3007 h h' T M hM hs) fun l => (hT l).elim fun _ => aux_sym_1426 h' T hs
  have k : ∀ a, aux_sym_4578 Ω' (T a) = c * aux_sym_4578 Ω a := congrFun hc
  refine ⟨c, fun e => aux_lem_2256 h' T hs (by rw [hc, e, zero_smul]), k, fun m hm a => funext fun b => ?_⟩
  obtain ⟨l, hl⟩ := hm (up b)
  obtain ⟨u, hu⟩ := aux_sym_9272 b
  have e₁ : T (aux_sym_283 b) = aux_sym_283 b + (2 * m : ℝ) • aux_sym_5846 l := by
    rw [aux_sym_10726, map_smul, hl, smul_add, smul_smul]
    congr 2
    by_cases h : (m : ℝ) = 0
    · simp [h]
    · field_simp
  have e₂ := congrFun (h'.complex_eq_lem_402 ((2 * m : ℤ) • l)) (T ((m : ℝ) • a) + aux_sym_283 b)
  rw [← aux_lem_5761, eq_of_complex_lem_13 (t := 0) (2 * m ^ 2 * (l.1 ⬝ᵥ l.2)) (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring), aux_eq_lem_5043, one_smul, aux_eq_lem_10001, aux_sym_79] at e₂
  push_cast at e₂
  have e₃ := k ((m : ℝ) • a + aux_sym_283 b)
  have e₄ := hs (aux_sym_283 b) ((m : ℝ) • a)
  rw [map_add, e₁, ← add_assoc] at e₃
  rw [e₁, aux_eq_lem_12285] at e₄
  rw [Pi.smul_apply, aux_sym_317, aux_sym_317, aux_sym_79, aux_sym_79, smul_eq_mul, ← map_smul, ← e₂, e₃, ← mul_assoc, ← aux_lem_32162,
    mul_left_comm]
  congr 2
  refine eq_of_complex_lem_13 (l.1 ⬝ᵥ u.2 - l.2 ⬝ᵥ u.1) ?_
  rw [← e₄, aux_eq_lem_11325, aux_eq_lem_6377 _ (aux_sym_283 b), mul_assoc 2, ← aux_eq_lem_9227, hu, aux_eq_lem_5543]
  push_cast
  ring

omit [DecidableEq n] in
theorem AuxNs4146.aux_sym_317 (ha : AuxNs4146 (aux_sym_4578 Ω)) : ∃ c : ℂ, ∀ (m : ℕ) a, IsRat a → ∀ b,
    ∃ x : ℂ, IsAlgebraic ℚ x ∧ aux_sym_317 m Ω a b = c * x := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨c, fun m a r b => ?_⟩
  have r₁ : IsRat ((m : ℝ) • a) := by simpa using aux_lem_31831 r m
  obtain ⟨x, x₁, x₂⟩ := hc _ (aux_lem_3293 r₁ (aux_lem_7882 b))
  refine ⟨_, (aux_lem_29474 (aux_lem_7882 b) r₁ 1).mul x₁, ?_⟩
  rw [K.aux_sym_317, aux_sym_79, x₂, mul_left_comm]
  simp

theorem aux_sym_4990.aux_lem_211 (h : aux_sym_4990 Ω) (h' : aux_sym_4990 Ω') (h0 : m ≠ 0) (c : ℂ) : aux_sym_317 m Ω 0 = c • aux_sym_317 m Ω' 0 ↔
    ∀ l, aux_sym_4578 Ω ((m : ℝ)⁻¹ • aux_sym_5846 l) = c * aux_sym_4578 Ω' ((m : ℝ)⁻¹ • aux_sym_5846 l) := by
  have := NeZero.mk h0
  have e : ∀ W b, aux_sym_317 m W 0 b = aux_sym_4578 W (aux_sym_283 (n := n) b) := fun W b => by simp [aux_sym_317, aux_sym_79, sym, aux_eq_lem_5043]
  refine ⟨fun k l => ?_, fun k => funext fun b => by rw [Pi.smul_apply, e, e, aux_sym_10726, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := aux_sym_27 (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show up (0 : aux_sym_6119 n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.complex_eq_lem_402 l') (aux_sym_283 r)
  have k₃ := congrFun (h'.complex_eq_lem_402 l') (aux_sym_283 r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, aux_lem_8507, aux_eq_lem_10001, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← aux_sym_10726]
  simp only [aux_sym_79, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (aux_ne_zero_lem_866 _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end AuxNs2092.K
