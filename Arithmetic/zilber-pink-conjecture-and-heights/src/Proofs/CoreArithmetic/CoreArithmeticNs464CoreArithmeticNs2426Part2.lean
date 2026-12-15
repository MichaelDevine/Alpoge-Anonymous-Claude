module

public import Proofs.CoreArithmetic.CoreArithmeticNs464SumAbsLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs464CoreArithmeticNs3936Part2

@[expose] public section

open Finset
open scoped ENNReal
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464

instance {L L' : Type*} [Lattice L] [Lattice L'] [IsModularLattice L] [IsModularLattice L'] :
    IsModularLattice (L × L') where
  sup_inf_le_assoc_of_le _ _ h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le _ h.1, IsModularLattice.sup_inf_le_assoc_of_le _ h.2⟩

variable {L : Type*} [Lattice L]

structure CoreArithmeticNs2426 (M : CoreArithmeticNs3936 L) (s t v C : ℝ) (P₀ P₁ P Q₀ Q₁ Q : ℝ → L) (B : L) : Prop where
  hs : 0 < s
  ht : 0 < t
  hst : s + t = 1
  core_arithmetic_eq_lem_15176 : 0 ≤ v
  hC : 0 ≤ C
  mono_fld_10 : Monotone P₀
  mono_fld_6 : Monotone P₁
  matrix_linear_mem_lem_2048 : Monotone P
  mono_fld_8 : Monotone Q₀
  mono_fld_4 : Monotone Q₁
  mQ : Monotone Q
  col : ∀ a a', P (s * a + t * a') ≤ P₀ a ⊔ P₁ a' ⊔ B
  row : ∀ a a' Λ, Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ) ≤ Q (s * a + t * a')
  prop_fld_1382 : B ≤ Q₀ 0
  prop_fld_400 : B ≤ Q₁ 0
  bot : B ≤ Q 0
  exp_eq_fld_2 : ∀ a a', M.rel (P₀ a) (Q₀ a') = .ofReal (v * Real.exp (a - a'))
  exp_eq_fld_4 : ∀ a a', M.rel (P₁ a) (Q₁ a') = .ofReal (v * Real.exp (a - a'))
  val : ∀ a a', M.rel (P a) (Q a') = .ofReal (v * Real.exp (a - a'))
  exp_le_fld_20 : ∀ a a', M.rel (P₀ a) (Q₁ a') ≤ .ofReal (C * Real.exp (a - a'))
  exp_le_fld_8 : ∀ a a', M.rel (P₁ a) (Q₀ a') ≤ .ofReal (C * Real.exp (a - a'))

namespace CoreArithmeticNs2426
variable {M : CoreArithmeticNs3936 L} {s t v C : ℝ} {P₀ P₁ P Q₀ Q₁ Q : ℝ → L} {B : L}

theorem symm (h : CoreArithmeticNs2426 M s t v C P₀ P₁ P Q₀ Q₁ Q B) : CoreArithmeticNs2426 M t s v C P₁ P₀ P Q₁ Q₀ Q B :=
  ⟨h.ht, h.hs, by linarith [h.hst], h.core_arithmetic_eq_lem_15176, h.hC, h.mono_fld_6, h.mono_fld_10, h.matrix_linear_mem_lem_2048, h.mono_fld_4, h.mono_fld_8, h.mQ,
    fun a a' => by rw [add_comm, sup_comm (P₁ a)]; exact h.col a' a,
    fun a a' Λ => by rw [add_comm, inf_comm (Q₁ a), sup_comm (P₁ Λ)]; exact h.row a' a Λ,
    h.prop_fld_400, h.prop_fld_1382, h.bot, h.exp_eq_fld_4, h.exp_eq_fld_2, h.val, h.exp_le_fld_8, h.exp_le_fld_20⟩

def mvpoly_poly_eq_lem_28 (P₀ P₁ Q₀ Q₁ : ℝ → L) (B T : L) (y a : ℝ) : L × L :=
  (P₀ a ⊔ P₁ (a - y) ⊔ B, Q₀ a ⊓ Q₁ (a + y) ⊓ T)

variable (h : CoreArithmeticNs2426 M s t v C P₀ P₁ P Q₀ Q₁ Q B)
include h

theorem mono_le_lem_68 (T : L) (y : ℝ) : Monotone (mvpoly_poly_eq_lem_28 P₀ P₁ Q₀ Q₁ B T y) := fun a b hab =>
  Prod.mk_le_mk.2 ⟨sup_le_sup_right (sup_le_sup (h.mono_fld_10 hab) (h.mono_fld_6 (by linarith))) _,
    inf_le_inf_right _ (inf_le_inf (h.mono_fld_8 hab) (h.mono_fld_4 (by linarith)))⟩

theorem core_arithmetic_le_lem_5824 (T : L) (y a : ℝ) : P (a - t * y) ≤ (mvpoly_poly_eq_lem_28 P₀ P₁ Q₀ Q₁ B T y a).1 := by
  have := h.col a (a - y)
  rwa [show s * a + t * (a - y) = a - t * y by linear_combination a * h.hst] at this

variable [IsModularLattice L]

theorem core_arithmetic_le_lem_1342 {a a' Λ b : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : s * a + t * a' ≤ b) :
    Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ ⊔ B) ≤ Q b := by
  have hB : B ≤ Q₀ a ⊓ Q₁ a' := le_inf (h.prop_fld_1382.trans (h.mono_fld_8 ha)) (h.prop_fld_400.trans (h.mono_fld_4 ha'))
  have polynomial_rings_eq_lem_496 : 0 ≤ b := by nlinarith [h.hs, h.ht]
  rw [← inf_sup_assoc_of_le _ hB]
  exact sup_le ((h.row a a' Λ).trans (h.mQ hb)) (h.bot.trans (h.mQ polynomial_rings_eq_lem_496))

theorem core_arithmetic_le_lem_1290 {y a Λ b : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : a + t * y ≤ b) :
    (mvpoly_poly_eq_lem_28 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤ Q b :=
  h.core_arithmetic_le_lem_1342 ha (by linarith) (by linear_combination hb + a * h.hst)

theorem exp_norm_eq_lem_60 {y a Λ : ℝ} (hy : 0 ≤ y) (h0 : 0 ≤ a) (ha : a ≤ Λ) :
    M.rel (mvpoly_poly_eq_lem_28 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).1
        (mvpoly_poly_eq_lem_28 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤
      .ofReal (v + (v + 2 * C) * Real.exp (-y)) := by
  have hC := h.hC
  have core_arithmetic_eq_lem_15176 := h.core_arithmetic_eq_lem_15176
  simp only [mvpoly_poly_eq_lem_28]
  rw [M.core_arithmetic_ne_lem_222 (sup_le_sup_right (sup_le_sup (h.mono_fld_10 ha) (h.mono_fld_6 (by linarith))) _),
    M.core_arithmetic_le_lem_5726 _ (le_inf (h.prop_fld_1382.trans (h.mono_fld_8 h0)) (h.prop_fld_400.trans (h.mono_fld_4 (by linarith))))]
  refine (M.core_arithmetic_le_lem_4724 _ _ _).trans ((add_le_add (M.sum_le_lem_1072 _ _ _)
    (M.sum_le_lem_1072 _ _ _)).trans ((add_le_add (add_le_add (h.exp_eq_fld_2 _ _).le (h.exp_le_fld_20 _ _))
    (add_le_add (h.exp_le_fld_8 _ _) (h.exp_eq_fld_4 _ _).le)).trans ?_))
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [sub_self, Real.exp_zero, show a - (a + y) = -y by ring, show a - y - a = -y by ring]
    nlinarith [mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith : a - y - (a + y) ≤ -y)) core_arithmetic_eq_lem_15176]
  all_goals positivity

omit [IsModularLattice L] in
theorem core_arithmetic_le_lem_1006 {η : ℝ} (hη : 0 ≤ η) {k l : ℕ} (hk : k ≤ l + 1) :
    l * η ≤ (l + 1 : ℕ) * (η / s) - t * (k * η) := by
  have hs := h.hs
  have ht := h.ht
  have hu : 0 ≤ η / s := div_nonneg hη hs.le
  have hk' : (k : ℝ) ≤ l + 1 := by exact_mod_cast hk
  obtain ⟨u, rfl⟩ : ∃ u, η = s * u := ⟨η / s, by field_simp⟩
  rw [mul_div_cancel_left₀ _ hs.ne'] at hu ⊢
  obtain rfl : t = 1 - s := by linarith [h.hst]
  push_cast
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ht.le hs.le) hu) (sub_nonneg.2 hk'),
    mul_nonneg hs.le hu,
    mul_nonneg (mul_nonneg (sq_nonneg (1 - s)) hu) (by positivity : (0:ℝ) ≤ l + 1)]

omit [IsModularLattice L] in
theorem core_arithmetic_le_lem_1076 {η : ℝ} (hη : 0 ≤ η) {k i q n : ℕ} (hq : t * n ≤ q) (hn : i + q + k ≤ n) :
    i * (η / s) + t * (k * η) ≤ (i + q : ℕ) * η := by
  have hs := h.hs
  have ht := h.ht
  have hu : 0 ≤ η / s := div_nonneg hη hs.le
  have hn' : (i : ℝ) + q + k ≤ n := by exact_mod_cast hn
  obtain ⟨u, rfl⟩ : ∃ u, η = s * u := ⟨η / s, by field_simp⟩
  rw [mul_div_cancel_left₀ _ hs.ne'] at hu ⊢
  obtain rfl : t = 1 - s := by linarith [h.hst]
  have key : (i : ℝ) + s * (1 - s) * k ≤ s * (i + q) := by
    nlinarith [mul_le_mul_of_nonneg_left hn' ht.le, mul_nonneg (mul_nonneg ht.le ht.le)
      (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left key hu]

theorem exp_le_lem_2 {η Λ : ℝ} (hη : 0 ≤ η) {k l n p q : ℕ} (hk : k ≤ l + 1) (hn : l + 1 + k ≤ n)
    (hp : s * n ≤ p) (hq : t * n ≤ q) (hl : l + 1 < p + q) {z : ℕ → L × L}
    (hz : CoreArithmeticNs1388 (fun i : ℕ => mvpoly_poly_eq_lem_28 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (i * (η / s)))
      (fun j : ℕ => mvpoly_poly_eq_lem_28 P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (j * (η / t))) p q z)
    [BoundedOrder L] :
    M.rel ((P₀ (l * η) ⊔ B) ⊓ (P₁ (l * η) ⊔ B)) (P (l * η) ⊔ Q (l * η + η)) +
        .ofReal (v * Real.exp (-η)) ≤
      M.rel (z (l + 1)).1 (z (l + 1)).2 := by
  have hs := h.hs
  have ht := h.ht
  have h_eq_hyp_3694 : 0 ≤ (k : ℝ) * η := by positivity
  have core_arithmetic_eq_of_matrix_lem_476 : ∀ i j : ℕ, s * (i * (η / s)) + t * (j * (η / t)) = (i + j : ℕ) * η := by
    intro i j; push_cast; field_simp <;> ring
  set m := (P₀ (l * η) ⊔ B) ⊓ (P₁ (l * η) ⊔ B) with hm
  have up : (z (l + 1)).2 ≤ Q (l * η + η) := by
    refine (Prod.le_def.1 (hz.le (l + 1) hl (⊤, Q (l * η + η)) (fun i _ j _ e => ?_)
      (fun i _ e => ?_) (fun j _ e => ?_))).2 <;> refine Prod.le_def.2 ⟨le_top, ?_⟩
    · have := h.core_arithmetic_le_lem_1342 (Λ := Λ) (b := l * η + η) (by positivity) (by positivity)
        ((core_arithmetic_eq_of_matrix_lem_476 i j).le.trans (le_of_eq (by rw [e]; push_cast; ring)))
      simp only [mvpoly_poly_eq_lem_28, Prod.snd_inf]
      order
    · have := h.core_arithmetic_le_lem_1076 hη hq (by omega : i + q + k ≤ n)
      rw [e] at this; push_cast at this
      exact h.core_arithmetic_le_lem_1290 h_eq_hyp_3694 (by positivity) (by linarith)
    · have := h.symm.core_arithmetic_le_lem_1076 hη hp (by omega : j + p + k ≤ n)
      rw [show j + p = l + 1 by omega] at this; push_cast at this
      have := h.symm.core_arithmetic_le_lem_1290 (Λ := Λ) h_eq_hyp_3694 (by positivity : 0 ≤ (j : ℝ) * (η / t))
        (b := l * η + η) (by linarith)
      rwa [sup_comm (P₁ Λ)] at this
  have low : P (l * η) ⊔ m ≤ (z (l + 1)).1 := by
    refine (Prod.le_def.1 (hz.ge (l + 1) hl (P (l * η) ⊔ m, ⊥)
      (fun i _ j _ e => Prod.le_def.2 ⟨?_, bot_le⟩) (fun _ => Prod.le_def.2 ⟨?_, bot_le⟩)
      (fun _ => Prod.le_def.2 ⟨?_, bot_le⟩))).1
    · have := h.col (i * (η / s)) (j * (η / t))
      rw [core_arithmetic_eq_of_matrix_lem_476, show i + j = l by omega] at this
      simp only [mvpoly_poly_eq_lem_28, Prod.fst_sup, hm]
      rcases le_total (l * η : ℝ) (i * (η / s)) with hi | hi
      · have := h.mono_fld_10 hi
        order
      · have hj : (l * η : ℝ) ≤ j * (η / t) := by
          by_contra! hc
          have h5 := mul_lt_mul_of_pos_left hc ht
          have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left hi hs.le
          have h7 := core_arithmetic_eq_of_matrix_lem_476 i j
          rw [show i + j = l by omega] at h7
          have h_dvd_hyp_98 : (s + t) * (l * η) = l * η := by rw [h.hst, one_mul]
          linarith
        have := h.mono_fld_6 hj
        order
    · have h1 := (h.matrix_linear_mem_lem_2048 (h.core_arithmetic_le_lem_1006 hη hk)).trans (h.core_arithmetic_le_lem_5824 (P₀ Λ ⊔ P₁ Λ ⊔ B) _ _)
      have h2 := h.core_arithmetic_le_lem_1006 hη (Nat.zero_le (l + 1))
      simp only [mvpoly_poly_eq_lem_28, hm, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h1 h2 ⊢
      have := h.mono_fld_10 h2
      order
    · have h1 := (h.matrix_linear_mem_lem_2048 (h.symm.core_arithmetic_le_lem_1006 hη hk)).trans (h.symm.core_arithmetic_le_lem_5824 (P₀ Λ ⊔ P₁ Λ ⊔ B) _ _)
      have h2 := h.symm.core_arithmetic_le_lem_1006 hη (Nat.zero_le (l + 1))
      simp only [mvpoly_poly_eq_lem_28, hm, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h1 h2 ⊢
      have := h.mono_fld_6 h2
      order
  have core_arithmetic_eq_lem_15176 : M.rel (P (l * η)) (Q (l * η + η)) = .ofReal (v * Real.exp (-η)) := by
    rw [h.val]; ring_nf
  rw [← core_arithmetic_eq_lem_15176, ← M.sup m, ← M.sup (P (l * η)), ← M.add le_sup_right le_sup_right, ← sup_assoc,
    M.sup]
  exact M.mono (by rwa [sup_comm]) up

theorem schemes_curves_exists_of_scheme_lem_6 {η : ℝ} (hη : 0 ≤ η) (k N : ℕ) (hN : 0 < N) [BoundedOrder L] : ∃ a ≥ 0,
    M.rel ((P₀ a ⊔ B) ⊓ (P₁ a ⊔ B)) (P a ⊔ Q (a + η)) + .ofReal (v * Real.exp (-η)) ≤
      .ofReal ((N + 2 * k + 3) / N * (v + (v + 2 * C) * Real.exp (-(k * η)))) := by
  have hs := h.hs
  have ht := h.ht
  have hus : 0 ≤ η / s := div_nonneg hη hs.le
  have hut : 0 ≤ η / t := div_nonneg hη ht.le
  have h_eq_hyp_3694 : 0 ≤ (k : ℝ) * η := by positivity
  set r := v + (v + 2 * C) * Real.exp (-(k * η))
  set n := N + 2 * k + 1 with hn
  set p := ⌈s * n⌉₊
  set q := ⌈t * n⌉₊
  have hp : s * n ≤ p := Nat.le_ceil _
  have hq : t * n ≤ q := Nat.le_ceil _
  have e : s * n + t * n = n := by rw [← add_mul, h.hst, one_mul]
  have hpq : n ≤ p + q := by exact_mod_cast (by linarith : (n : ℝ) ≤ p + q)
  have hpq' : p + q ≤ N + 2 * k + 3 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ s * n)
    have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * n)
    have : ((p + q : ℕ) : ℝ) < n + 2 := by push_cast; linarith
    have : p + q < n + 2 := by exact_mod_cast this
    omega
  set Λ := p * (η / s) + q * (η / t)
  set f : L × L → ℝ≥0∞ := fun A => M.rel A.1 A.2
  obtain ⟨z, hz, hsum⟩ := sum_exists_of_mono_lem
    (x := fun i : ℕ => mvpoly_poly_eq_lem_28 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (i * (η / s)))
    (y := fun j : ℕ => mvpoly_poly_eq_lem_28 P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (j * (η / t))) f
    (fun a b => M.core_arithmetic_le_lem_3222 a.1 a.2 b.1 b.2)
    (fun i j hij => h.mono_le_lem_68 _ _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hus))
    (fun i j hij => h.symm.mono_le_lem_68 _ _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hut))
    p q
  have hx : ∀ i ∈ range p, f (mvpoly_poly_eq_lem_28 P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (i * (η / s))) ≤
      .ofReal r := fun i hi => h.exp_norm_eq_lem_60 h_eq_hyp_3694 (by positivity) (le_add_of_le_of_nonneg
        (by gcongr; exact_mod_cast (mem_range.1 hi).le) (by positivity))
  have hy : ∀ j ∈ range q, f (mvpoly_poly_eq_lem_28 P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (j * (η / t))) ≤
      .ofReal r := fun j hj => by
    have := h.symm.exp_norm_eq_lem_60 (Λ := Λ) h_eq_hyp_3694 (by positivity : 0 ≤ (j : ℝ) * (η / t))
      (le_add_of_nonneg_of_le (by positivity) (by gcongr; exact_mod_cast (mem_range.1 hj).le))
    rwa [sup_comm (P₁ Λ)] at this
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have key : ((N + 2 * k + 3 : ℕ) : ℝ≥0∞) * .ofReal r =
      (N : ℝ≥0∞) * .ofReal ((N + 2 * k + 3) / N * r) := by
    rw [← ENNReal.ofReal_natCast (N + 2 * k + 3), ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; field_simp
  obtain ⟨m, hm, hle⟩ := ENNReal.exists_le_of_sum_le (s := Ico (k + 1) (k + 1 + N))
    (f := fun m => f (z m)) (g := fun _ => .ofReal ((N + 2 * k + 3) / N * r))
    (nonempty_Ico.2 (by omega)) (by
      beta_reduce
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show k + 1 + N - (k + 1) = N by omega, ← key]
      calc _ ≤ ∑ m ∈ range (p + q), f (z m) :=
            sum_le_sum_of_subset (fun m hm => by simp only [mem_Ico, mem_range] at hm ⊢; omega)
        _ ≤ ((p + q : ℕ) : ℝ≥0∞) * .ofReal r := by
          refine hsum.trans ?_
          rw [Nat.cast_add, add_mul]
          exact add_le_add ((sum_le_card_nsmul _ _ _ hx).trans (by simp))
            ((sum_le_card_nsmul _ _ _ hy).trans (by simp))
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpq') zero_le)
  simp only [mem_Ico] at hm
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  exact ⟨l * η, by positivity, (h.exp_le_lem_2 hη (by omega) (by omega) hp hq (by omega) hz).trans hle⟩

theorem core_arithmetic_exists_lem_1166 {ε : ℝ} (hε : 0 < ε) [BoundedOrder L] :
    ∃ a ≥ 0, M.rel ((P₀ a ⊔ B) ⊓ (P₁ a ⊔ B)) (P a ⊔ Q (a + 1)) ≤ .ofReal ε := by
  have core_arithmetic_eq_lem_15176 := h.core_arithmetic_eq_lem_15176
  have hC := h.hC
  set η := min 1 (ε / (3 * (v + 1)))
  have h_lt_hyp_1032 : 0 < η := lt_min one_pos (by positivity)
  have h_le_hyp_6070 : η ≤ 1 := min_le_left _ _
  have h_val_hyp_118 : v * η ≤ ε / 3 := by
    have : η ≤ ε / (3 * (v + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * (v + 2 * C) / (ε * η))
  have hδ : (v + 2 * C) * Real.exp (-(k * η)) ≤ ε / 3 := by
    have he : (k * η + 1) * Real.exp (-(k * η)) ≤ 1 := by
      calc _ ≤ Real.exp (k * η) * Real.exp (-(k * η)) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    rw [div_lt_iff₀ (by positivity)] at hk
    nlinarith [mul_lt_mul_of_pos_right hk (Real.exp_pos (-(k * η))),
      mul_le_mul_of_nonneg_left he hε.le, mul_nonneg hε.le (Real.exp_pos (-(k * η))).le]
  have hr : 0 ≤ v + (v + 2 * C) * Real.exp (-(k * η)) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * (2 * k + 3) * (v + (v + 2 * C) * Real.exp (-(k * η))) / ε)
  have val_fld_4070 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  obtain ⟨a, ha, hX⟩ := h.schemes_curves_exists_of_scheme_lem_6 h_lt_hyp_1032.le k N (by exact_mod_cast val_fld_4070)
  have matrix_linear_eq_lem_5150 : v * (1 - η) ≤ v * Real.exp (-η) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-η)]) core_arithmetic_eq_lem_15176
  have h_eq_hyp_6764 : (N + 2 * k + 3) / N * (v + (v + 2 * C) * Real.exp (-(k * η))) ≤
      ε + v * Real.exp (-η) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ val_fld_4070]
    rw [div_lt_iff₀ hε] at hN
    nlinarith [mul_le_mul_of_nonneg_left hδ val_fld_4070.le, mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 val_fld_4070.le,
      mul_le_mul_of_nonneg_left h_val_hyp_118 val_fld_4070.le]
  have hX' := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (hX.trans
    ((ENNReal.ofReal_le_ofReal h_eq_hyp_6764).trans (ENNReal.ofReal_add hε.le (by positivity)).le))
  exact ⟨a, ha, (M.core_arithmetic_le_lem_88 _ (sup_le_sup_left (h.mQ (by linarith)) _)).trans hX'⟩

end CoreArithmeticNs2426
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464
