module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Chain2
open CoreArithmeticNs3666

structure ConvexMeasureConeNs24 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem convex_measure_lt_lem_328 : ∀ᶠ s : Sc in val_eq_lem_8, ConvexMeasureConeNs24 s := by
  filter_upwards [convex_measure_eventually_lem_10 100, convex_measure_le_lem_3816 100 2, convex_measure_le_lem_3066 1 1] with s h₁ h₂ h₃
    using ⟨h₁, h₂, by simpa using h₃⟩

namespace ConvexMeasureConeNs24
variable {s : Sc} (h : ConvexMeasureConeNs24 s)
include h
theorem convex_measure_le_lem_750 : 0 < s.t := by linarith [h.t]
theorem convex_measure_le_lem_3398 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 : 100 ≤ s.lam := by nlinarith [h.t, h.lam]
theorem matrix_linear_le_lem_14 : 1 ≤ s.lam := by linarith [h.matrix_linear_mem_of_mvpoly_poly_lem_134]
theorem tendsto_eventually_lem_46 : 0 < s.lam := by linarith [h.matrix_linear_mem_of_mvpoly_poly_lem_134]
theorem convex_measure_lt_lem_126 (a : ℕ) : 0 < s.coreArithmeticDef_1504 a := pow_pos (inv_pos.2 h.convex_measure_le_lem_750) a
theorem convex_measure_le_lem_2670 (c : ℕ) : 0 < s.convexMeasureDef_126 c := pow_pos (inv_pos.2 h.tendsto_eventually_lem_46) c
theorem convex_measure_le_lem_3740 {a b : ℕ} (hab : a ≤ b) : s.coreArithmeticDef_1504 b ≤ s.coreArithmeticDef_1504 a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.convex_measure_le_lem_750.le) (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem convex_measure_le_lem_3056 {a b : ℕ} (hab : a ≤ b) : s.convexMeasureDef_126 b ≤ s.convexMeasureDef_126 a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.tendsto_eventually_lem_46.le) (inv_le_one_of_one_le₀ h.matrix_linear_le_lem_14) hab
theorem convex_measure_le_lem_3678 (c : ℕ) : s.convexMeasureDef_126 c ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 h.tendsto_eventually_lem_46.le) (inv_le_one_of_one_le₀ h.matrix_linear_le_lem_14)
theorem convex_measure_eq_lem_3304 : s.lam * s.convexMeasureDef_126 1 = 1 := by
  rw [Sc.convexMeasureDef_126, pow_one, mul_inv_cancel₀ h.tendsto_eventually_lem_46.ne']
theorem convex_measure_le_lem_1402 (r a : ℕ) : s.t ^ r * s.coreArithmeticDef_1504 (a + r) = s.coreArithmeticDef_1504 a := by
  rw [Sc.coreArithmeticDef_1504, Sc.coreArithmeticDef_1504, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.convex_measure_le_lem_750.ne', one_pow,
    mul_one]
theorem convex_measure_le_lem_452 (a : ℕ) : 100 * s.coreArithmeticDef_1504 (a + 1) ≤ s.coreArithmeticDef_1504 a := by
  have h₁ : 100 * s.t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h.convex_measure_le_lem_750]; exact h.t
  rw [Sc.coreArithmeticDef_1504, Sc.coreArithmeticDef_1504, pow_succ]; nlinarith [pow_pos (inv_pos.2 h.convex_measure_le_lem_750) a]
theorem convex_measure_le_lem_2836 {a b : ℕ} (hab : a < b) : 100 * s.coreArithmeticDef_1504 b ≤ s.coreArithmeticDef_1504 a :=
  (mul_le_mul_of_nonneg_left (h.convex_measure_le_lem_3740 hab) (by norm_num)).trans (h.convex_measure_le_lem_452 a)
theorem convex_measure_le_lem_4186 {a : ℕ} (ha : 0 < a) : 100 * s.coreArithmeticDef_1504 a ≤ 1 := by
  simpa [Sc.coreArithmeticDef_1504] using h.convex_measure_le_lem_2836 ha
theorem artin_galois_le_of_nat_deg_lem {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.matrix_linear_le_lem_14 hab
theorem convex_measure_le_lem_766 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b := by
  have := h.artin_galois_le_of_nat_deg_lem hab; rw [pow_succ'] at this; nlinarith [h.matrix_linear_mem_of_mvpoly_poly_lem_134, pow_pos h.tendsto_eventually_lem_46 a]
theorem convex_measure_le_lem_26 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.matrix_linear_le_lem_14
theorem convex_measure_le_lem_3190 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.convex_measure_le_lem_766 ha, h.convex_measure_le_lem_766 hb, pow_pos h.tendsto_eventually_lem_46 m]
theorem convex_measure_le_lem_4136 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.tendsto_eventually_lem_46]
theorem convex_measure_le_lem_2644 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.matrix_linear_le_lem_14.trans h.J) (by norm_num)
theorem log_eventually_lem_26 : s.J ≤ 2 * s.J ^ 2 := by
  nlinarith [le_self_pow₀ (h.matrix_linear_le_lem_14.trans h.J) two_ne_zero, sq_nonneg s.J]

end ConvexMeasureConeNs24

theorem convex_measure_le_lem_814 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, 1 ≤ s.ArtinGaloisStruct12 n C₀ := by
  filter_upwards [convex_measure_eventually_lem_42 1] with s hs using Nat.ceil_pos.2 (pow_pos (by linarith) _)
theorem log_le_lem_1560 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ k ≤ m,
    400 * Real.log (s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [convex_measure_le_lem_2348 n h, convex_measure_le_lem_814 n h, convex_measure_eventually_lem_10 (800 + 400 * m * ((n + 4) * C₀ + 21)), convex_measure_eventually_lem_10 1]
    with s hD hb hc h₁ k hk
  have hB : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := by exact_mod_cast hb
  have log_height_finrank_log_le_lem_8 : ((s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ 3 * (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ m := by
    push_cast; linarith [pow_le_pow_right₀ hB hk, one_le_pow₀ (n := m) hB]
  have hl := Real.log_le_log (by positivity) log_height_finrank_log_le_lem_8
  rw [Real.log_mul (by norm_num) (pow_pos (by linarith) m).ne', Real.log_pow] at hl
  have h3 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hD.2.1 (Nat.cast_nonneg m)
  have ht := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ s.t)
  rw [Sc.CoreArithmeticNs2686] at hm
  nlinarith

theorem convex_measure_eq_lem_6072 {C₀ : ℕ} {J ε : ℝ} {α : PolynomialRingsNs922 C₀ J → Type*} [∀ p, Nonempty (α p)]
    {Q : ∀ p, α p → Prop}
    (h : ConvexMeasureNs2124 ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, ConvexMeasureNs2124 ε fun p => Q p (f p) := by
  classical
  refine ⟨fun p => if hp : ∃ x, Q p x then hp.choose else Classical.arbitrary _, h.mono le_rfl ?_⟩
  exact fun p hp => by simpa only [hp, ↓reduceDIte] using hp.choose_spec

theorem convex_measure_eq_lem_2088 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : MatrixLinearNs1134 (artinGaloisDef_50 q l) :=
  CombinatoricsGraphNs104.convex_measure_prop_of_card_lem_18 (convex_measure_lt_lem_230 hq l)
    ((CombinatoricsGraphNs104.disjoint_card_exists_lem_2 hq l).trans (ZMod.card q).symm)
theorem abs_zmod_le_lem_4 {q : ℕ} {X : towerBound → ZMod q} (h : Loc X) : Loc (core_arithmetic_iff_lem_206 X) := h.comp fun x => (x.val : ℤ)
theorem abs_zmod_le_lem_14 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) (ω : towerBound) : |(core_arithmetic_iff_lem_206 X ω : ℝ)| ≤ q := by
  show |(((X ω).val : ℤ) : ℝ)| ≤ q
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem zmod_eq_lem_600 {q : ℕ} [NeZero q] {X : towerBound → ZMod q} {V : towerBound → ℤ} (hX : MatrixLinearNs1134 X)
    (hi : Indep X V) : MatrixLinearNs1134 (mvpolyPolyDef_12 X V) :=
  (hi.wittSubspaceDef_454 hX fun v => Equiv.addRight (v : ZMod q)).1
theorem core_arithmetic_eq_lem_12090 {Γ : Type} (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z := by
  rw [← CombinatoricsGraphNs104.witt_subspace_eq_lem_1874, inv_mul_cancel]; rfl
theorem convex_measure_eq_lem_930 {Γ : Type} (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ Z) = Z := by
  rw [← CombinatoricsGraphNs104.witt_subspace_eq_lem_1874, mul_inv_cancel]; rfl
theorem convex_measure_exists_lem_464 (q : ℕ) (m : CombinatoricsGraphNs16) : ∃ l, m ≠ val_iff_lem_8 q l :=
  ⟨m.2 + 1, fun e => Nat.succ_ne_self m.2 (congrArg Prod.snd e).symm⟩

theorem convex_measure_exists_lem_452 {Y : Type*} {St : ℕ → Y → Prop} {CoreArithmeticNs3170 : Y → Prop} {N : Y → ℝ}
    {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → CoreArithmeticNs3170 y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ CoreArithmeticNs3170 y := by
  by_contra hno
  push Not at hno
  have key : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i
    induction i with
    | zero => intro _; obtain ⟨y, hy, hy'⟩ := start; exact ⟨y, hy, by simpa using hy'⟩
    | succ i ih =>
      intro hi
      obtain ⟨y, hy, hy'⟩ := ih (Nat.le_of_succ_le hi)
      rcases step i hi y hy (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
        with hg | ⟨y', hy₂, h_ne_zero_hyp_1500⟩
      · exact absurd hg (hno i hi y hy)
      · exact ⟨y', hy₂, by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := key M le_rfl
  linarith [hN y]

end PlacedTensorLiouville.MatrixLinearNs370.Chain2
