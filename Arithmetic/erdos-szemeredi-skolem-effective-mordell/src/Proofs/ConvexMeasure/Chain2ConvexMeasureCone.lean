module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff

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
  filter_upwards [convex_measure_eventually_lem_10 100, convex_measure_le_lem_3816 100 2, convex_measure_le_lem_2518] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩

namespace ConvexMeasureConeNs24
variable {s : Sc} (h : ConvexMeasureConeNs24 s)
include h
theorem convex_measure_le_lem_750 : 0 < s.t := by linarith [h.t]
theorem convex_measure_le_lem_3398 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.convex_measure_le_lem_3398]
theorem matrix_linear_le_lem_14 : 1 ≤ s.lam := by linarith [h.matrix_linear_mem_of_mvpoly_poly_lem_134]
theorem tendsto_eventually_lem_46 : 0 < s.lam := by linarith [h.matrix_linear_mem_of_mvpoly_poly_lem_134]
theorem convex_measure_lt_lem_126 (a : ℕ) : 0 < s.coreArithmeticDef_1504 a := pow_pos (inv_pos.2 h.convex_measure_le_lem_750) a
theorem convex_measure_le_lem_2670 (c : ℕ) : 0 < s.convexMeasureDef_126 c := pow_pos (inv_pos.2 h.tendsto_eventually_lem_46) c
theorem convex_measure_le_lem_3740 {a b : ℕ} (hab : a ≤ b) : s.coreArithmeticDef_1504 b ≤ s.coreArithmeticDef_1504 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.convex_measure_le_lem_750).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem convex_measure_le_lem_3056 {a b : ℕ} (hab : a ≤ b) : s.convexMeasureDef_126 b ≤ s.convexMeasureDef_126 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.tendsto_eventually_lem_46).le (inv_le_one_of_one_le₀ h.matrix_linear_le_lem_14) hab
theorem convex_measure_le_lem_3678 (c : ℕ) : s.convexMeasureDef_126 c ≤ 1 := h.convex_measure_le_lem_3056 (Nat.zero_le c)
theorem convex_measure_eq_lem_3304 : s.lam * s.convexMeasureDef_126 1 = 1 := by rw [Sc.convexMeasureDef_126, pow_one, mul_inv_cancel₀ h.tendsto_eventually_lem_46.ne']
theorem convex_measure_le_lem_1402 (r a : ℕ) : s.t ^ r * s.coreArithmeticDef_1504 (a + r) = s.coreArithmeticDef_1504 a := by
  rw [Sc.coreArithmeticDef_1504, Sc.coreArithmeticDef_1504, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.convex_measure_le_lem_750.ne', one_pow, mul_one]
theorem convex_measure_le_lem_452 (a : ℕ) : 100 * s.coreArithmeticDef_1504 (a + 1) ≤ s.coreArithmeticDef_1504 a := by
  rw [← h.convex_measure_le_lem_1402 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.convex_measure_lt_lem_126 _).le
theorem convex_measure_le_lem_2836 {a b : ℕ} (hab : a < b) : 100 * s.coreArithmeticDef_1504 b ≤ s.coreArithmeticDef_1504 a :=
  le_trans (mul_le_mul_of_nonneg_left (h.convex_measure_le_lem_3740 hab) (by norm_num)) (h.convex_measure_le_lem_452 a)
theorem convex_measure_le_lem_4186 {a : ℕ} (ha : 0 < a) : 100 * s.coreArithmeticDef_1504 a ≤ 1 := h.convex_measure_le_lem_2836 ha
theorem artin_galois_le_of_nat_deg_lem {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.matrix_linear_le_lem_14 hab
theorem convex_measure_le_lem_766 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.matrix_linear_mem_of_mvpoly_poly_lem_134 (pow_pos h.tendsto_eventually_lem_46 a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.artin_galois_le_of_nat_deg_lem hab
theorem convex_measure_le_lem_26 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.matrix_linear_le_lem_14
theorem convex_measure_le_lem_3190 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.convex_measure_le_lem_766 ha, h.convex_measure_le_lem_766 hb, h.convex_measure_le_lem_26 m]
theorem convex_measure_le_lem_4136 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.tendsto_eventually_lem_46]
theorem convex_measure_le_lem_2644 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.matrix_linear_le_lem_14.trans h.J) three_ne_zero
theorem log_eventually_lem_26 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.matrix_linear_le_lem_14]
end ConvexMeasureConeNs24

theorem log_le_lem_1560 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ k ≤ m,
    400 * Real.log (s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [convex_measure_le_lem_2348 n h, convex_measure_eventually_lem_10 (400 * ((m + 1) * ((n + 4) * C₀ + 21))), convex_measure_eventually_lem_10 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := by
    have := Real.log_le_self (x := s.ArtinGaloisStruct12 n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.CoreArithmeticNs2686 at this
    linarith
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ ^ (m + 1) :=
    calc ((s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ * s.ArtinGaloisStruct12 n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.ArtinGaloisStruct12 n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.CoreArithmeticNs2686 n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.CoreArithmeticNs2686
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem convex_measure_le_lem_814 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, 1 ≤ s.ArtinGaloisStruct12 n C₀ := by
  filter_upwards [convex_measure_le_lem_2348 n h, convex_measure_eventually_lem_10 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.CoreArithmeticNs2686, h0, Nat.cast_zero, Real.log_zero] at this
  linarith

theorem convex_measure_eq_lem_6072 {C₀ : ℕ} {J ε : ℝ} {α : PolynomialRingsNs922 C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : ConvexMeasureNs2124 ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, ConvexMeasureNs2124 ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩

theorem convex_measure_eq_lem_2088 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : MatrixLinearNs1134 (artinGaloisDef_50 q l) :=
  (convex_measure_eq_lem_5760 hq (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (convex_measure_eq_lem_4216 (Equiv.funUnique Unit _))
theorem abs_zmod_le_lem_4 {q : ℕ} {X : towerBound → ZMod q} (h : Loc X) : Loc (core_arithmetic_iff_lem_206 X) := h.comp fun x => (x.val : ℤ)
theorem abs_zmod_le_lem_14 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) (ω : towerBound) : |(core_arithmetic_iff_lem_206 X ω : ℝ)| ≤ q := by
  rw [core_arithmetic_iff_lem_206, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem zmod_eq_lem_600 {q : ℕ} [NeZero q] {X : towerBound → ZMod q} {V : towerBound → ℤ} (hX : MatrixLinearNs1134 X) (hi : Indep X V) : MatrixLinearNs1134 (mvpolyPolyDef_12 X V) :=
  (Indep.wittSubspaceDef_454 hX hi fun v => Equiv.addRight (v : ZMod q)).1
theorem core_arithmetic_eq_lem_12090 {Γ : Type} (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem convex_measure_eq_lem_930 {Γ : Type} (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem convex_measure_exists_lem_464 (q : ℕ) (m : CombinatoricsGraphNs16) : ∃ l, m ≠ val_iff_lem_8 q l :=
  (convex_measure_exists_lem_64 q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)

theorem convex_measure_exists_lem_452 {Y : Type*} {St : ℕ → Y → Prop} {CoreArithmeticNs3170 : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → CoreArithmeticNs3170 y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ CoreArithmeticNs3170 y := by
  by_contra none
  have h_eq_hyp_5032 : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, h_log_hyp_246⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := h_eq_hyp_5032 M le_rfl
  linarith [hN y]

end PlacedTensorLiouville.MatrixLinearNs370.Chain2
