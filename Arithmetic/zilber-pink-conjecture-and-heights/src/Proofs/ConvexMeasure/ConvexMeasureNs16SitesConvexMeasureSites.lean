module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart32
import Proofs.CoreArithmetic.CoreArithmeticNs3364PrimeProdLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.ConvexMeasureNs16
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

class ConvexMeasureSitesNs where
  m : ℕ
  al : ℕ
  be : ℕ
  prop_fld_1692 : m + 4 ≤ al
  prop_fld_234 : 530 ≤ be
def ConvexMeasureSitesNs.T [K : ConvexMeasureSitesNs] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def ConvexMeasureSitesNs.ConvexMeasureSitesNs2 [K : ConvexMeasureSitesNs] (s : Sc) : Prop := ConvexMeasureSitesNs.T ≤ s.t ∧ s.t ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J
def val_eq_lem_8 [ConvexMeasureSitesNs] : Filter Sc := 𝓟 {s | ConvexMeasureSitesNs.ConvexMeasureSitesNs2 s}
class AbelianHeightsNs314 [K : ConvexMeasureSitesNs] (x : ℝ) : Prop where
  le : x ≤ K.m

variable [K : ConvexMeasureSitesNs]

theorem convex_measure_le_lem_1798 {p : Sc → Prop} : (∀ᶠ s in val_eq_lem_8, p s) ↔ ∀ s : Sc, ConvexMeasureSitesNs.ConvexMeasureSitesNs2 s → p s := eventually_principal
theorem convex_measure_le_lem_1730 : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem convex_measure_le_lem_2968 {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ ConvexMeasureSitesNs.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ convex_measure_le_lem_1730 (by norm_num)) (by norm_num))
theorem convex_measure_le_lem_308 {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ ConvexMeasureSitesNs.T := convex_measure_le_lem_2968 (by linarith [convex_measure_le_lem_1730 (K := K)])

theorem convex_measure_le_lem_54 {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.prop_fld_1692 K.prop_fld_234

section Sites
variable (x : ℝ) [hx : AbelianHeightsNs314 x]
theorem convex_measure_le_lem_1296 : x ≤ ConvexMeasureSitesNs.T := convex_measure_le_lem_2968 (by linarith [hx.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_1788 : 2 * x ≤ ConvexMeasureSitesNs.T := convex_measure_le_lem_2968 (by linarith [hx.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_964 : 4 * x ≤ ConvexMeasureSitesNs.T := convex_measure_le_lem_2968 (by linarith [hx.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_1590 : 8 * x ≤ ConvexMeasureSitesNs.T := convex_measure_le_lem_2968 (by linarith [hx.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_1014 : 6 + 6 * x ≤ ConvexMeasureSitesNs.T := convex_measure_le_lem_2968 (by linarith [hx.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_1498 : 3 * x + 1 ≤ ConvexMeasureSitesNs.T := convex_measure_le_lem_2968 (by linarith [hx.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_3184 : 2 * x + 2 ≤ ConvexMeasureSitesNs.T := convex_measure_le_lem_2968 (by linarith [hx.le, convex_measure_le_lem_1730 (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : AbelianHeightsNs314 (n : ℝ)]
theorem convex_measure_le_lem_4334 : (n : ℝ) + 1 ≤ ConvexMeasureSitesNs.T := convex_measure_le_lem_2968 (by linarith [hn.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_1998 : 1600 * ((n : ℝ) + 1) ≤ ConvexMeasureSitesNs.T := convex_measure_le_lem_2968 (by linarith [hn.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_2282 : (928 * √(n : ℝ)) ^ 2 ≤ ConvexMeasureSitesNs.T := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  exact convex_measure_le_lem_2968 (by linarith [hn.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_3392 : 2 * √((n : ℝ) + 1) ≤ ConvexMeasureSitesNs.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact convex_measure_le_lem_2968 (by linarith [hn.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_1254 : 768 * √(n : ℝ) ≤ ConvexMeasureSitesNs.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √(n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact convex_measure_le_lem_2968 (by linarith [hn.le, convex_measure_le_lem_1730 (K := K)])
theorem convex_measure_le_lem_314 (x : ℝ) [hx : AbelianHeightsNs314 x] : 4 * n * x ≤ ConvexMeasureSitesNs.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : (n : ℝ) * x ≤ K.m * K.m := (mul_le_mul_of_nonneg_left hx.le h0).trans (mul_le_mul_of_nonneg_right hn.le hm)
  unfold ConvexMeasureSitesNs.T
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]
variable (C₀ : ℕ) [hC : AbelianHeightsNs314 (C₀ : ℝ)]
theorem convex_measure_le_lem_4204 {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ ConvexMeasureSitesNs.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ ConvexMeasureSitesNs.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem convex_measure_le_lem_1032 {m : ℕ} (hm : m ≤ 2 * n + 51) : 400 * (((m : ℝ) + 1) * ((n + 4) * C₀ + 21)) ≤ ConvexMeasureSitesNs.T := by
  have : (m : ℝ) ≤ 2 * n + 51 := by exact_mod_cast hm
  rw [← mul_assoc]
  exact convex_measure_le_lem_4204 n C₀ (by linarith) (by positivity) (by linarith)
theorem convex_measure_le_lem_2918 {k : ℕ} (hm : k ≤ 2 * n + 51) : 100 * ((k : ℝ) * ((n + 4) * C₀ + 21) + 2) ≤ ConvexMeasureSitesNs.T := by
  refine le_trans ?_ (convex_measure_le_lem_1032 n C₀ hm)
  have h₁ : (0 : ℝ) ≤ ((n : ℝ) + 4) * C₀ := by positivity
  have h₂ : (0 : ℝ) ≤ (k : ℝ) * ((n + 4) * C₀ + 21) := by positivity
  nlinarith
theorem convex_measure_le_lem_2984 : (n : ℝ) * (C₀ + 1) ≤ ConvexMeasureSitesNs.T :=
  convex_measure_le_lem_4204 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem convex_measure_le_lem_3858 : ((n : ℝ) + 4) * C₀ + 21 ≤ ConvexMeasureSitesNs.T :=
  (one_mul _).symm.trans_le (convex_measure_le_lem_4204 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
theorem convex_measure_le_lem_866 : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ ConvexMeasureSitesNs.T :=
  convex_measure_le_lem_4204 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem convex_measure_le_lem_126 : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ ConvexMeasureSitesNs.T :=
  convex_measure_le_lem_4204 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat

theorem ConvexMeasureSitesNs.ConvexMeasureSitesNs2.convex_measure_le_lem_1586 {s : Sc} (h : ConvexMeasureSitesNs.ConvexMeasureSitesNs2 s) {a : ℕ} (ha : a ≤ K.al) : s.t ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((convex_measure_le_lem_308 (by norm_num)).trans h.1) ha).trans h.2.1
theorem ConvexMeasureSitesNs.ConvexMeasureSitesNs2.convex_measure_eventually_lem_4 {s : Sc} (h : ConvexMeasureSitesNs.ConvexMeasureSitesNs2 s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.convex_measure_le_lem_1586 (Nat.zero_le _)) ha).trans h.2.2
theorem convex_measure_eventually_lem_34 : ∀ᶠ s : Sc in val_eq_lem_8, ConvexMeasureSitesNs.ConvexMeasureSitesNs2 s := convex_measure_le_lem_1798.2 fun _ h => h
theorem convex_measure_eventually_lem_10 (c : ℝ) (hc : c ≤ ConvexMeasureSitesNs.T) : ∀ᶠ s : Sc in val_eq_lem_8, c ≤ s.t := convex_measure_eventually_lem_34.mono fun _ h => hc.trans h.1
theorem convex_measure_le_lem_3816 (c : ℝ) (a : ℕ) (hT : c ≤ ConvexMeasureSitesNs.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in val_eq_lem_8, c * s.t ^ a ≤ s.lam := by
  filter_upwards [convex_measure_eventually_lem_10 c hT, convex_measure_eventually_lem_10 0 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)), convex_measure_eventually_lem_34] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.convex_measure_le_lem_1586 ha
theorem convex_measure_eventually_lem_46 (c : ℝ) (hT : c ≤ ConvexMeasureSitesNs.T) : ∀ᶠ s : Sc in val_eq_lem_8, c ≤ s.lam := by simpa using convex_measure_le_lem_3816 c 0 hT (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega))
theorem convex_measure_le_lem_3066 (c : ℝ) (a : ℕ) (hT : c ≤ ConvexMeasureSitesNs.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in val_eq_lem_8, c * s.lam ^ a ≤ s.J := by
  filter_upwards [convex_measure_eventually_lem_46 c hT, convex_measure_eventually_lem_46 0 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)), convex_measure_eventually_lem_34] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.convex_measure_eventually_lem_4 ha
theorem convex_measure_eventually_lem_42 (c : ℝ) (hT : c ≤ ConvexMeasureSitesNs.T) : ∀ᶠ s : Sc in val_eq_lem_8, c ≤ s.J := by simpa using convex_measure_le_lem_3066 c 0 hT (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega))
theorem convex_measure_le_lem_2518 : ∀ᶠ s : Sc in val_eq_lem_8, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [convex_measure_eventually_lem_10 2 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)), convex_measure_eventually_lem_34] with s h2 h
  exact ⟨h2, by simpa using h.convex_measure_le_lem_1586 (a := 1) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega)), by simpa using h.convex_measure_eventually_lem_4 (a := 1) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega))⟩
theorem convex_measure_le_lem_2852 (n : ℕ) [hn : AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in val_eq_lem_8, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [convex_measure_le_lem_2518, convex_measure_eventually_lem_34] with s ⟨h2, _, matrix_eq_zero_lem_168⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.convex_measure_le_lem_1586 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega))).trans matrix_eq_zero_lem_168)
omit K in
private theorem convex_measure_le_lem_536 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem convex_measure_eventually_lem_116 (c : ℝ) (b a : ℕ) (hT : c ≤ ConvexMeasureSitesNs.T) : ∀ᶠ s : Sc in val_eq_lem_8, c * s.t ^ b * s.coreArithmeticDef_1504 (a + b + 1) ≤ s.coreArithmeticDef_1504 a := by
  filter_upwards [convex_measure_eventually_lem_10 c hT, convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s hc h1
  exact convex_measure_le_lem_536 (one_pos.trans_le h1) hc b a
theorem convex_measure_eventually_lem_106 (c : ℝ) (b a : ℕ) (hT : c ≤ ConvexMeasureSitesNs.T) : ∀ᶠ s : Sc in val_eq_lem_8, c * s.lam ^ b * s.convexMeasureDef_126 (a + b + 1) ≤ s.convexMeasureDef_126 a := by
  filter_upwards [convex_measure_eventually_lem_46 c hT, convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s hc h1
  exact convex_measure_le_lem_536 (one_pos.trans_le h1) hc b a
theorem convex_measure_le_lem_2824 (c : ℝ) (a : ℕ) (hT : c ≤ ConvexMeasureSitesNs.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in val_eq_lem_8, c * s.convexMeasureDef_126 1 ≤ s.coreArithmeticDef_1504 a := by
  filter_upwards [convex_measure_le_lem_3816 c a hT ha, convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)), convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s hc ht hl
  have core_arithmetic_prop_lem_2528 : 0 < s.t ^ a := by positivity
  rw [Sc.convexMeasureDef_126, Sc.coreArithmeticDef_1504, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) core_arithmetic_prop_lem_2528, one_mul]
  exact hc
theorem convex_measure_eventually_lem_138 (a : ℕ) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in val_eq_lem_8, 1 ≤ s.coreArithmeticDef_1504 a * s.lam := by
  filter_upwards [convex_measure_le_lem_3816 1 a (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)) ha, convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s hc ht
  rw [Sc.coreArithmeticDef_1504, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem convex_measure_lt_lem_288 : ∀ᶠ s : Sc in val_eq_lem_8, (∀ a, 0 < s.coreArithmeticDef_1504 a) ∧ Antitone s.coreArithmeticDef_1504 ∧ (∀ a, 0 < s.convexMeasureDef_126 a) ∧ Antitone s.convexMeasureDef_126 := by
  filter_upwards [convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)), convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold Sc.coreArithmeticDef_1504; positivity, fun a b hab => ?_, fun a => by unfold Sc.convexMeasureDef_126; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem convex_measure_le_lem_2348 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in val_eq_lem_8, 20 * s.t ≤ s.CoreArithmeticNs2686 n C₀ ∧
    s.CoreArithmeticNs2686 n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.ArtinGaloisStruct12 n C₀ := by
  filter_upwards [convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)), convex_measure_le_lem_2852 n, convex_measure_eventually_lem_10 0 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have matrix_eq_zero_lem_168 : 0 < s.J := by linarith
  have h_le_hyp_5780 : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : s.J ^ N ≤ s.ArtinGaloisStruct12 n C₀ := Nat.le_ceil _
  have mvpoly_poly_ideal_exists_lem_42 : (s.ArtinGaloisStruct12 n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.ArtinGaloisStruct12 n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ polynomial_rings_le_of_mvpoly_poly_lem_152⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.CoreArithmeticNs2686 n C₀ := Real.log_le_log (by positivity) polynomial_rings_le_of_mvpoly_poly_lem_152
  · calc s.CoreArithmeticNs2686 n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) mvpoly_poly_ideal_exists_lem_42
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem convex_measure_le_lem_436 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, s.J ^ 9 ≤ IsPrimeCardLePred C₀ s.J := by
  filter_upwards [convex_measure_eventually_lem_42 (361 ^ 2) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s matrix_eq_zero_lem_168
  have h1 : 1 ≤ s.J := le_trans (by norm_num) matrix_eq_zero_lem_168
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : CoreArithmeticNs3364.IsPrimeProdLePred m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast polynomial_rings_eq_lem_774)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast norm_le_lem_540
    linarith
  have h_le_hyp_1552 : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (CoreArithmeticNs3364.card_le_lem_146 matrix_eq_zero_lem_168 h_le_hyp_1552).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem convex_measure_lt_lem_312 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, 0 < IsPrimeCardLePred C₀ s.J := by
  filter_upwards [convex_measure_le_lem_436 h, convex_measure_eventually_lem_42 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end Arithmetic2.ConvexMeasureNs16
