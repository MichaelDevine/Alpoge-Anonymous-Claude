module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure110
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart6
public import Proofs.ConvexMeasure.WittSubspaceNs8CardLtPred16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs3306

open AnalyticZeroFree.WittSubspaceNs8 AnalyticZeroFree.ConvexMeasureNs2196
open scoped NNReal

section
variable {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA artinGaloisDef_970 : ℕ → ℕ}


theorem core_arithmetic_le_lem_6806 (hm : 12 ≤ m) : 0 < logDef_4 (convexMeasureDef_534 m) := by
  unfold logDef_4
  have h1 : (12 : ℝ) ≤ convexMeasureDef_900 (convexMeasureDef_534 m) := by
    have : 12 ≤ convexMeasureDef_900 (convexMeasureDef_534 m) := by unfold convexMeasureDef_900 convexMeasureDef_534; omega
    exact_mod_cast this
  have := Real.log_pos (by linarith : (1 : ℝ) < convexMeasureDef_900 (convexMeasureDef_534 m))
  linarith

theorem core_arithmetic_le_lem_1780 (hm : 12 ≤ m) : 2 ≤ convexMeasureDef_534 m := by
  unfold convexMeasureDef_534; omega

theorem core_arithmetic_le_lem_4182 (hm : 12 ≤ m) : convexMeasureDef_900 (convexMeasureDef_534 m) ≤ m := by
  unfold convexMeasureDef_900 convexMeasureDef_534; omega

theorem core_arithmetic_le_lem_680 (hm : 12 ≤ m) (A a : ℕ) : 0 ≤ IsAbsSumLePred4 (convexMeasureDef_534 m) A a := by
  unfold IsAbsSumLePred4
  have : 0 ≤ logDef_4 (convexMeasureDef_534 m) := (core_arithmetic_le_lem_6806 hm).le
  positivity

theorem core_arithmetic_le_lem_5728 (hm : 12 ≤ m) (A a : ℕ) :
    IsAbsSumLePred4 (convexMeasureDef_534 m) A a ≤ IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1) := by
  unfold IsAbsSumLePred4
  have : 0 ≤ logDef_4 (convexMeasureDef_534 m) := (core_arithmetic_le_lem_6806 hm).le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ this
  exact_mod_cast Nat.le_succ a

theorem core_arithmetic_exists_of_exp_lem {μ : ℝ} {n : ℕ} (h0 : g.β < μ) (hn : μ ≤ g.β * Real.exp (n * g.η)) :
    ∃ i < n, μ ∈ g.absDef_114 i := by
  classical
  have hex : ∃ j : ℕ, μ ≤ g.β * Real.exp (j * g.η) := ⟨n, hn⟩
  have hj : μ ≤ g.β * Real.exp ((Nat.find hex : ℕ) * g.η) := Nat.find_spec hex
  have hjn : Nat.find hex ≤ n := Nat.find_min' hex hn
  have artin_galois_exists_of_submodule_matrix_lem : ∀ i, i < Nat.find hex → ¬ μ ≤ g.β * Real.exp (i * g.η) := fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = j at hj hjn artin_galois_exists_of_submodule_matrix_lem
  cases j with
  | zero =>
    simp at hj
    linarith
  | succ i =>
    refine ⟨i, by omega, lt_of_not_ge (artin_galois_exists_of_submodule_matrix_lem i (Nat.lt_succ_self i)), ?_⟩
    have e : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [e] at hj
    exact hj

theorem core_arithmetic_eq_zero_lem_328 (A b : ℕ) : absDef_2 A b 0 = 0 := by
  unfold absDef_2
  rw [mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _)), min_eq_right zero_le_one]

theorem core_arithmetic_eq_zero_lem_930 (γ : ℝ → ℝ≥0) (d : ℕ) (μ : ℝ) :
    convexMeasureDef_644 γ d μ = if d = 0 then γ μ else 0 := by
  unfold convexMeasureDef_644
  split_ifs <;> rfl

theorem core_arithmetic_eq_zero_lem_298 {B A a : ℕ} (hA : 0 < A) (h_step_hyp_61992 : 0 < logDef_4 B) {x : ℝ}
    (hx : x ≤ IsAbsSumLePred4 B A a) : absDef_2 A a (x / logDef_4 B) = 0 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold IsAbsSumLePred4 at hx
  have h1 := (le_div_iff₀ hA').mp hx
  have h2 : (A : ℝ) * (x / logDef_4 B) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ h_step_hyp_61992]
    linarith
  unfold absDef_2
  rw [max_eq_right (by linarith), min_eq_right zero_le_one]

theorem core_arithmetic_eq_lem_10398 {B A a : ℕ} (hA : 0 < A) (h_step_hyp_61992 : 0 < logDef_4 B) {x : ℝ}
    (hx : IsAbsSumLePred4 B A (a + 1) ≤ x) : absDef_2 A a (x / logDef_4 B) = 1 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold IsAbsSumLePred4 at hx
  push_cast at hx
  have h1 := (div_le_iff₀ hA').mp hx
  have h2 : (a : ℝ) + 1 ≤ (A : ℝ) * (x / logDef_4 B) := by
    rw [mul_div_assoc', le_div_iff₀ h_step_hyp_61992]
    linarith
  unfold absDef_2
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem core_arithmetic_iff_lem_678 {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (hd : 1 ≤ d) : d < IsCardLtPred16 B c y ↔ c < logSumDef_6 B y d := by
  constructor
  · intro h'
    exact convex_measure_lt_lem_310 hd (lt_of_lt_of_le h' (le_max_right _ _))
  · intro h'
    have := convex_measure_lt_lem_210 hB hc hy h'
    unfold artinGaloisDef_40 at this
    omega

theorem core_arithmetic_iff_lem_44 {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    d < artinGaloisDef_40 B c y ↔ d < IsCardLtPred16 B c y := by
  unfold artinGaloisDef_40
  omega

theorem exp_le_lem_524 {i : ℕ} {μ : ℝ} (hμ : μ ≤ g.β) : μ ∉ g.absDef_114 i := by
  intro hm
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) :=
    le_mul_of_one_le_right g.val_fld_5168.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i) g.val_fld_6058.le))
  linarith [hm.1]

theorem core_arithmetic_prop_of_exp_lem_6 {n i : ℕ} {μ : ℝ} (hi : i < n) (hμ : g.β * Real.exp (n * g.η) < μ) :
    μ ∉ g.absDef_114 i := by
  intro hm
  have core_arithmetic_prop_lem_2620 : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  have h1 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (n * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right core_arithmetic_prop_lem_2620 g.val_fld_6058.le))
      g.val_fld_5168.le
  linarith [hm.2]

theorem core_arithmetic_lt_lem_30 (t : TowerConstants g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.absDef_114 i₀)
    (hi : i₀ < n) : t.IsSumLtPred4 n d μ = if d < t.card_le_lem_910 i₀ then 1 else 0 := by
  unfold TowerConstants.IsSumLtPred4
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (convex_measure_lt_lem_194 h' hmem)) _
    · rfl

theorem core_arithmetic_eq_zero_lem_188 (t : TowerConstants g L) {n d : ℕ} {μ : ℝ} (h' : ∀ i < n, μ ∉ g.absDef_114 i) :
    t.IsSumLtPred4 n d μ = 0 := by
  unfold TowerConstants.IsSumLtPred4
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem core_arithmetic_le_lem_918 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) {α : ℕ} (hα : α < 2 ^ h) {i : ℕ} (hi : L ≤ i) :
    artinGaloisDef_970 α ≤ i + L := by
  by_contra hc
  push Not at hc
  have hr := hT.submodule_exists_lem_2 α hα
  have h_deriv_hyp_20 := hT.sqrt_lt_lem_10
  have hβ := g.val_fld_5168
  have h1 : Real.exp (L * g.η) ≤ Real.exp (i * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) g.val_fld_6058.le)
  have h2 : Real.exp ((i + L : ℕ) * g.η) ≤ Real.exp (artinGaloisDef_970 α * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le) g.val_fld_6058.le)
  rw [show ((i + L : ℕ) : ℝ) * g.η = i * g.η + L * g.η by push_cast; ring, Real.exp_add] at h2
  have core_arithmetic_eq_lem_15176 := hR.prop_fld_940
  unfold CoreArithmeticNs2422.expDef_32 CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32 at core_arithmetic_eq_lem_15176
  have htop := hT.top_eq α hα
  have hA1 : g.β * (Real.exp (L * g.η) * Real.exp (L * g.η)) ≤
      g.β * (Real.exp (i * g.η) * Real.exp (L * g.η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hβ.le
  have hA2 := mul_le_mul_of_nonneg_left h2 hβ.le
  have hpos : 0 < (m : ℝ) ^ 2 * wd := by
    have : (0 : ℝ) < m := by have := hT.m_ge; exact_mod_cast (by omega : 0 < m)
    positivity
  have val_fld_2980 : r α * ((m : ℝ) ^ 2 * wd) ≤ 2 * ((m : ℝ) ^ 2 * wd) := mul_le_mul_of_nonneg_right hr.2 hpos.le
  nlinarith

theorem core_arithmetic_eq_zero_of_exp_lem_4 (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) {α : ℕ}
    (hα : α < 2 ^ h) {μ : ℝ} (hμ : g.β * Real.exp (iA α * g.η) < μ) (d : ℕ) :
    logSumDef_16 m k wd (r α) μ d = 0 := by
  have hr := hT.submodule_exists_lem_2 α hα
  have h_deriv_hyp_20 := hT.sqrt_lt_lem_10
  have hr0 : 0 < r α := by linarith [hr.1]
  have hW : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ m := by exact_mod_cast core_arithmetic_le_lem_4182 hT.m_ge
  have mvpoly_poly_supp_mem_lem_114 : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) / 3 ≤ μ / (r α * wd) := by
    rw [le_div_iff₀ (mul_pos hr0 h_deriv_hyp_20)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 h_deriv_hyp_20.le
    have e2 := hT.abs_le_lem_1646 α hα
    calc (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) e1 (by positivity) (by positivity)
      _ = 2 * (m * wd) / 3 := by ring
      _ ≤ μ := by linarith
  apply le_antisymm _ (convex_measure_le_lem_3060 _ _ _ _ _ _)
  exact (convex_measure_le_lem_398 m k h_deriv_hyp_20 hr0 μ d).trans (convex_measure_eq_zero_lem_362 mvpoly_poly_supp_mem_lem_114 d).le

theorem core_arithmetic_eq_lem_6814 (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (hi : i < L) (htop : artinGaloisDef_970 α ≤ i + L) :
    (convexMeasureDef_330 hT α a hα).card_le_lem_910 i = convexMeasureDef_130 m (2 ^ h) k a := by
  show primeDef_182 g L m (2 ^ h) k wd (r α) (artinGaloisDef_970 α) a i - primeDef_182 g L m (2 ^ h) k wd (r α) (artinGaloisDef_970 α) a (i + L) = _
  unfold primeDef_182
  rw [if_pos hi, if_neg (show ¬ (i + L < L) by omega), if_neg (show ¬ (i + L < artinGaloisDef_970 α) by omega), Nat.sub_zero]

theorem exp_eq_lem_42 (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (h_eq_hyp_4546 : L ≤ i) (hi : i < artinGaloisDef_970 α) (htop : artinGaloisDef_970 α ≤ i + L) :
    (convexMeasureDef_330 hT α a hα).card_le_lem_910 i =
      artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) (a + 1)) (g.β * Real.exp (i * g.η) / (r α * wd)) := by
  show primeDef_182 g L m (2 ^ h) k wd (r α) (artinGaloisDef_970 α) a i - primeDef_182 g L m (2 ^ h) k wd (r α) (artinGaloisDef_970 α) a (i + L) = _
  unfold primeDef_182
  rw [if_neg (show ¬ (i < L) by omega), if_pos hi, if_neg (show ¬ (i + L < L) by omega),
    if_neg (show ¬ (i + L < artinGaloisDef_970 α) by omega), Nat.sub_zero]

end

end AnalyticZeroFree.CoreArithmeticNs3306
