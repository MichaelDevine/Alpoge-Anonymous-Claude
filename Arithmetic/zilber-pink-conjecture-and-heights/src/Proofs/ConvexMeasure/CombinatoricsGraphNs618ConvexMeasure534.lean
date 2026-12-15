module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Exp32
public import Proofs.ConvexMeasure.WittSubspaceNs8AbsSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open AnalyticZeroFree.WittSubspaceNs8

def convexMeasureDef_534 (m : ℕ) : ℕ := m / 4 - 1

def convexMeasureDef_130 (m A k a : ℕ) : ℕ := artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) A a) (1 / (2 * k))

def primeDef_182 (g : CoreArithmeticNs2422) (L m A k : ℕ) (wd r : ℝ) (artinGaloisDef_970 a i : ℕ) : ℕ :=
  if i < L then convexMeasureDef_130 m A k a
  else if i < artinGaloisDef_970 then
    artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) (g.β * Real.exp (i * g.η) / (r * wd))
  else 0

def convexMeasureDef_184 (m A : ℕ) (wd r : ℝ) (a : ℕ) (μ : ℝ) : ℝ :=
  depth (convexMeasureDef_900 (convexMeasureDef_534 m)) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) (μ / (r * wd)) / (μ / (r * wd))

structure ExpStruct32 (g : CoreArithmeticNs2422) (L m A k : ℕ) (wd : ℝ) (r : ℕ → ℝ) (iA artinGaloisDef_970 : ℕ → ℕ) : Prop where
  m_ge : 12 ≤ m
  combinatorics_graph_lt_lem_578 : 1 ≤ A
  prop_fld_2158 : m ≤ A
  core_arithmetic_lt_lem_774 : 1 ≤ L
  prop_fld_1126 : (m : ℝ) * g.η ≤ 1
  k_pos : 1 ≤ k
  sqrt_lt_lem_10 : 0 < wd
  submodule_exists_lem_2 : ∀ α < A, r α ∈ Set.Icc (3 / 4 : ℝ) 2
  tiles : ∀ α < A, L ≤ iA α ∧ iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K
  prop_fld_268 : ∀ α < A, 1 / (2 * (k : ℝ)) ≤ g.convexMeasureDef_266 L / (r α * wd)
  top_eq : ∀ α < A, r α * ((m : ℝ) ^ 2 * wd) = g.β * Real.exp (artinGaloisDef_970 α * g.η)
  abs_le_lem_1646 : ∀ α < A, 2 * (m * wd) / 3 ≤ g.β * Real.exp (iA α * g.η)

private lemma convex_measure_le_lem_2118 {m : ℕ} (hm : 12 ≤ m) : 2 ≤ convexMeasureDef_534 m := by
  unfold convexMeasureDef_534; omega

private lemma convex_measure_le_lem_4056 {m : ℕ} (hm : 12 ≤ m) : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ m := by
  have : convexMeasureDef_900 (convexMeasureDef_534 m) ≤ m := by unfold convexMeasureDef_900 convexMeasureDef_534; omega
  exact_mod_cast this

private lemma convex_measure_le_lem_1420 (B₁ : ℕ) : (1 : ℝ) ≤ convexMeasureDef_900 B₁ := by
  have : 1 ≤ convexMeasureDef_900 B₁ := by unfold convexMeasureDef_900; omega
  exact_mod_cast this

private lemma log_le_lem_780 (B₁ : ℕ) : 0 ≤ logDef_4 B₁ := by
  unfold logDef_4
  exact mul_nonneg (by norm_num) (Real.log_nonneg (convex_measure_le_lem_1420 B₁))

private lemma convex_measure_le_lem_3338 (B₁ A a : ℕ) : 0 ≤ IsAbsSumLePred4 B₁ A a := by
  unfold IsAbsSumLePred4
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_le_lem_780 B₁)) (Nat.cast_nonneg _)

private lemma convex_measure_le_lem_2922 (B₁ A : ℕ) {a b : ℕ} (hab : a ≤ b) :
    IsAbsSumLePred4 B₁ A a ≤ IsAbsSumLePred4 B₁ A b := by
  unfold IsAbsSumLePred4
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (log_le_lem_780 B₁)

private lemma convex_measure_le_lem_150 (B₁ : ℕ) {c c' : ℝ} (hc : c ≤ c') (μ : ℝ) :
    artinGaloisDef_40 B₁ c' μ ≤ artinGaloisDef_40 B₁ c μ := by
  unfold artinGaloisDef_40 IsCardLtPred16
  apply max_le_max (le_refl 1)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt hc hi.2⟩

private lemma exp_le_lem_648 (g : CoreArithmeticNs2422) {s t : ℝ} (hst : s ≤ t) :
    g.β * Real.exp (s * g.η) ≤ g.β * Real.exp (t * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst g.val_fld_6058.le)) g.val_fld_5168.le

private lemma exp_le_lem_120 (g : CoreArithmeticNs2422) (L : ℕ) : g.convexMeasureDef_266 L = g.β * Real.exp (L * g.η) := rfl

private lemma convex_measure_le_lem_3300 (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) y ≤ convexMeasureDef_130 m A k a := by
  unfold convexMeasureDef_130
  exact (convex_measure_le_lem_150 _ (convex_measure_le_lem_2922 _ _ (Nat.le_succ a)) y).trans
    (card_le_lem_1060 _ _ hy)

theorem ConvexMeasureNs754.convex_measure_prop_lem_774 {g : CoreArithmeticNs2422} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA artinGaloisDef_970 : ℕ → ℕ}
    (h : ExpStruct32 g L m A k wd r iA artinGaloisDef_970) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (primeDef_182 g L m A k wd (r α) (artinGaloisDef_970 α) a) := by
  have hr : 0 < r α * wd := mul_pos (by linarith [(h.submodule_exists_lem_2 α hα).1]) h.sqrt_lt_lem_10
  intro i j hij
  simp only [primeDef_182]
  by_cases hj : j < L
  · simp only [hj, lt_of_le_of_lt hij hj, ↓reduceIte, le_refl]
  · by_cases h_step_hyp_17044 : j < artinGaloisDef_970 α
    · simp only [hj, h_step_hyp_17044, ↓reduceIte]
      by_cases hi : i < L
      · simp only [hi, ↓reduceIte]
        apply convex_measure_le_lem_3300
        refine (h.prop_fld_268 α hα).trans (div_le_div_of_nonneg_right ?_ hr.le)
        rw [exp_le_lem_120]
        exact exp_le_lem_648 g (by exact_mod_cast (not_lt.mp hj))
      · simp only [hi, lt_of_le_of_lt hij h_step_hyp_17044, ↓reduceIte]
        exact card_le_lem_1060 _ _
          (div_le_div_of_nonneg_right (exp_le_lem_648 g (by exact_mod_cast hij)) hr.le)
    · simp only [hj, h_step_hyp_17044, ↓reduceIte]
      exact Nat.zero_le _

private lemma convex_measure_le_lem_3298 {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    depth (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) y / y ≤
        artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) y ∧
      (artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) y : ℝ) ≤
        depth (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) y / y + 6 := by
  have hB := convex_measure_le_lem_2118 hm
  have h1 := convex_measure_le_lem_1082 hB (convex_measure_le_lem_3338 (convexMeasureDef_534 m) A (a + 1)) hy
  have h2 := convex_measure_le_lem_354 hB (convex_measure_le_lem_3338 (convexMeasureDef_534 m) A (a + 1)) hy
  constructor
  · rw [div_le_iff₀ hy]
    linarith
  · rw [show depth (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) y / y + 6 =
        (depth (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) y + 6 * y) / y by
        rw [add_div, mul_div_assoc, div_self hy.ne', mul_one], le_div_iff₀ hy]
    linarith

def convexMeasureDef_330 {g : CoreArithmeticNs2422} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA artinGaloisDef_970 : ℕ → ℕ}
    (h : ExpStruct32 g L m A k wd r iA artinGaloisDef_970) (α a : ℕ) (hα : α < A) : TowerConstants g L where
  scheme_eq_lem_284 := primeDef_182 g L m A k wd (r α) (artinGaloisDef_970 α) a
  anti := ConvexMeasureNs754.convex_measure_prop_lem_774 h hα a
  flat := by
    intro i hi
    have := h.core_arithmetic_lt_lem_774
    unfold primeDef_182
    split_ifs <;> first | rfl | omega
  zero := by
    intro i hi
    have := h.tiles α hα
    unfold primeDef_182
    split_ifs <;> first | rfl | omega

variable {g : CoreArithmeticNs2422} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA artinGaloisDef_970 : ℕ → ℕ} (h : ExpStruct32 g L m A k wd r iA artinGaloisDef_970)
include h

private lemma convex_measure_eventually_lem_100 {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : g.convexMeasureDef_266 L ≤ μ) :
    0 < r α * wd ∧ 0 < μ ∧ 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
  have hr0 : 0 < r α := by linarith [(h.submodule_exists_lem_2 α hα).1]
  have hrw := mul_pos hr0 h.sqrt_lt_lem_10
  have hj : 0 < g.convexMeasureDef_266 L := by
    rw [exp_le_lem_120]
    exact mul_pos g.val_fld_5168 (Real.exp_pos _)
  exact ⟨hrw, hj.trans_le hμ, (h.prop_fld_268 α hα).trans (div_le_div_of_nonneg_right hμ hrw.le)⟩

theorem convex_measure_eq_lem_5272 {α : ℕ} (hα : α < A) (a : ℕ) : (convexMeasureDef_330 h α a hα).n = convexMeasureDef_130 m A k a := by
  have := h.core_arithmetic_lt_lem_774
  show primeDef_182 g L m A k wd (r α) (artinGaloisDef_970 α) a 0 = _
  unfold primeDef_182
  split_ifs <;> first | rfl | omega

theorem convex_measure_eq_lem_3254 {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < artinGaloisDef_970 α) :
    primeDef_182 g L m A k wd (r α) (artinGaloisDef_970 α) a i = 1 := by
  obtain ⟨h_eq_hyp_4546, -, -⟩ := h.tiles α hα
  have norm_le_lem_480 := (h.submodule_exists_lem_2 α hα).2
  have hr0 : 0 < r α := by linarith [(h.submodule_exists_lem_2 α hα).1]
  have h_deriv_hyp_20 := h.sqrt_lt_lem_10
  have hmw := convex_measure_le_lem_4056 h.m_ge
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (h.abs_le_lem_1646 α hα).trans (exp_le_lem_648 g (by exact_mod_cast hi : (iA α : ℝ) ≤ i))
  have h_le_hyp_14560 : ¬ i < L := by omega
  unfold primeDef_182
  simp only [h_le_hyp_14560, hi', ↓reduceIte]
  apply convex_measure_eq_lem_5164 (convex_measure_le_lem_3338 _ _ _)
  rw [le_div_iff₀ (mul_pos hr0 h_deriv_hyp_20)]
  nlinarith [mul_nonneg (sub_nonneg.2 hmw) (mul_nonneg hr0.le h_deriv_hyp_20.le),
    mul_nonneg (sub_nonneg.2 norm_le_lem_480) (mul_nonneg h_deriv_hyp_20.le (Nat.cast_nonneg (α := ℝ) m))]

theorem convex_measure_le_lem_328 (a : ℕ) (ha : a < A) : convexMeasureDef_130 m A k a ≤ 2 * m := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := h.k_pos; omega)
  have hμ : (0 : ℝ) < 1 / (2 * (k : ℝ)) := div_pos one_pos (by linarith)
  have hle := discr_log_abs_le_lem_54 (B₁ := convexMeasureDef_534 m) (convex_measure_le_lem_3338 (convexMeasureDef_534 m) A a) hμ
  have hmw := convex_measure_le_lem_4056 h.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h.m_ge
  have : (convexMeasureDef_130 m A k a : ℝ) ≤ 2 * m := by
    unfold convexMeasureDef_130
    linarith
  exact_mod_cast this

theorem measurable_mono_eq_lem (α a : ℕ) : Measurable (convexMeasureDef_184 m A wd (r α) a) := by
  have hmono : Monotone (depth (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1))) :=
    mono_abs_le_lem_18 (by linarith [convex_measure_le_lem_1420 (convexMeasureDef_534 m)]) (convex_measure_le_lem_3338 _ _ _)
  have matrixLinearDef_1242 : Measurable fun μ : ℝ => μ / (r α * wd) := measurable_id.div_const _
  exact (hmono.measurable.comp matrixLinearDef_1242).div matrixLinearDef_1242

theorem convex_measure_le_lem_2096 {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.convexMeasureDef_266 L ≤ μ) :
    0 ≤ convexMeasureDef_184 m A wd (r α) a μ ∧ convexMeasureDef_184 m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hrw, hμ0, -⟩ := convex_measure_eventually_lem_100 h hα hμ
  have norm_le_lem_480 := (h.submodule_exists_lem_2 α hα).2
  have h_deriv_hyp_20 := h.sqrt_lt_lem_10
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hmw := convex_measure_le_lem_4056 h.m_ge
  have h_eq_hyp_4018 := convex_measure_le_lem_1420 (convexMeasureDef_534 m)
  have core_arithmetic_exists_lem_828 : 0 ≤ depth (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1))
      (μ / (r α * wd)) := ENNReal.toReal_nonneg
  have h_le_hyp_7622 := log_le_lem_12 (m := (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ)) (c := IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1))
    (by linarith) hy
  have artin_galois_exists_of_submodule_matrix_lem := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ convexMeasureDef_900 (convexMeasureDef_534 m))
  have h_eventually_hyp_196 := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ convexMeasureDef_900 (convexMeasureDef_534 m))
  unfold convexMeasureDef_184
  generalize depth (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1))
    (μ / (r α * wd)) = D at core_arithmetic_exists_lem_828 h_le_hyp_7622 ⊢
  have h_le_hyp_11256 : D ≤ m / 8 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨div_nonneg core_arithmetic_exists_lem_828 hy.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_right hmw hy.le, mul_nonneg hm0 hy.le]
  · rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hμ0.le
    nlinarith [mul_le_mul h_le_hyp_11256 (mul_le_mul_of_nonneg_right norm_le_lem_480 h_deriv_hyp_20.le) hrw.le
      (by positivity : (0 : ℝ) ≤ m / 8), mul_nonneg hm0 h_deriv_hyp_20.le]

theorem convex_measure_le_lem_4036 {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.convexMeasureDef_266 L ≤ μ)
    (hμμ' : μ ≤ μ') : convexMeasureDef_184 m A wd (r α) a μ' ≤ convexMeasureDef_184 m A wd (r α) a μ + 10 := by
  obtain ⟨hrw, hμ0, -⟩ := convex_measure_eventually_lem_100 h hα hμ
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hy' : 0 < μ' / (r α * wd) := div_pos (hμ0.trans_le hμμ') hrw
  have h1 := (convex_measure_le_lem_3298 h.m_ge A a hy').1
  have h2 := (convex_measure_le_lem_3298 h.m_ge A a hy).2
  have h3 : (artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) (μ' / (r α * wd)) : ℝ) ≤
      artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) (μ / (r α * wd)) := by
    exact_mod_cast card_le_lem_1060 _ _ (div_le_div_of_nonneg_right hμμ' hrw.le)
  unfold convexMeasureDef_184
  linarith

theorem convex_measure_le_lem_2398 {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.convexMeasureDef_266 L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * convexMeasureDef_184 m A wd (r α) a μ ≤ μ' * convexMeasureDef_184 m A wd (r α) a μ' := by
  obtain ⟨hrw, hμ0, -⟩ := convex_measure_eventually_lem_100 h hα hμ
  have key : ∀ ν : ℝ, 0 < ν → ν * convexMeasureDef_184 m A wd (r α) a ν =
      r α * wd * depth (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) (ν / (r α * wd)) := by
    intro ν hν
    have := hν.ne'
    have := hrw.ne'
    unfold convexMeasureDef_184
    field_simp
  rw [key μ hμ0, key μ' (hμ0.trans_le hμμ')]
  exact mul_le_mul_of_nonneg_left (mono_abs_le_lem_18 (by linarith [convex_measure_le_lem_1420 (convexMeasureDef_534 m)])
    (convex_measure_le_lem_3338 _ _ _) (div_le_div_of_nonneg_right hμμ' hrw.le)) hrw.le

theorem convex_measure_le_lem_1286 {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.convexMeasureDef_266 L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    convexMeasureDef_184 m A wd (r α) a μ ≤ (convexMeasureDef_330 h α a hα).IsSumLePred6 μ := by
  classical
  obtain ⟨hrw, hμ0, h_eq_hyp_2502⟩ := convex_measure_eventually_lem_100 h hα hμ
  obtain ⟨-, h_mem_hyp_4128, hTK⟩ := h.tiles α hα
  have hL := h.core_arithmetic_lt_lem_774
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hF := (convex_measure_le_lem_3298 h.m_ge A a hy).1
  have htop : μ ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) := hμ'.trans_eq (h.top_eq α hα)
  have h_lt_hyp_1102 : g.β < μ := by
    have h_le_hyp_3356 : 0 < (L : ℝ) * g.η := mul_pos (by exact_mod_cast hL) g.val_fld_6058
    rw [exp_le_lem_120] at hμ
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L : ℝ) * g.η)) g.val_fld_5168.le,
      mul_pos g.val_fld_5168 h_le_hyp_3356]
  have hex : ∃ n : ℕ, μ ≤ g.β * Real.exp (n * g.η) := ⟨artinGaloisDef_970 α, htop⟩
  have hspec := Nat.find_spec hex
  have h_le_hyp_8126 := Nat.find_min' hex htop
  have artin_galois_exists_of_submodule_matrix_lem : ∀ j < Nat.find hex, ¬ μ ≤ g.β * Real.exp (j * g.η) := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = n₀ at hspec h_le_hyp_8126 artin_galois_exists_of_submodule_matrix_lem
  have hn1 : n₀ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hspec
    linarith
  obtain ⟨i₀, rfl⟩ : ∃ i₀, n₀ = i₀ + 1 := ⟨n₀ - 1, by omega⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : g.β * Real.exp (i₀ * g.η) < μ := not_le.mp (artin_galois_exists_of_submodule_matrix_lem i₀ (by omega))
  have mvpoly_poly_ideal_exists_lem_42 : μ ≤ g.β * Real.exp ((i₀ + 1 : ℝ) * g.η) := by exact_mod_cast hspec
  have h_step_hyp_53404 : i₀ < g.K := by omega
  have hft : (convexMeasureDef_330 h α a hα).IsSumLePred6 μ = (primeDef_182 g L m A k wd (r α) (artinGaloisDef_970 α) a i₀ : ℝ) := by
    simp only [TowerConstants.IsSumLePred6, convexMeasureDef_330, not_le.mpr h_lt_hyp_1102, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · have hmem : μ ∈ g.absDef_114 i₀ := by
        simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc]
        exact ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, mvpoly_poly_ideal_exists_lem_42⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · intro j _ hj
      have hnot : μ ∉ g.absDef_114 j := by
        intro hm
        simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hm
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := exp_le_lem_648 g (by exact_mod_cast (show j + 1 ≤ i₀ by omega) : (j : ℝ) + 1 ≤ i₀)
          linarith [hm.2]
        · have := exp_le_lem_648 g (by exact_mod_cast (show i₀ + 1 ≤ j by omega) : (i₀ : ℝ) + 1 ≤ j)
          linarith [hm.1]
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr h_step_hyp_53404) hn
  rw [hft]
  unfold convexMeasureDef_184
  refine hF.trans ?_
  have hle : artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) (μ / (r α * wd)) ≤
      primeDef_182 g L m A k wd (r α) (artinGaloisDef_970 α) a i₀ := by
    have core_arithmetic_le_of_exp_norm_lem : i₀ < artinGaloisDef_970 α := by omega
    unfold primeDef_182
    by_cases hi : i₀ < L
    · simp only [hi, ↓reduceIte]
      exact convex_measure_le_lem_3300 m A k a h_eq_hyp_2502
    · simp only [hi, core_arithmetic_le_of_exp_norm_lem, ↓reduceIte]
      exact card_le_lem_1060 _ _ (div_le_div_of_nonneg_right polynomial_rings_le_of_mvpoly_poly_lem_152.le hrw.le)
  exact_mod_cast hle

end AnalyticZeroFree
