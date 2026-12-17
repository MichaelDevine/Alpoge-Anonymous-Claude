module
public import Proofs.Measure.MeasureExpNnreal5
public import Proofs.Measure.MeasureIntegralLog

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_9833.AuxNs38

def aux_sym_6783 (m : ℕ) : ℕ := m / 4 - 1

def auxDef_1915 (m A k a : ℕ) : ℕ := aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) A a) (1 / (2 * k))

def aux_sym_7386 (g : aux_sym_6503) (L m A k : ℕ) (wd r : ℝ) (aux_sym_6470 a i : ℕ) : ℕ :=
  if i < L then auxDef_1915 m A k a
  else if i < aux_sym_6470 then
    aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) (g.β * Real.exp (i * g.η) / (r * wd))
  else 0

def auxDef_2757 (m A : ℕ) (wd r : ℝ) (a : ℕ) (μ : ℝ) : ℝ :=
  depth (aux_sym_10891 (aux_sym_6783 m)) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) (μ / (r * wd)) / (μ / (r * wd))

structure ExpStruct4 (g : aux_sym_6503) (L m A k : ℕ) (wd : ℝ) (r : ℕ → ℝ) (iA aux_sym_6470 : ℕ → ℕ) : Prop where
  m_ge : 12 ≤ m
  aux_sym_8143 : 1 ≤ A
  fld_2690 : m ≤ A
  aux_sym_9473 : 1 ≤ L
  fld_1439 : (m : ℝ) * g.η ≤ 1
  k_pos : 1 ≤ k
  aux_sym_6118 : 0 < wd
  aux_sym_1025 : ∀ α < A, r α ∈ Set.Icc (3 / 4 : ℝ) 2
  tiles : ∀ α < A, L ≤ iA α ∧ iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K
  fld_356 : ∀ α < A, 1 / (2 * (k : ℝ)) ≤ g.auxDef_4211 L / (r α * wd)
  top_eq : ∀ α < A, r α * ((m : ℝ) ^ 2 * wd) = g.β * Real.exp (aux_sym_6470 α * g.η)
  aux_sym_7602 : ∀ α < A, 2 * (m * wd) / 3 ≤ g.β * Real.exp (iA α * g.η)

private lemma aux_le_lem_5240 {m : ℕ} (hm : 12 ≤ m) : 2 ≤ aux_sym_6783 m := by
  unfold aux_sym_6783; omega

private lemma aux_le_lem_9953 {m : ℕ} (hm : 12 ≤ m) : (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ m := by
  have : aux_sym_10891 (aux_sym_6783 m) ≤ m := by unfold aux_sym_10891 aux_sym_6783; omega
  exact_mod_cast this

private lemma aux_le_lem_3519 (B₁ : ℕ) : (1 : ℝ) ≤ aux_sym_10891 B₁ := by
  have : 1 ≤ aux_sym_10891 B₁ := by unfold aux_sym_10891; omega
  exact_mod_cast this

private lemma aux_le_lem_5058 (B₁ : ℕ) : 0 ≤ logDef_8 B₁ := by
  unfold logDef_8
  exact mul_nonneg (by norm_num) (Real.log_nonneg (aux_le_lem_3519 B₁))

private lemma aux_le_lem_8241 (B₁ A a : ℕ) : 0 ≤ auxDef_1323 B₁ A a := by
  unfold auxDef_1323
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_5058 B₁)) (Nat.cast_nonneg _)

private lemma aux_le_lem_7131 (B₁ A : ℕ) {a b : ℕ} (hab : a ≤ b) :
    auxDef_1323 B₁ A a ≤ auxDef_1323 B₁ A b := by
  unfold auxDef_1323
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (aux_le_lem_5058 B₁)

private lemma aux_le_lem_364 (B₁ : ℕ) {c c' : ℝ} (hc : c ≤ c') (μ : ℝ) :
    aux_sym_217 B₁ c' μ ≤ aux_sym_217 B₁ c μ := by
  unfold aux_sym_217 aux_sym_10931
  apply max_le_max (le_refl 1)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt hc hi.2⟩

private lemma exp_le_lem_338 (g : aux_sym_6503) {s t : ℝ} (hst : s ≤ t) :
    g.β * Real.exp (s * g.η) ≤ g.β * Real.exp (t * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst g.fld_2681.le)) g.fld_2271.le

private lemma exp_eq_lem_23 (g : aux_sym_6503) (L : ℕ) : g.auxDef_4211 L = g.β * Real.exp (L * g.η) := rfl

private lemma aux_le_lem_8116 (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) y ≤ auxDef_1915 m A k a := by
  unfold auxDef_1915
  exact (aux_le_lem_364 _ (aux_le_lem_7131 _ _ (Nat.le_succ a)) y).trans
    (aux_lem_28625 _ _ hy)

theorem MeasurableMeasureNs38.aux_lem_14286 {g : aux_sym_6503} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA aux_sym_6470 : ℕ → ℕ}
    (h : ExpStruct4 g L m A k wd r iA aux_sym_6470) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (aux_sym_7386 g L m A k wd (r α) (aux_sym_6470 α) a) := by
  have hr : 0 < r α * wd := mul_pos (by linarith [(h.aux_sym_1025 α hα).1]) h.aux_sym_6118
  intro i j hij
  simp only [aux_sym_7386]
  by_cases hj : j < L
  · simp only [hj, lt_of_le_of_lt hij hj, ↓reduceIte, le_refl]
  · by_cases h_step_15035 : j < aux_sym_6470 α
    · simp only [hj, h_step_15035, ↓reduceIte]
      by_cases hi : i < L
      · simp only [hi, ↓reduceIte]
        apply aux_le_lem_8116
        refine (h.fld_356 α hα).trans (div_le_div_of_nonneg_right ?_ hr.le)
        rw [exp_eq_lem_23]
        exact exp_le_lem_338 g (by exact_mod_cast (not_lt.mp hj))
      · simp only [hi, lt_of_le_of_lt hij h_step_15035, ↓reduceIte]
        exact aux_lem_28625 _ _
          (div_le_div_of_nonneg_right (exp_le_lem_338 g (by exact_mod_cast hij)) hr.le)
    · simp only [hj, h_step_15035, ↓reduceIte]
      exact Nat.zero_le _

private lemma aux_le_lem_8107 {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    depth (aux_sym_10891 (aux_sym_6783 m) : ℝ) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) y / y ≤
        aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) y ∧
      (aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) y : ℝ) ≤
        depth (aux_sym_10891 (aux_sym_6783 m) : ℝ) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) y / y + 6 := by
  have hB := aux_le_lem_5240 hm
  have h1 := aux_le_lem_2570 hB (aux_le_lem_8241 (aux_sym_6783 m) A (a + 1)) hy
  have h2 := aux_le_lem_824 hB (aux_le_lem_8241 (aux_sym_6783 m) A (a + 1)) hy
  constructor
  · rw [div_le_iff₀ hy]
    linarith
  · rw [show depth (aux_sym_10891 (aux_sym_6783 m) : ℝ) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) y / y + 6 =
        (depth (aux_sym_10891 (aux_sym_6783 m) : ℝ) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) y + 6 * y) / y by
        rw [add_div, mul_div_assoc, div_self hy.ne', mul_one], le_div_iff₀ hy]
    linarith

def auxDef_5223 {g : aux_sym_6503} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA aux_sym_6470 : ℕ → ℕ}
    (h : ExpStruct4 g L m A k wd r iA aux_sym_6470) (α a : ℕ) (hα : α < A) : AuxStruct14 g L where
  aux_sym_8806 := aux_sym_7386 g L m A k wd (r α) (aux_sym_6470 α) a
  anti := MeasurableMeasureNs38.aux_lem_14286 h hα a
  flat := by
    intro i hi
    have := h.aux_sym_9473
    unfold aux_sym_7386
    split_ifs <;> first | rfl | omega
  zero := by
    intro i hi
    have := h.tiles α hα
    unfold aux_sym_7386
    split_ifs <;> first | rfl | omega

variable {g : aux_sym_6503} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA aux_sym_6470 : ℕ → ℕ} (h : ExpStruct4 g L m A k wd r iA aux_sym_6470)
include h

private lemma aux_lem_21404 {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : g.auxDef_4211 L ≤ μ) :
    0 < r α * wd ∧ 0 < μ ∧ 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
  have hr0 : 0 < r α := by linarith [(h.aux_sym_1025 α hα).1]
  have hrw := mul_pos hr0 h.aux_sym_6118
  have hj : 0 < g.auxDef_4211 L := by
    rw [exp_eq_lem_23]
    exact mul_pos g.fld_2271 (Real.exp_pos _)
  exact ⟨hrw, hj.trans_le hμ, (h.fld_356 α hα).trans (div_le_div_of_nonneg_right hμ hrw.le)⟩

theorem aux_eq_lem_11667 {α : ℕ} (hα : α < A) (a : ℕ) : (auxDef_5223 h α a hα).n = auxDef_1915 m A k a := by
  have := h.aux_sym_9473
  show aux_sym_7386 g L m A k wd (r α) (aux_sym_6470 α) a 0 = _
  unfold aux_sym_7386
  split_ifs <;> first | rfl | omega

theorem aux_eq_lem_7114 {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < aux_sym_6470 α) :
    aux_sym_7386 g L m A k wd (r α) (aux_sym_6470 α) a i = 1 := by
  obtain ⟨h_step_26368, -, -⟩ := h.tiles α hα
  have aux_sym_4352 := (h.aux_sym_1025 α hα).2
  have hr0 : 0 < r α := by linarith [(h.aux_sym_1025 α hα).1]
  have h_step_40688 := h.aux_sym_6118
  have hmw := aux_le_lem_9953 h.m_ge
  have aux_sym_8976 := (h.aux_sym_7602 α hα).trans (exp_le_lem_338 g (by exact_mod_cast hi : (iA α : ℝ) ≤ i))
  have h_step_52682 : ¬ i < L := by omega
  unfold aux_sym_7386
  simp only [h_step_52682, hi', ↓reduceIte]
  apply aux_eq_lem_11391 (aux_le_lem_8241 _ _ _)
  rw [le_div_iff₀ (mul_pos hr0 h_step_40688)]
  nlinarith [mul_nonneg (sub_nonneg.2 hmw) (mul_nonneg hr0.le h_step_40688.le),
    mul_nonneg (sub_nonneg.2 aux_sym_4352) (mul_nonneg h_step_40688.le (Nat.cast_nonneg (α := ℝ) m))]

theorem aux_le_lem_749 (a : ℕ) (ha : a < A) : auxDef_1915 m A k a ≤ 2 * m := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := h.k_pos; omega)
  have hμ : (0 : ℝ) < 1 / (2 * (k : ℝ)) := div_pos one_pos (by linarith)
  have hle := aux_sym_10940 (B₁ := aux_sym_6783 m) (aux_le_lem_8241 (aux_sym_6783 m) A a) hμ
  have hmw := aux_le_lem_9953 h.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h.m_ge
  have : (auxDef_1915 m A k a : ℝ) ≤ 2 * m := by
    unfold auxDef_1915
    linarith
  exact_mod_cast this

theorem measurable_lem_157 (α a : ℕ) : Measurable (auxDef_2757 m A wd (r α) a) := by
  have hmono : Monotone (depth (aux_sym_10891 (aux_sym_6783 m) : ℝ) (auxDef_1323 (aux_sym_6783 m) A (a + 1))) :=
    aux_mono_lem_92 (by linarith [aux_le_lem_3519 (aux_sym_6783 m)]) (aux_le_lem_8241 _ _ _)
  have aux_sym_8385 : Measurable fun μ : ℝ => μ / (r α * wd) := measurable_id.div_const _
  exact (hmono.measurable.comp aux_sym_8385).div aux_sym_8385

theorem aux_le_lem_5204 {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.auxDef_4211 L ≤ μ) :
    0 ≤ auxDef_2757 m A wd (r α) a μ ∧ auxDef_2757 m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hrw, hμ0, -⟩ := aux_lem_21404 h hα hμ
  have aux_sym_4352 := (h.aux_sym_1025 α hα).2
  have h_step_40688 := h.aux_sym_6118
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hmw := aux_le_lem_9953 h.m_ge
  have h_step_22703 := aux_le_lem_3519 (aux_sym_6783 m)
  have aux_sym_6653 : 0 ≤ depth (aux_sym_10891 (aux_sym_6783 m) : ℝ) (auxDef_1323 (aux_sym_6783 m) A (a + 1))
      (μ / (r α * wd)) := ENNReal.toReal_nonneg
  have h_step_27260 := aux_le_lem_64 (m := (aux_sym_10891 (aux_sym_6783 m) : ℝ)) (c := auxDef_1323 (aux_sym_6783 m) A (a + 1))
    (by linarith) hy
  have aux_sym_2099 := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ aux_sym_10891 (aux_sym_6783 m))
  have h_step_48220 := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ aux_sym_10891 (aux_sym_6783 m))
  unfold auxDef_2757
  generalize depth (aux_sym_10891 (aux_sym_6783 m) : ℝ) (auxDef_1323 (aux_sym_6783 m) A (a + 1))
    (μ / (r α * wd)) = D at aux_sym_6653 h_step_27260 ⊢
  have h_step_40315 : D ≤ m / 8 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨div_nonneg aux_sym_6653 hy.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_right hmw hy.le, mul_nonneg hm0 hy.le]
  · rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hμ0.le
    nlinarith [mul_le_mul h_step_40315 (mul_le_mul_of_nonneg_right aux_sym_4352 h_step_40688.le) hrw.le
      (by positivity : (0 : ℝ) ≤ m / 8), mul_nonneg hm0 h_step_40688.le]

theorem aux_le_lem_9923 {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.auxDef_4211 L ≤ μ)
    (hμμ' : μ ≤ μ') : auxDef_2757 m A wd (r α) a μ' ≤ auxDef_2757 m A wd (r α) a μ + 10 := by
  obtain ⟨hrw, hμ0, -⟩ := aux_lem_21404 h hα hμ
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hy' : 0 < μ' / (r α * wd) := div_pos (hμ0.trans_le hμμ') hrw
  have h1 := (aux_le_lem_8107 h.m_ge A a hy').1
  have h2 := (aux_le_lem_8107 h.m_ge A a hy).2
  have h3 : (aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) (μ' / (r α * wd)) : ℝ) ≤
      aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) (μ / (r α * wd)) := by
    exact_mod_cast aux_lem_28625 _ _ (div_le_div_of_nonneg_right hμμ' hrw.le)
  unfold auxDef_2757
  linarith

theorem aux_le_lem_5941 {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.auxDef_4211 L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * auxDef_2757 m A wd (r α) a μ ≤ μ' * auxDef_2757 m A wd (r α) a μ' := by
  obtain ⟨hrw, hμ0, -⟩ := aux_lem_21404 h hα hμ
  have key : ∀ ν : ℝ, 0 < ν → ν * auxDef_2757 m A wd (r α) a ν =
      r α * wd * depth (aux_sym_10891 (aux_sym_6783 m) : ℝ) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) (ν / (r α * wd)) := by
    intro ν hν
    have := hν.ne'
    have := hrw.ne'
    unfold auxDef_2757
    field_simp
  rw [key μ hμ0, key μ' (hμ0.trans_le hμμ')]
  exact mul_le_mul_of_nonneg_left (aux_mono_lem_92 (by linarith [aux_le_lem_3519 (aux_sym_6783 m)])
    (aux_le_lem_8241 _ _ _) (div_le_div_of_nonneg_right hμμ' hrw.le)) hrw.le

theorem aux_le_lem_3188 {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.auxDef_4211 L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    auxDef_2757 m A wd (r α) a μ ≤ (auxDef_5223 h α a hα).finsetIndicatorSumDef μ := by
  classical
  obtain ⟨hrw, hμ0, h_step_14244⟩ := aux_lem_21404 h hα hμ
  obtain ⟨-, h_step_53039, hTK⟩ := h.tiles α hα
  have hL := h.aux_sym_9473
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hF := (aux_le_lem_8107 h.m_ge A a hy).1
  have htop : μ ≤ g.β * Real.exp (aux_sym_6470 α * g.η) := hμ'.trans_eq (h.top_eq α hα)
  have h_step_27247 : g.β < μ := by
    have h_step_12244 : 0 < (L : ℝ) * g.η := mul_pos (by exact_mod_cast hL) g.fld_2681
    rw [exp_eq_lem_23] at hμ
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L : ℝ) * g.η)) g.fld_2271.le,
      mul_pos g.fld_2271 h_step_12244]
  have hex : ∃ n : ℕ, μ ≤ g.β * Real.exp (n * g.η) := ⟨aux_sym_6470 α, htop⟩
  have hspec := Nat.find_spec hex
  have h_step_29166 := Nat.find_min' hex htop
  have aux_sym_2099 : ∀ j < Nat.find hex, ¬ μ ≤ g.β * Real.exp (j * g.η) := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = n₀ at hspec h_step_29166 aux_sym_2099
  have hn1 : n₀ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hspec
    linarith
  obtain ⟨i₀, rfl⟩ : ∃ i₀, n₀ = i₀ + 1 := ⟨n₀ - 1, by omega⟩
  have aux_sym_8976 : g.β * Real.exp (i₀ * g.η) < μ := not_le.mp (aux_sym_2099 i₀ (by omega))
  have aux_sym_10764 : μ ≤ g.β * Real.exp ((i₀ + 1 : ℝ) * g.η) := by exact_mod_cast hspec
  have h_step_47289 : i₀ < g.K := by omega
  have hft : (auxDef_5223 h α a hα).finsetIndicatorSumDef μ = (aux_sym_7386 g L m A k wd (r α) (aux_sym_6470 α) a i₀ : ℝ) := by
    simp only [AuxStruct14.finsetIndicatorSumDef, auxDef_5223, not_le.mpr h_step_27247, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · have hmem : μ ∈ g.aux_sym_2084 i₀ := by
        simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc]
        exact ⟨aux_sym_8976, aux_sym_10764⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · intro j _ hj
      have hnot : μ ∉ g.aux_sym_2084 j := by
        intro hm
        simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hm
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := exp_le_lem_338 g (by exact_mod_cast (show j + 1 ≤ i₀ by omega) : (j : ℝ) + 1 ≤ i₀)
          linarith [hm.2]
        · have := exp_le_lem_338 g (by exact_mod_cast (show i₀ + 1 ≤ j by omega) : (i₀ : ℝ) + 1 ≤ j)
          linarith [hm.1]
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr h_step_47289) hn
  rw [hft]
  unfold auxDef_2757
  refine hF.trans ?_
  have hle : aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) (μ / (r α * wd)) ≤
      aux_sym_7386 g L m A k wd (r α) (aux_sym_6470 α) a i₀ := by
    have aux_sym_6565 : i₀ < aux_sym_6470 α := by omega
    unfold aux_sym_7386
    by_cases hi : i₀ < L
    · simp only [hi, ↓reduceIte]
      exact aux_le_lem_8116 m A k a h_step_14244
    · simp only [hi, aux_sym_6565, ↓reduceIte]
      exact aux_lem_28625 _ _ (div_le_div_of_nonneg_right aux_sym_8976.le hrw.le)
  exact_mod_cast hle

end aux_sym_9833
