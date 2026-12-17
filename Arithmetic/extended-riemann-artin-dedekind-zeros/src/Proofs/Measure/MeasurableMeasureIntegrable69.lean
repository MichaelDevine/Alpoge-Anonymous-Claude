module

public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureExpLog20
public import Proofs.Measure.MeasurableMeasureExp13
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureZmodEq14
public import Proofs.Measure.MeasureMatrixZmod23
public import Proofs.Measure.MeasurableMeasureLog2
public import Proofs.Measure.MeasureIntegrableIntegralLe78
public import Proofs.Measure.MeasureIntegralPrimeEqZero3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs200.AuxNs1422.MeasurableMeasureNs52
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs200.AuxNs1422

namespace MeasurableMeasureNs83

theorem of_nnreal_lem_445 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 m a) (hmn : m ≤ n) : AuxNs5949 n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun k hk => ha.2.2.2 k (hmn.trans hk)⟩

def aux_sym_9169 (h η : ℝ) (r : ℕ) (k₀ : ℤ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if j < r then (expDef_70 h η k₀).indicator (fun _ => Real.toNNReal (10 * η)) μ else 0

theorem measurable_lem_85 (h η : ℝ) (k₀ : ℤ) : MeasurableSet (expDef_70 h η k₀) := by
  have : expDef_70 h η k₀ = Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (logDef_79 η * η)) := by
    ext μ; rfl
  rw [this]
  exact measurableSet_Ioc

theorem aux_lem_4740 (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : AuxNs5949 n (aux_sym_9169 h η r k₀) := by
  refine ⟨fun j => ?_, ⟨Real.toNNReal (10 * η), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_9169
    split_ifs
    · exact (measurable_const.indicator (measurable_lem_85 h η k₀))
    · exact measurable_const
  · unfold aux_sym_9169
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => by positivity) μ
    · positivity
  · unfold aux_sym_9169
    by_cases h1 : j + 1 < r
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold aux_sym_9169
    rw [if_neg (by omega)]
    rfl

theorem log_le_of_prime_exp_lem (p : ℕ) [Fact p.Prime] {h η Θ : ℝ} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hΘ : Real.exp (-(k₀ * η)) ≤ Θ) (h_step_36657 : 1 ≤ Θ) :
    (measureEnnrealDef p).real (expDef_70 h η k₀) ≤ Real.log 2 + η + Real.log Θ := by
  set A := h * Real.exp (k₀ * η) with hA
  set B := h * Real.exp (logDef_79 η * η) with hB
  have h_step_37854 : 0 < A := by positivity
  have h_step_23845 : 0 < Θ := lt_of_lt_of_le (Real.exp_pos _) hΘ
  have h_step_15033 : -(k₀ * η) ≤ Real.log Θ := by
    have := Real.log_le_log (Real.exp_pos _) hΘ
    rwa [Real.log_exp] at this
  have hk : (logDef_79 η : ℝ) * η < Real.log 2 + η := by
    have h1 : (logDef_79 η : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    exact h2
  have hsub : expDef_70 h η k₀ ⊆ Set.Icc A B := fun μ hμ => ⟨hμ.1.le, hμ.2⟩
  have hfin : measureEnnrealDef p (Set.Icc A B) ≠ ⊤ := measure_ne_top _ _
  have hmono : (measureEnnrealDef p).real (expDef_70 h η k₀) ≤ (measureEnnrealDef p).real (Set.Icc A B) :=
    measureReal_mono hsub hfin
  by_cases hAB : A ≤ B
  · have hI := aux_sym_9833.AuxNs5138.log_ennreal_le_lem_2 p h_step_37854 hAB
    have aux_sym_5417 : Real.log (B / A) = (logDef_79 η : ℝ) * η - k₀ * η := by
      rw [hA, hB, mul_div_mul_left _ _ hh.ne', ← Real.exp_sub, Real.log_exp]
    have hr : (measureEnnrealDef p).real (Set.Icc A B) ≤ Real.log (B / A) := by
      have hnn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div h_step_37854).2 hAB)
      rw [measureReal_def]
      calc ((measureEnnrealDef p) (Set.Icc A B)).toReal ≤ (ENNReal.ofReal (Real.log (B / A))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
        _ = Real.log (B / A) := ENNReal.toReal_ofReal hnn
    linarith
  · push_neg at hAB
    have hempty : expDef_70 h η k₀ = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hμ
      have := lt_of_lt_of_le hμ.1 hμ.2
      linarith
    rw [hempty, measureReal_empty]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ Real.log Θ := Real.log_nonneg h_step_36657
    linarith

theorem le_of_prime_nnreal_lem_3 (p : ℕ) [Fact p.Prime] {n : ℕ} (a : ℕ → ℝ → ℝ≥0) {h η : ℝ} {r : ℕ} {k₀ : ℤ}
    (hη : 0 < η) (hrn : r ≤ n) :
    aux_sym_9833.Cone.aux_sym_6029 p n (a + aux_sym_9169 h η r k₀) a ≤ r * ((10 * η) ^ 2 * (measureEnnrealDef p).real (expDef_70 h η k₀)) := by
  unfold aux_sym_9833.Cone.aux_sym_6029
  have h_step_12338 : ∀ m ∈ Finset.range n, aux_sym_4249.AuxNs4096.aux_decl_804 p (aux_sym_9833.aux_sym_23 p ((a + aux_sym_9169 h η r k₀) m)) (aux_sym_9833.aux_sym_23 p (a m)) ≤
      if m < r then (10 * η) ^ 2 * (measureEnnrealDef p).real (expDef_70 h η k₀) else 0 := by
    intro m _
    set c : ℝ := if m < r then (10 * η) ^ 2 else 0 with hc
    have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> positivity
    have aux_sym_2202 : ∀ μ, (((aux_sym_9833.aux_sym_23 p ((a + aux_sym_9169 h η r k₀) m)) μ : ℝ) - (aux_sym_9833.aux_sym_23 p (a m)) μ) ^ 2 ≤
        (expDef_70 h η k₀).indicator (fun _ => c) μ := by
      intro μ
      by_cases h_step_41930 : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
      · have e1 : aux_sym_9833.aux_sym_23 p ((a + aux_sym_9169 h η r k₀) m) μ = a m μ + aux_sym_9169 h η r k₀ m μ := by
          simp [aux_sym_9833.aux_sym_23, Set.indicator_apply, h_step_41930]
        have e2 : aux_sym_9833.aux_sym_23 p (a m) μ = a m μ := by simp [aux_sym_9833.aux_sym_23, Set.indicator_apply, h_step_41930]
        rw [e1, e2]
        push_cast
        rw [add_sub_cancel_left]
        by_cases hw : μ ∈ expDef_70 h η k₀
        · by_cases hm : m < r
          · simp [aux_sym_9169, hm, hw, Set.indicator_apply, hc, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 10 * η)]
          · simp [aux_sym_9169, hm, hw, Set.indicator_apply, hc]
        · simp [aux_sym_9169, hw, Set.indicator_apply]
      · have e1 : aux_sym_9833.aux_sym_23 p ((a + aux_sym_9169 h η r k₀) m) μ = 0 := by simp [aux_sym_9833.aux_sym_23, Set.indicator_apply, h_step_41930]
        have e2 : aux_sym_9833.aux_sym_23 p (a m) μ = 0 := by simp [aux_sym_9833.aux_sym_23, Set.indicator_apply, h_step_41930]
        rw [e1, e2]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => hc0) μ
    unfold aux_sym_4249.AuxNs4096.aux_decl_804
    have hint : Integrable (fun μ => (expDef_70 h η k₀).indicator (fun _ => c) μ) (measureEnnrealDef p) :=
      (integrable_const c).indicator (measurable_lem_85 h η k₀)
    have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall aux_sym_2202)
    rw [integral_indicator_const _ (measurable_lem_85 h η k₀), smul_eq_mul] at hle
    refine hle.trans ?_
    rw [hc]
    split_ifs
    · rw [mul_comm]
    · simp
  calc ∑ m ∈ Finset.range n, aux_sym_4249.AuxNs4096.aux_decl_804 p (aux_sym_9833.aux_sym_23 p ((a + aux_sym_9169 h η r k₀) m)) (aux_sym_9833.aux_sym_23 p (a m)) ≤
        ∑ m ∈ Finset.range n, (if m < r then (10 * η) ^ 2 * (measureEnnrealDef p).real (expDef_70 h η k₀) else 0) :=
        Finset.sum_le_sum h_step_12338
    _ = r * ((10 * η) ^ 2 * (measureEnnrealDef p).real (expDef_70 h η k₀)) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range n).filter (fun m => m < r) = Finset.range r := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end MeasurableMeasureNs83

open MeasurableMeasureNs83 in
theorem zmod_dist_le_lem_18 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∀ E : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
      dist ((((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ •
          aux_sym_86.aux_sym_8110 (w := w) P sc.n (fun _ : Unit => indicatorDef_6 h η β r k₀ i) E (some 0))
        (aux_sym_86.aux_sym_8110 (w := w) P sc.n (fun _ : Unit => fun l => (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l).aux_sym_3831 h η) E
          (some 0)) ≤
        10 * η * Real.sqrt (r * Θ * (aux_sym_637 β r + 1)) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc hN hR P _ i E hE
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have hβ := hN.fld_2271
  have hr1 := hN.fld_2639
  have h_step_51775 : η ≤ 1 / 2000 := by have := hN.fld_1681; have := hN.fld_1526; linarith
  have h_step_5704 : η ≤ 1 / 50 := by linarith
  have h_step_42797 : 20 ≤ Θ := by
    have h1 : 20 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith [hN.fld_1526]
    linarith [hR.fld_472]
  have hrn : r ≤ sc.n := hR.r_le
  have h_step_33604 : 0 ≤ 10 * η * Real.sqrt (r * Θ * (aux_sym_637 β r + 1)) := by positivity
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · have h0 : ∀ a : Unit → aux_decl_584 (aux_sym_637 β r), aux_sym_86.aux_sym_8110 (w := w) P sc.n a E (some 0) = 0 := by
      intro a; unfold aux_sym_86.aux_sym_8110; simp only [h7, ↓reduceDIte]
    rw [h0, h0]
    change aux_sym_2804 _ ≤ _
    rw [aux_sym_10020.aux_eq_lem_14871]
    have : aux_sym_2804 (0 : (w.core P).W'.M.F) = 0 := dist_self _
    rw [this, mul_zero]
    exact h_step_33604
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7 with hS
  set Z : aux_sym_1797 → Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o l => E o ((), l) with h_step_28647
  have aux_sym_5944 : AuxNs2909 Z :=
    aux_sym_1069.aux_lem_17925 hE (Equiv.arrowCongr (Equiv.punitProd (Fin (aux_sym_637 β r + 1))) (Equiv.refl _))
  have hT : ∀ a : aux_decl_584 (aux_sym_637 β r), aux_sym_86.aux_sym_8110 (w := w) P sc.n (fun _ : Unit => a) E (some 0) =
      zmodDef_159 S sc.n a Z (some 0) := by
    intro a
    unfold aux_sym_86.aux_sym_8110
    simp only [h7, ↓reduceDIte]
    simp [aux_sym_4518, aux_sym_4274, hS, h_step_28647]
  set s : aux_decl_584 (aux_sym_637 β r) := fun l => (aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) l).aux_sym_3831 h η with hs
  set b : aux_decl_584 (aux_sym_637 β r) := fun _ => aux_sym_9169 h η r k₀ with hb
  have h_step_53037 : auxDef_3059 sc.n s := fun l => of_nnreal_lem_445 (aux_sym_10207.aux_sym_5838.AuxNs5409.aux_ne_zero_lem_597 _
    (aux_lem_14648 hN i (Nat.lt_succ_iff.1 l.isLt)) hh hη h_step_5704).1 hrn
  have h_step_6004 : auxDef_3059 sc.n b := fun _ => aux_lem_4740 h η k₀ hrn
  have h_step_50609 : auxDef_3059 sc.n (s + b) := fun l => aux_sym_9833.AuxNs786.of_nnreal_lem_191 (h_step_53037 l) (h_step_6004 l)
  have hρ : (0 : ℝ) < (aux_sym_3513 β r : ℝ) := by
    unfold aux_sym_3513; exact_mod_cast (by omega : 0 < aux_sym_637 β r + 2 * r)
  have aux_sym_9449 : (0 : ℝ) < aux_sym_9400 h * aux_sym_3513 β r := by unfold aux_sym_9400; positivity
  set aux_sym_9222 : ℝ≥0 := ((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r with aux_sym_393
  have h_step_28581 : (aux_sym_9222 : ℝ) = 3 * (aux_sym_9400 h * aux_sym_3513 β r) := by
    rw [aux_sym_393, NNReal.coe_mul, aux_sym_8043, Real.coe_toNNReal _ aux_sym_9449.le]; push_cast; ring
  have h_step_4969 : aux_sym_9222 ≠ 0 := by
    intro h0
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
    simp only [h_step_28581, NNReal.coe_zero] at this
    linarith
  have hm : indicatorDef_6 h η β r k₀ i = aux_sym_9222 • (s + b) := by
    have h_step_27707 : 0 ≤ 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := by nlinarith [aux_sym_9449]
    have h_step_4822 : 0 ≤ 30 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) * η := by have := mul_pos aux_sym_9449 hη; nlinarith
    have h_step_29614 : 0 ≤ 10 * η := by linarith
    funext l j μ
    apply NNReal.eq
    by_cases hj : j < r <;> by_cases hw : μ ∈ expDef_70 h η k₀ <;>
      simp [indicatorDef_6, hs, hb, aux_sym_9169, hj, hw, Set.indicator_apply, h_step_28581, max_eq_left h_step_27707, max_eq_left h_step_4822,
        max_eq_left h_step_29614] <;> first | ring1 | exact Or.inl (by ring) | exact Or.inl trivial
  have h_step_25893 : auxDef_3059 sc.n (indicatorDef_6 h η β r k₀ i) := by
    rw [hm]; exact fun l => aux_sym_9833.AuxNs3554.of_nnreal_lem_271 (h_step_50609 l) aux_sym_9222
  have hL : aux_sym_9222⁻¹ • zmodDef_159 S sc.n (indicatorDef_6 h η β r k₀ i) Z (some 0) = zmodDef_159 S sc.n (s + b) Z (some 0) := by
    rw [← eq_of_nnreal_lem_439 S h_step_25893 aux_sym_9222⁻¹ aux_sym_5944, hm, smul_smul, inv_mul_cancel₀ h_step_4969, one_smul]
  rw [hT, hT, hL]
  have hd := aux_sym_10207.AuxNs829.AuxNs6437.dist_sum_eq_lem_9 S aux_sym_5944 h_step_50609 h_step_53037 (some 0)
  have h_step_3053 := log_le_of_prime_exp_lem (P : ℕ) hh hη hR.aux_sym_4968 (by linarith)
  have h_step_35979 : Real.log 2 + η + Real.log Θ ≤ Θ := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Θ)
    have h2 := Real.log_two_lt_d9
    linarith
  have aux_sym_10077 : ∀ l, aux_sym_9833.Cone.aux_sym_6029 (P : ℕ) sc.n ((s + b) l) (s l) ≤ (r : ℝ) * ((10 * η) ^ 2 * Θ) := by
    intro l
    have h1 : aux_sym_9833.Cone.aux_sym_6029 (P : ℕ) sc.n ((s + b) l) (s l) ≤
        r * ((10 * η) ^ 2 * (measureEnnrealDef (P : ℕ)).real (expDef_70 h η k₀)) :=
      le_of_prime_nnreal_lem_3 (P : ℕ) (s l) hη hrn
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_step_3053.trans h_step_35979) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hsum : dist (zmodDef_159 S sc.n (s + b) Z (some 0)) (zmodDef_159 S sc.n s Z (some 0)) ^ 2 ≤
      (10 * η) ^ 2 * (r * Θ * (aux_sym_637 β r + 1)) := by
    rw [hd]
    calc ∑ l, aux_sym_9833.Cone.aux_sym_6029 (P : ℕ) sc.n ((s + b) l) (s l) ≤ ∑ _l : Fin (aux_sym_637 β r + 1), (r : ℝ) * ((10 * η) ^ 2 * Θ) :=
          Finset.sum_le_sum fun l _ => aux_sym_10077 l
      _ = (10 * η) ^ 2 * (r * Θ * (aux_sym_637 β r + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have habs := Real.abs_le_sqrt hsum
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at habs
  exact (le_abs_self _).trans habs

end aux_sym_10207.AuxNs200.AuxNs1422.MeasurableMeasureNs52
