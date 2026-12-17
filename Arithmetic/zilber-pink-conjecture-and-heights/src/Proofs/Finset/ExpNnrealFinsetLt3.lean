module
public import Proofs.Measure.MeasurableMeasureExp19
public import Proofs.Measure.MeasureExpFinsetEq2
public import Proofs.Measure.MeasurableContinuousLogLt2
public import Proofs.Measure.MeasureEnnrealFinset2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.ExpNnrealNs4

open aux_sym_9833.AuxNs38 aux_sym_9833.MeasureExpNs13
open scoped NNReal

section
variable {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA aux_sym_6470 : ℕ → ℕ}


theorem aux_lt_lem_1346 (hm : 12 ≤ m) : 0 < logDef_8 (aux_sym_6783 m) := by
  unfold logDef_8
  have h1 : (12 : ℝ) ≤ aux_sym_10891 (aux_sym_6783 m) := by
    have : 12 ≤ aux_sym_10891 (aux_sym_6783 m) := by unfold aux_sym_10891 aux_sym_6783; omega
    exact_mod_cast this
  have := Real.log_pos (by linarith : (1 : ℝ) < aux_sym_10891 (aux_sym_6783 m))
  linarith

theorem aux_le_lem_2653 (hm : 12 ≤ m) : 2 ≤ aux_sym_6783 m := by
  unfold aux_sym_6783; omega

theorem aux_le_lem_6448 (hm : 12 ≤ m) : aux_sym_10891 (aux_sym_6783 m) ≤ m := by
  unfold aux_sym_10891 aux_sym_6783; omega

theorem aux_le_lem_950 (hm : 12 ≤ m) (A a : ℕ) : 0 ≤ auxDef_1323 (aux_sym_6783 m) A a := by
  unfold auxDef_1323
  have : 0 ≤ logDef_8 (aux_sym_6783 m) := (aux_lt_lem_1346 hm).le
  positivity

theorem aux_le_lem_9034 (hm : 12 ≤ m) (A a : ℕ) :
    auxDef_1323 (aux_sym_6783 m) A a ≤ auxDef_1323 (aux_sym_6783 m) A (a + 1) := by
  unfold auxDef_1323
  have : 0 ≤ logDef_8 (aux_sym_6783 m) := (aux_lt_lem_1346 hm).le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ this
  exact_mod_cast Nat.le_succ a

theorem lt_of_exp_lem_6 {μ : ℝ} {n : ℕ} (h0 : g.β < μ) (hn : μ ≤ g.β * Real.exp (n * g.η)) :
    ∃ i < n, μ ∈ g.aux_sym_2084 i := by
  classical
  have hex : ∃ j : ℕ, μ ≤ g.β * Real.exp (j * g.η) := ⟨n, hn⟩
  have hj : μ ≤ g.β * Real.exp ((Nat.find hex : ℕ) * g.η) := Nat.find_spec hex
  have hjn : Nat.find hex ≤ n := Nat.find_min' hex hn
  have aux_sym_2099 : ∀ i, i < Nat.find hex → ¬ μ ≤ g.β * Real.exp (i * g.η) := fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = j at hj hjn aux_sym_2099
  cases j with
  | zero =>
    simp at hj
    linarith
  | succ i =>
    refine ⟨i, by omega, lt_of_not_ge (aux_sym_2099 i (Nat.lt_succ_self i)), ?_⟩
    have e : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [e] at hj
    exact hj

theorem aux_eq_zero_lem_645 (A b : ℕ) : aux_decl_55 A b 0 = 0 := by
  unfold aux_decl_55
  rw [mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _)), min_eq_right zero_le_one]

theorem eq_zero_of_nnreal_lem_54 (γ : ℝ → ℝ≥0) (d : ℕ) (μ : ℝ) :
    aux_sym_8013 γ d μ = if d = 0 then γ μ else 0 := by
  unfold aux_sym_8013
  split_ifs <;> rfl

theorem aux_eq_zero_lem_601 {B A a : ℕ} (hA : 0 < A) (h_step_54887 : 0 < logDef_8 B) {x : ℝ}
    (hx : x ≤ auxDef_1323 B A a) : aux_decl_55 A a (x / logDef_8 B) = 0 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold auxDef_1323 at hx
  have h1 := (le_div_iff₀ hA').mp hx
  have h2 : (A : ℝ) * (x / logDef_8 B) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ h_step_54887]
    linarith
  unfold aux_decl_55
  rw [max_eq_right (by linarith), min_eq_right zero_le_one]

theorem aux_eq_lem_6688 {B A a : ℕ} (hA : 0 < A) (h_step_54887 : 0 < logDef_8 B) {x : ℝ}
    (hx : auxDef_1323 B A (a + 1) ≤ x) : aux_decl_55 A a (x / logDef_8 B) = 1 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold auxDef_1323 at hx
  push_cast at hx
  have h1 := (div_le_iff₀ hA').mp hx
  have h2 : (a : ℝ) + 1 ≤ (A : ℝ) * (x / logDef_8 B) := by
    rw [mul_div_assoc', le_div_iff₀ h_step_54887]
    linarith
  unfold aux_decl_55
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem aux_iff_lem_1342 {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (hd : 1 ≤ d) : d < aux_sym_10931 B c y ↔ c < logFinsetSumDef_7 B y d := by
  constructor
  · intro h'
    exact aux_lt_lem_1019 hd (lt_of_lt_of_le h' (le_max_right _ _))
  · intro h'
    have := aux_lt_lem_712 hB hc hy h'
    unfold aux_sym_217 at this
    omega

theorem aux_iff_lem_92 {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    d < aux_sym_217 B c y ↔ d < aux_sym_10931 B c y := by
  unfold aux_sym_217
  omega

theorem aux_lem_25814 {i : ℕ} {μ : ℝ} (hμ : μ ≤ g.β) : μ ∉ g.aux_sym_2084 i := by
  intro hm
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) :=
    le_mul_of_one_le_right g.fld_2271.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i) g.fld_2681.le))
  linarith [hm.1]

theorem of_exp_lem_11 {n i : ℕ} {μ : ℝ} (hi : i < n) (hμ : g.β * Real.exp (n * g.η) < μ) :
    μ ∉ g.aux_sym_2084 i := by
  intro hm
  have aux_sym_7472 : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  have h1 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (n * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right aux_sym_7472 g.fld_2681.le))
      g.fld_2271.le
  linarith [hm.2]

theorem aux_lt_lem_66 (t : AuxStruct14 g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.aux_sym_2084 i₀)
    (hi : i₀ < n) : t.nnrealFinsetIndicatorDef n d μ = if d < t.aux_sym_8131 i₀ then 1 else 0 := by
  unfold AuxStruct14.nnrealFinsetIndicatorDef
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (aux_eq_lem_7828 h' hmem)) _
    · rfl

theorem aux_eq_zero_lem_343 (t : AuxStruct14 g L) {n d : ℕ} {μ : ℝ} (h' : ∀ i < n, μ ∉ g.aux_sym_2084 i) :
    t.nnrealFinsetIndicatorDef n d μ = 0 := by
  unfold AuxStruct14.nnrealFinsetIndicatorDef
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem aux_le_lem_1280 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) {α : ℕ} (hα : α < 2 ^ h) {i : ℕ} (hi : L ≤ i) :
    aux_sym_6470 α ≤ i + L := by
  by_contra hc
  push Not at hc
  have hr := hT.aux_sym_1025 α hα
  have h_step_40688 := hT.aux_sym_6118
  have hβ := g.fld_2271
  have h1 : Real.exp (L * g.η) ≤ Real.exp (i * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) g.fld_2681.le)
  have h2 : Real.exp ((i + L : ℕ) * g.η) ≤ Real.exp (aux_sym_6470 α * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le) g.fld_2681.le)
  rw [show ((i + L : ℕ) : ℝ) * g.η = i * g.η + L * g.η by push_cast; ring, Real.exp_add] at h2
  have aux_sym_6589 := hR.fld_1210
  unfold aux_sym_6503.expDef_36 aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36 at aux_sym_6589
  have htop := hT.top_eq α hα
  have hA1 : g.β * (Real.exp (L * g.η) * Real.exp (L * g.η)) ≤
      g.β * (Real.exp (i * g.η) * Real.exp (L * g.η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hβ.le
  have hA2 := mul_le_mul_of_nonneg_left h2 hβ.le
  have hpos : 0 < (m : ℝ) ^ 2 * wd := by
    have : (0 : ℝ) < m := by have := hT.m_ge; exact_mod_cast (by omega : 0 < m)
    positivity
  have aux_sym_5044 : r α * ((m : ℝ) ^ 2 * wd) ≤ 2 * ((m : ℝ) ^ 2 * wd) := mul_le_mul_of_nonneg_right hr.2 hpos.le
  nlinarith

theorem eq_zero_of_exp_lem_5 (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) {α : ℕ}
    (hα : α < 2 ^ h) {μ : ℝ} (hμ : g.β * Real.exp (iA α * g.η) < μ) (d : ℕ) :
    logFinsetSumDef_17 m k wd (r α) μ d = 0 := by
  have hr := hT.aux_sym_1025 α hα
  have h_step_40688 := hT.aux_sym_6118
  have hr0 : 0 < r α := by linarith [hr.1]
  have hW : (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ m := by exact_mod_cast aux_le_lem_6448 hT.m_ge
  have aux_sym_9897 : (aux_sym_10891 (aux_sym_6783 m) : ℝ) / 3 ≤ μ / (r α * wd) := by
    rw [le_div_iff₀ (mul_pos hr0 h_step_40688)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 h_step_40688.le
    have e2 := hT.aux_sym_7602 α hα
    calc (aux_sym_10891 (aux_sym_6783 m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) e1 (by positivity) (by positivity)
      _ = 2 * (m * wd) / 3 := by ring
      _ ≤ μ := by linarith
  apply le_antisymm _ (aux_le_lem_7427 _ _ _ _ _ _)
  exact (aux_le_lem_903 m k h_step_40688 hr0 μ d).trans (aux_eq_zero_lem_664 aux_sym_9897 d).le

theorem aux_eq_lem_4449 (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (hi : i < L) (htop : aux_sym_6470 α ≤ i + L) :
    (auxDef_5223 hT α a hα).aux_sym_8131 i = auxDef_1915 m (2 ^ h) k a := by
  show aux_sym_7386 g L m (2 ^ h) k wd (r α) (aux_sym_6470 α) a i - aux_sym_7386 g L m (2 ^ h) k wd (r α) (aux_sym_6470 α) a (i + L) = _
  unfold aux_sym_7386
  rw [if_pos hi, if_neg (show ¬ (i + L < L) by omega), if_neg (show ¬ (i + L < aux_sym_6470 α) by omega), Nat.sub_zero]

theorem exp_lem_25 (hT : ExpStruct4 g L m (2 ^ h) k wd r iA aux_sym_6470) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (h_step_26368 : L ≤ i) (hi : i < aux_sym_6470 α) (htop : aux_sym_6470 α ≤ i + L) :
    (auxDef_5223 hT α a hα).aux_sym_8131 i =
      aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) (2 ^ h) (a + 1)) (g.β * Real.exp (i * g.η) / (r α * wd)) := by
  show aux_sym_7386 g L m (2 ^ h) k wd (r α) (aux_sym_6470 α) a i - aux_sym_7386 g L m (2 ^ h) k wd (r α) (aux_sym_6470 α) a (i + L) = _
  unfold aux_sym_7386
  rw [if_neg (show ¬ (i < L) by omega), if_pos hi, if_neg (show ¬ (i + L < L) by omega),
    if_neg (show ¬ (i + L < aux_sym_6470 α) by omega), Nat.sub_zero]

end

end aux_sym_9833.ExpNnrealNs4
