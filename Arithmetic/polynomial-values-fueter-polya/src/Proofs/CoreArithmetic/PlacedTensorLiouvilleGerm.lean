module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart45

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ConvexMeasureNs1534
variable {P : Type} (G : ConvexMeasureNs1390 P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def coreArithmeticDef_2714 (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem convex_measure_mem_lem_56 (r : ℝ) : coreArithmeticDef_2714 r ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem abs_le_lem_1278 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : coreArithmeticDef_2714 r = r := by
  rw [coreArithmeticDef_2714, Set.projIcc_of_mem _ hr]

theorem abs_exists_lem_362 (r : ℝ) : coreArithmeticDef_2714 r ≤ |r| := by
  rw [coreArithmeticDef_2714, Set.coe_projIcc]
  exact max_le (abs_nonneg r) ((min_le_right ..).trans (le_abs_self r))

theorem core_arithmetic_le_lem_4954 (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.polynomial_rings_eq_lem_2166 (p.1 n) (q.1 n) (coreArithmeticDef_2714 r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hr := convex_measure_mem_lem_56 r
  refine ⟨(1 - coreArithmeticDef_2714 r) * b + coreArithmeticDef_2714 r * b', fun n => ?_⟩
  have h := convex_measure_le_lem_946 _ hr (convex_measure_mem_lem_72 G (p.1 n) (q.1 n) hr) (convex_measure_eq_zero_lem_756 G _ _ hr) z
  rw [G.log_card_ne_zero_lem _ z, G.log_card_ne_zero_lem _ z, G.log_card_ne_zero_lem _ z] at h
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left (hb n) (sub_nonneg.2 hr.2)
  have h3 := mul_le_mul_of_nonneg_left (hb' n) hr.1
  linarith

noncomputable def IsCoreArithmeticExistsPred288 (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.polynomial_rings_eq_lem_2166 (p.1 n) (q.1 n) (coreArithmeticDef_2714 r), core_arithmetic_le_lem_4954 G z p q r⟩

theorem abs_le_lem_1364 (p : P) (t : ℝ) : ∃ b, ∀ n : ℕ, n * G.d z (G.polynomial_rings_eq_lem_2166 z p (coreArithmeticDef_2714 (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [convex_measure_mem_lem_72 G z p (convex_measure_mem_lem_56 _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.tensor_liouville_eq_zero_lem_14 ..)
  refine (mul_le_mul_of_nonneg_left (abs_exists_lem_362 _) (Nat.cast_nonneg n)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

noncomputable def convex_measure_eq_lem_4730 (p : P) (t : ℝ) : Germ G z := ⟨fun n => G.polynomial_rings_eq_lem_2166 z p (coreArithmeticDef_2714 (t / n)), abs_le_lem_1364 G z p t⟩

def log_exp_le_of_norm_lem_12 (n : ℕ) : LogPlacedTensorCost (Germ G z) := (G.tensorLiouvilleDef_10 fun p : Germ G z => p.1 n).tensorLiouvilleDef_6 n (Nat.cast_nonneg n)

theorem core_arithmetic_eventually_lem_78 (n : ℕ) (p q : Germ G z) : (log_exp_le_of_norm_lem_12 G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  rw [log_exp_le_of_norm_lem_12, LogPlacedTensorCost.tensor_liouville_le_lem_176, LogPlacedTensorCost.tensor_liouville_eq_lem_166]

theorem core_arithmetic_ne_zero_lem_786 {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  refine Nat.hyperfilter_le_atTop ?_
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ).eventually_gt_atTop t] with n hn
  have h0 : (0 : ℝ) < n := ht.trans_lt hn
  exact ⟨h0.ne', div_nonneg ht h0.le, (div_le_one h0).2 hn.le⟩

def ConvexMeasureConeNs22 {Q : Type} (G₁ : LogPlacedTensorCost Q) (convex_measure_eq_lem_4730 : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t → Tendsto (fun n : ℕ => n * G.d (G.polynomial_rings_eq_lem_2166 z p (s / n)) (G.polynomial_rings_eq_lem_2166 z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (convex_measure_eq_lem_4730 p s) (convex_measure_eq_lem_4730 p' t)))

theorem SchemesCurvesNs690 : ∃ (Q : Type) (G₁ : ConvexMeasureNs1390 Q) (convex_measure_eq_lem_4730 : P → ℝ → Q), (∀ O, G.TensorLiouvilleNs16 O → G₁.TensorLiouvilleNs16 O) ∧
    (∀ x : CoreArithmeticNs444 P, G₁.val { x with y := fun v => convex_measure_eq_lem_4730 (x.y v) 1 } ≤ G.val x) ∧ ConvexMeasureConeNs22 G z G₁.toLogPlacedTensorCost convex_measure_eq_lem_4730 := by
  obtain ⟨F, hF, absDef_164⟩ := LogPlacedTensorCost.tendsto_eventually_lem_12 (hyperfilter ℕ) (log_exp_le_of_norm_lem_12 G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', Eventually.of_forall fun n => ?_⟩
    have t := mul_le_mul_of_nonneg_left (G.tensor_liouville_le_lem_212 (p.1 n) z (q.1 n)) (Nat.cast_nonneg (α := ℝ) n)
    rw [G.log_card_ne_zero_lem (p.1 n) z] at t
    rw [core_arithmetic_eventually_lem_78]
    linarith [hb n, hb' n]
  have hd := LogPlacedTensorCost.tendsto_eq_lem_152 hF
  have h_eq_hyp_6910 : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, F.d p (IsCoreArithmeticExistsPred288 G z p q r) = r * F.d p q ∧
      F.d (IsCoreArithmeticExistsPred288 G z p q r) q = (1 - r) * F.d p q := fun p q r hr => by
    refine ⟨tendsto_nhds_unique (hd _ _) (((hd p q).const_mul r).congr fun n => ?_),
      tendsto_nhds_unique (hd _ _) (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩
    · simp only [core_arithmetic_eventually_lem_78, IsCoreArithmeticExistsPred288, abs_le_lem_1278 hr, convex_measure_mem_lem_72 G _ _ hr]; ring
    · simp only [core_arithmetic_eventually_lem_78, IsCoreArithmeticExistsPred288, abs_le_lem_1278 hr, convex_measure_eq_zero_lem_756 G _ _ hr]; ring
  refine ⟨Germ G z, ⟨F, IsCoreArithmeticExistsPred288 G z, h_eq_hyp_6910⟩, convex_measure_eq_lem_4730 G z, fun O hO => ?_, fun x => ?_, fun p p' s t hs ht => ?_⟩
  · exact absDef_164 O (Eventually.of_forall fun n => LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_6 (LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 hO _) _ _)
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [core_arithmetic_ne_zero_lem_786 zero_le_one] with n ⟨hn, hr⟩
    have h := G.core_arithmetic_eq_lem_300 x.T (fun _ => z) x.y (fun v => G.polynomial_rings_eq_lem_2166 z (x.y v) (1 / n)) hr fun v => G.prop_fld_1826 _ _ _ hr
    rw [G.matrix_linear_prop_lem_2592 x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul] at h'
    refine le_of_eq_of_le ?_ h'
    show n * G.val (core_arithmetic_eq_lem_4396 x.T fun v => G.polynomial_rings_eq_lem_2166 z (x.y v) (coreArithmeticDef_2714 (1 / n))) = _
    rw [abs_le_lem_1278 hr]
  · refine (hd (convex_measure_eq_lem_4730 G z p s) (convex_measure_eq_lem_4730 G z p' t)).congr' ?_
    filter_upwards [core_arithmetic_ne_zero_lem_786 hs, core_arithmetic_ne_zero_lem_786 ht] with n hs' ht'
    simp only [core_arithmetic_eventually_lem_78, convex_measure_eq_lem_4730, abs_le_lem_1278 hs'.2, abs_le_lem_1278 ht'.2]

namespace ConvexMeasureConeNs22
variable {G z} {Q : Type} {G₁ : LogPlacedTensorCost Q} {convex_measure_eq_lem_4730 : P → ℝ → Q} (h : ConvexMeasureConeNs22 G z G₁ convex_measure_eq_lem_4730)
include h

theorem abs_le_lem_72 (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : G₁.d (convex_measure_eq_lem_4730 p s) (convex_measure_eq_lem_4730 p t) = |s - t| * G.d z p := by
  refine tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [core_arithmetic_ne_zero_lem_786 hs, core_arithmetic_ne_zero_lem_786 ht] with n hs' ht'
  rw [abs_eq_lem_808 G z p hs'.2 ht'.2, ← sub_div, abs_div, Nat.abs_cast]
  field_simp [hs'.1]

theorem core_arithmetic_le_lem_1348 (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (convex_measure_eq_lem_4730 p 0) (convex_measure_eq_lem_4730 p' t) = t * G.d z p' := by
  refine tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [core_arithmetic_ne_zero_lem_786 ht] with n ht'
  rw [zero_div, convex_measure_eq_lem_4470 _ (convex_measure_eq_lem_1182 G z p), convex_measure_mem_lem_72 G z p' ht'.2]
  field_simp [ht'.1]

theorem core_arithmetic_le_lem_1920 (p p' : P) : G₁.d (convex_measure_eq_lem_4730 p 1) (convex_measure_eq_lem_4730 p' 1) ≤ G.d p p' := by
  refine le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) ?_
  filter_upwards [core_arithmetic_ne_zero_lem_786 zero_le_one] with n ⟨hn, hr⟩
  refine (mul_le_mul_of_nonneg_left (convex_measure_le_lem_1156 G z p p' hr) (Nat.cast_nonneg n)).trans_eq ?_
  field_simp

theorem core_arithmetic_eq_lem_6218 {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (convex_measure_eq_lem_4730 a s) (convex_measure_eq_lem_4730 b t) = s * G.d z a + t * G.d z b := by
  refine tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [core_arithmetic_ne_zero_lem_786 hs, core_arithmetic_ne_zero_lem_786 ht] with n hs' ht'
  have t1 := G.tensor_liouville_le_lem_212 (G.polynomial_rings_eq_lem_2166 z a (s / n)) z (G.polynomial_rings_eq_lem_2166 z b (t / n))
  have t2 := G.tensor_liouville_le_lem_212 a (G.polynomial_rings_eq_lem_2166 z a (s / n)) b
  have matrix_linear_le_lem_2088 := G.tensor_liouville_le_lem_212 (G.polynomial_rings_eq_lem_2166 z a (s / n)) (G.polynomial_rings_eq_lem_2166 z b (t / n)) b
  rw [G.log_card_ne_zero_lem _ z, convex_measure_mem_lem_72 G z a hs'.2, convex_measure_mem_lem_72 G z b ht'.2] at t1
  rw [G.log_card_ne_zero_lem a (G.polynomial_rings_eq_lem_2166 ..), convex_measure_eq_zero_lem_756 G z a hs'.2] at t2
  rw [convex_measure_eq_zero_lem_756 G z b ht'.2] at matrix_linear_le_lem_2088
  have he : G.d (G.polynomial_rings_eq_lem_2166 z a (s / n)) (G.polynomial_rings_eq_lem_2166 z b (t / n)) = s / n * G.d z a + t / n * G.d z b := by linarith
  rw [he]
  field_simp [hs'.1]

theorem core_arithmetic_le_of_tendsto_lem_4 (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.polynomial_rings_eq_lem_2166 z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (convex_measure_eq_lem_4730 q s) (convex_measure_eq_lem_4730 p t) ^ 2 ≤ (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hlim := ((((hinv.const_mul s).const_sub 1).mul_const ((t * G.d z p) ^ 2)).add
    ((((he.pow 2).mul hinv).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hlim ?_).trans_eq (by ring)
  filter_upwards [core_arithmetic_ne_zero_lem_786 hs, core_arithmetic_ne_zero_lem_786 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have core_arithmetic_mem_lem_832 := mul_le_mul_of_nonneg_left (convex_measure_le_lem_1500 G z q hs' (G.polynomial_rings_eq_lem_2166 z p (t / n))) (sq_nonneg (n : ℝ))
  rw [convex_measure_mem_lem_72 G z p ht'] at core_arithmetic_mem_lem_832
  rw [mul_pow]
  refine core_arithmetic_mem_lem_832.trans_eq ?_
  field_simp
  ring

end ConvexMeasureConeNs22

end ConvexMeasureNs1534

end PlacedTensorLiouville
