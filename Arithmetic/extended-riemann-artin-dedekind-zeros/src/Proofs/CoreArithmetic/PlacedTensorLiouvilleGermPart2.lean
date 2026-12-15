module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart90

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ConvexMeasureNs1534
variable {P : Type} (G : ConvexMeasureNs1390 P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def coreArithmeticDef_2714 (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem convex_measure_mem_lem_56 (r : ℝ) : coreArithmeticDef_2714 r ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem abs_le_lem_1278 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : coreArithmeticDef_2714 r = r :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)

theorem core_arithmetic_le_lem_4954 (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.polynomial_rings_eq_lem_2166 (p.1 n) (q.1 n) (coreArithmeticDef_2714 r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hc := convex_measure_mem_lem_56 r
  refine ⟨b + b', fun n => ?_⟩
  have h := convex_measure_le_lem_946 G.toLogPlacedTensorCost hc (G.prop_fld_1826 (p.1 n) (q.1 n) _ hc).1
    (G.prop_fld_1826 _ _ _ hc).2 z
  rw [G.log_card_ne_zero_lem (p.1 n), G.log_card_ne_zero_lem (q.1 n), G.log_card_ne_zero_lem] at h
  have h0 := hb 0
  have h_deriv_hyp_28 := hb' 0
  simp only [Nat.cast_zero, zero_mul] at h0 h_deriv_hyp_28
  nlinarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n, hc.1, hc.2,
    mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 (hb n)), mul_nonneg hc.1 (sub_nonneg.2 (hb' n))]

noncomputable def IsCoreArithmeticExistsPred288 (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.polynomial_rings_eq_lem_2166 (p.1 n) (q.1 n) (coreArithmeticDef_2714 r), core_arithmetic_le_lem_4954 G z p q r⟩

theorem abs_le_lem_1364 (p : P) (t : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.polynomial_rings_eq_lem_2166 z p (coreArithmeticDef_2714 (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [convex_measure_mem_lem_72 G _ _ (convex_measure_mem_lem_56 _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.tensor_liouville_eq_zero_lem_14 _ _)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc (n : ℝ) * coreArithmeticDef_2714 (t / n) ≤ n * |t / n| := mul_le_mul_of_nonneg_left (by
        rw [coreArithmeticDef_2714, Set.coe_projIcc]
        exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))) n.cast_nonneg
    _ = |t| := by rw [abs_div, Nat.abs_cast]; field_simp

noncomputable def convex_measure_eq_lem_4730 (p : P) (t : ℝ) : Germ G z :=
  ⟨fun n => G.polynomial_rings_eq_lem_2166 z p (coreArithmeticDef_2714 (t / n)), abs_le_lem_1364 G z p t⟩

def log_exp_le_of_norm_lem_12 (n : ℕ) : LogPlacedTensorCost (Germ G z) :=
  (G.tensorLiouvilleDef_10 fun p : Germ G z => p.1 n).tensorLiouvilleDef_6 n (Nat.cast_nonneg n)

theorem core_arithmetic_eventually_lem_78 (n : ℕ) (p q : Germ G z) : (log_exp_le_of_norm_lem_12 G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  simp [log_exp_le_of_norm_lem_12]

theorem core_arithmetic_ne_zero_lem_786 {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈t⌉₊),
    Nat.hyperfilter_le_atTop (eventually_ne_atTop 0)] with n hn h0
  exact ⟨Nat.cast_ne_zero.2 h0, div_nonneg ht n.cast_nonneg,
    div_le_one_of_le₀ (Nat.ceil_le.1 hn) n.cast_nonneg⟩

def ConvexMeasureConeNs22 {Q : Type} (G₁ : LogPlacedTensorCost Q) (convex_measure_eq_lem_4730 : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t →
    Tendsto (fun n : ℕ => n * G.d (G.polynomial_rings_eq_lem_2166 z p (s / n)) (G.polynomial_rings_eq_lem_2166 z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (convex_measure_eq_lem_4730 p s) (convex_measure_eq_lem_4730 p' t)))

theorem SchemesCurvesNs690 : ∃ (Q : Type) (G₁ : ConvexMeasureNs1390 Q) (convex_measure_eq_lem_4730 : P → ℝ → Q), (∀ O, G.TensorLiouvilleNs16 O → G₁.TensorLiouvilleNs16 O) ∧
    (∀ x : CoreArithmeticNs444 P, G₁.val { x with y := fun v => convex_measure_eq_lem_4730 (x.y v) 1 } ≤ G.val x) ∧
      ConvexMeasureConeNs22 G z G₁.toLogPlacedTensorCost convex_measure_eq_lem_4730 := by
  obtain ⟨F, hF, absDef_164⟩ := LogPlacedTensorCost.tendsto_eventually_lem_12 (hyperfilter ℕ) (log_exp_le_of_norm_lem_12 G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', .of_forall fun n => ?_⟩
    have h := G.tensor_liouville_le_lem_212 (p.1 n) z (q.1 n)
    rw [G.log_card_ne_zero_lem (p.1 n) z] at h
    rw [core_arithmetic_eventually_lem_78]
    linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n]
  have hd := LogPlacedTensorCost.tendsto_eq_lem_152 hF
  refine ⟨Germ G z, ⟨F, IsCoreArithmeticExistsPred288 G z, fun p q r hr => ⟨tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul r).congr fun n => ?_), tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩⟩, convex_measure_eq_lem_4730 G z,
    fun O hO => absDef_164 O (.of_forall fun n => LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_6 (hO.tensorLiouvilleDef_10 _) _ _), fun x => ?_,
    fun p p' s t hs ht => (hd _ _).congr' ?_⟩
  · simp only [core_arithmetic_eventually_lem_78, IsCoreArithmeticExistsPred288, abs_le_lem_1278 hr, (G.prop_fld_1826 _ _ r hr).1]; ring
  · simp only [core_arithmetic_eventually_lem_78, IsCoreArithmeticExistsPred288, abs_le_lem_1278 hr, (G.prop_fld_1826 _ _ r hr).2]; ring
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [core_arithmetic_ne_zero_lem_786 zero_le_one] with n ⟨hn, h1⟩
    have := G.core_arithmetic_eq_lem_300 x.T (fun _ => z) x.y (fun v => G.polynomial_rings_eq_lem_2166 z (x.y v) (1 / n)) h1
      fun v => G.prop_fld_1826 _ _ _ h1
    rw [G.matrix_linear_prop_lem_2592 x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at this
    show (n : ℝ) * G.val (core_arithmetic_eq_lem_4396 x.T fun v => G.polynomial_rings_eq_lem_2166 z (x.y v) (coreArithmeticDef_2714 (1 / n))) ≤ _
    rw [abs_le_lem_1278 h1]
    refine (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq ?_
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul]
  · filter_upwards [core_arithmetic_ne_zero_lem_786 hs, core_arithmetic_ne_zero_lem_786 ht] with n hs' ht'
    rw [core_arithmetic_eventually_lem_78]
    show (n : ℝ) * G.d (G.polynomial_rings_eq_lem_2166 z p (coreArithmeticDef_2714 (s / n))) (G.polynomial_rings_eq_lem_2166 z p' (coreArithmeticDef_2714 (t / n))) = _
    rw [abs_le_lem_1278 hs'.2, abs_le_lem_1278 ht'.2]

namespace ConvexMeasureConeNs22
variable {G z} {Q : Type} {G₁ : LogPlacedTensorCost Q} {convex_measure_eq_lem_4730 : P → ℝ → Q} (h : ConvexMeasureConeNs22 G z G₁ convex_measure_eq_lem_4730)
include h

theorem abs_le_lem_72 (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (convex_measure_eq_lem_4730 p s) (convex_measure_eq_lem_4730 p t) = |s - t| * G.d z p :=
  tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [core_arithmetic_ne_zero_lem_786 hs, core_arithmetic_ne_zero_lem_786 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    rw [abs_eq_lem_808 G _ _ hs' ht', ← sub_div, abs_div, Nat.abs_cast]
    field_simp))

theorem core_arithmetic_le_lem_1348 (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (convex_measure_eq_lem_4730 p 0) (convex_measure_eq_lem_4730 p' t) = t * G.d z p' :=
  tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' (by
    filter_upwards [core_arithmetic_ne_zero_lem_786 ht] with n ⟨hn, ht'⟩
    rw [zero_div, convex_measure_eq_lem_4470 _ (convex_measure_eq_lem_1182 G z p), convex_measure_mem_lem_72 G _ _ ht']
    field_simp))

theorem core_arithmetic_le_lem_1920 (p p' : P) : G₁.d (convex_measure_eq_lem_4730 p 1) (convex_measure_eq_lem_4730 p' 1) ≤ G.d p p' :=
  le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) (by
    filter_upwards [core_arithmetic_ne_zero_lem_786 zero_le_one] with n ⟨hn, h1⟩
    exact (mul_le_mul_of_nonneg_left (convex_measure_le_lem_1156 G z p p' h1) n.cast_nonneg).trans_eq
      (by field_simp))

theorem core_arithmetic_eq_lem_6218 {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : G₁.d (convex_measure_eq_lem_4730 a s) (convex_measure_eq_lem_4730 b t) = s * G.d z a + t * G.d z b :=
  tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [core_arithmetic_ne_zero_lem_786 hs, core_arithmetic_ne_zero_lem_786 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    have h1 := G.tensor_liouville_le_lem_212 (G.polynomial_rings_eq_lem_2166 z a (s / n)) z (G.polynomial_rings_eq_lem_2166 z b (t / n))
    have h2 := G.tensor_liouville_le_lem_212 a (G.polynomial_rings_eq_lem_2166 z a (s / n)) b
    have h3 := G.tensor_liouville_le_lem_212 (G.polynomial_rings_eq_lem_2166 z a (s / n)) (G.polynomial_rings_eq_lem_2166 z b (t / n)) b
    rw [G.log_card_ne_zero_lem _ z, convex_measure_mem_lem_72 G _ _ hs', convex_measure_mem_lem_72 G _ _ ht'] at h1
    rw [hab, G.log_card_ne_zero_lem a, convex_measure_eq_zero_lem_756 G _ _ hs'] at h2
    rw [convex_measure_eq_zero_lem_756 G _ _ ht'] at h3
    rw [le_antisymm h1 (by linarith)]
    field_simp))

theorem core_arithmetic_le_of_tendsto_lem_4 (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.polynomial_rings_eq_lem_2166 z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (convex_measure_eq_lem_4730 q s) (convex_measure_eq_lem_4730 p t) ^ 2 ≤
      (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hr := ((((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := s)).mul hi))
    |>.mul_const ((t * G.d z p) ^ 2)).add
      ((((he.pow 2).mul hi).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const
    ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hr ?_).trans_eq (by ring)
  filter_upwards [core_arithmetic_ne_zero_lem_786 hs, core_arithmetic_ne_zero_lem_786 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have cn := convex_measure_le_lem_1500 G z q hs' (G.polynomial_rings_eq_lem_2166 z p (t / n))
  rw [convex_measure_mem_lem_72 G _ _ ht'] at cn
  calc _ = (n : ℝ) ^ 2 * G.d (G.polynomial_rings_eq_lem_2166 z q (s / n)) (G.polynomial_rings_eq_lem_2166 z p (t / n)) ^ 2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left cn (sq_nonneg _)
    _ = _ := by field_simp; ring

end ConvexMeasureConeNs22

end ConvexMeasureNs1534

end PlacedTensorLiouville
