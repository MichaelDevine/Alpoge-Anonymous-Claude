module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs744Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTendsto14Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableEq16Part2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 FilteredRingGrading
namespace Closed2
namespace ConvexMeasureNs744
variable {T : Closed2}

theorem convex_measure_eq_lem_2418 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (A ⊔ B) + T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (A ⊓ B) = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 A + T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 B :=
  T.toConvexMeasureNs1682.convex_measure_eq_lem_3024 ⟨A, hA⟩ ⟨B, hB⟩

theorem abs_le_lem_2374 (F G : T.toConvexMeasureNs1682.X) : |T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 F.pt.1 - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 G.pt.1| ≤ dist F G := by
  have h := (ConvexMeasureNs2062.abs_le_lem_772 F.pt G.pt).trans (Chain2.cont_le_lem_22 F G)
  rwa [card_eq_lem_390, Real.sqrt_one, one_mul] at h

theorem abs_le_lem_84 {S : T.Sub Unit} (hS : T.ConvexMeasureNs26 S) (F G : T.toConvexMeasureNs1682.X) :
    |T.convexMeasureDef_562 S F.pt.1 - T.convexMeasureDef_562 S G.pt.1| ≤ dist F G := by
  have h₁ := T.card_le_lem_844 hS F.pt.2 G.pt.2
  have h₂ := T.card_le_lem_844 hS G.pt.2 F.pt.2
  have d₁ := T.convex_measure_le_lem_418 F G
  have d₂ := T.convex_measure_le_lem_418 G F
  rw [dist_comm] at d₂
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem convex_measure_eq_lem_3062 {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.convexMeasureDef_562 T.o n = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n := by
  simpa [matrix_mem_lem_262] using T.card_mem_lem_6 (ι := Unit) hn

theorem convex_measure_le_lem_2952 {φ : ℝ} (hφ : 0 ≤ φ) : T.Bounded2 T.o φ := by
  refine ⟨T.polynomial_rings_le_lem_388 φ hφ _ convex_measure_le_lem_1412, ?_⟩
  have h := T.polynomial_rings_le_lem_388 φ hφ _ (T.submodule_lt_lem_10 (-φ) _ convex_measure_le_lem_1412)
  have e := convex_measure_eq_lem_6156 (T := T) convex_measure_le_lem_1412 (-φ)
  rw [neg_neg] at e
  rwa [e] at h

theorem convex_measure_eq_lem_1074 {S : T.Sub Unit} (hS : T.ConvexMeasureNs26 S) {φ M : ℝ} (h : φ ≤ M) :
    T.tensorPower (-M) S ⊓ T.tensorPower (-φ) T.o = T.tensorPower (-φ) S := by
  have e := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [matrix_mem_lem_262] at e
  have e' := congrArg (T.tensorPower (-M)) e
  rwa [convex_measure_eq_lem_2640 _ hS.1 (T.submodule_lt_lem_10 _ _ convex_measure_le_lem_1412), ← core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_1412, ← core_arithmetic_eq_lem_15122 _ _ hS.1,
    show -M + (M - φ) = -φ by ring] at e'

private theorem convex_measure_eq_lem_1046 {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.ConvexMeasureNs26 S) (hG : G ∈ T.L Unit)
    (hn : n ∈ T.L Unit) (hb : T.Bounded2 n φ) (hM : φ ≤ M) (low : T.tensorPower (-φ) S ≤ G)
    (high : G ≤ T.tensorPower (-M) S ⊔ T.tensorPower φ T.o) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊓ G) = T.convexMeasureDef_562 S n + (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.tensorPower (-φ) S ⊔ G ⊓ T.tensorPower φ T.o) - φ * T.artinGaloisDef_56 S) := by
  obtain ⟨hL, hidx⟩ := T.convex_measure_mem_lem_230 hS hn φ
  have hb' := T.convex_measure_eq_lem_3988 hS hn hb.2
  rw [matrix_mem_lem_262] at hL hidx hb'
  have hD : n ⊓ T.tensorPower (-M) S ≤ T.tensorPower (-φ) S :=
    (inf_le_inf_right _ hb.2).trans (by rw [inf_comm, convex_measure_eq_lem_1074 hS hM])
  have key : (n ⊔ T.tensorPower (-φ) S) ⊓ G = T.tensorPower (-φ) S ⊔ G ⊓ T.tensorPower φ T.o := by
    refine le_antisymm ?_ (sup_le (le_inf le_sup_right low)
      (le_inf (inf_le_right.trans (hb.1.trans le_sup_left)) inf_le_left))
    rw [sup_comm, sup_inf_assoc_of_le n low]
    refine sup_le le_sup_left ?_
    have h₁ : n ⊓ G ≤ T.tensorPower (-φ) S ⊔ T.tensorPower φ T.o :=
      (inf_le_inf_left n high).trans (by rw [← inf_sup_assoc_of_le _ hb.1]; exact sup_le_sup_right hD _)
    calc n ⊓ G ≤ (T.tensorPower (-φ) S ⊔ T.tensorPower φ T.o) ⊓ G := le_inf h₁ inf_le_right
      _ = T.tensorPower (-φ) S ⊔ G ⊓ T.tensorPower φ T.o := by rw [sup_inf_assoc_of_le _ low, inf_comm]
  have m₁ := convex_measure_eq_lem_2418 hn hG
  have m₂ := convex_measure_eq_lem_2418 hL hG
  rw [key, sup_assoc, sup_eq_right.2 low] at m₂
  rw [hb', hidx]
  linarith

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] {P : T.ConvexMeasureNs744 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem ConvexMeasureNs2106.convex_measure_eq_lem_5196 (h : P.ConvexMeasureNs2106 s G) (hs : ConvexMeasureNs504 s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.Bounded2 n φ) (e : s (-φ) = s φ) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊓ G) - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.o ⊓ G) = T.convexMeasureDef_562 (P.IsPolynomialRingsExistsPred102 (s φ)) n := by
  obtain ⟨R, hR, -, hi⟩ := hs.convex_measure_exists_lem_244
  have hS := P.pure (s φ)
  have up : G ≤ T.tensorPower (-(φ + R)) (P.IsPolynomialRingsExistsPred102 (s φ)) ⊔ T.tensorPower φ T.o := h.core_arithmetic_le_lem_5160 fun β => by
    by_cases hβ : β < -φ
    · refine le_sup_of_le_right (((submodule_abs_le_lem_32 _ (P.convex_measure_le_lem_2116 _) convex_measure_le_lem_1412).2 (P.matrix_le_lem_110 _)).trans ?_)
      exact convex_measure_le_lem_3892 (by linarith) convex_measure_le_lem_1412
    have le : P.IsPolynomialRingsExistsPred102 (s β) ≤ P.IsPolynomialRingsExistsPred102 (s φ) := P.IsPolynomialRingsExistsPred102.monotone (e ▸ hs.anti (not_lt.1 hβ))
    by_cases hβ' : β ≤ φ + R
    · exact le_sup_of_le_left (((submodule_abs_le_lem_32 _ (P.convex_measure_le_lem_2116 _) hS.1).2 le).trans (convex_measure_le_lem_3892 (by linarith) hS.1))
    · rw [hi β (by linarith), P.matrix_eq_lem_1346, convex_measure_mem_lem_446]
      exact bot_le
  have e₁ := convex_measure_eq_lem_1046 hS (h.convex_measure_mem_lem_458 hs) hn hb (by linarith) (h.le φ) up
  have e₂ := convex_measure_eq_lem_1046 hS (h.convex_measure_mem_lem_458 hs) convex_measure_mem_lem_450 (convex_measure_le_lem_2952 hφ) (by linarith) (h.le φ) up
  rw [T.convex_measure_eq_zero_lem_446 hS] at e₂
  linarith

variable (P) in
def IsConvexMeasureEqZeroPred24 (y : FilteredRingGrading 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.convexMeasureDef_562 (P.IsPolynomialRingsExistsPred102 (y.step β)) n - if β < 0 then T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n else 0

theorem convex_measure_eq_zero_lem_430 {y : FilteredRingGrading 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.IsConvexMeasureEqZeroPred24 y n β = 0 := by
  rcases h with ⟨hβ, e⟩ | ⟨hβ, e⟩
  · rw [IsConvexMeasureEqZeroPred24, e, P.core_arithmetic_eq_lem_14748, convex_measure_eq_lem_3062 hn, ite_eq_left hβ, sub_self]
  · rw [IsConvexMeasureEqZeroPred24, e, P.matrix_eq_lem_1346, T.card_abs_eq_zero_lem_12 hn, ite_eq_right (not_lt.2 hβ), sub_self]

variable {y : FilteredRingGrading 𝔏} {F : T.toConvexMeasureNs1682.X} {ξ : ℝ≥0} {φ : ℝ}

variable {γ : ℝ≥0 → T.toConvexMeasureNs1682.X} {c : ℝ}

private theorem measurable_sum_mem_lem_2 (hy : (range y.step).Finite) (g : 𝔏 → ℝ) : Measurable fun β => g (y.step β) := by
  have e : (fun β => g (y.step β)) = fun β => ∑ v ∈ hy.toFinset, (y.step ⁻¹' {v}).indicator (fun _ => g v) β := by
    funext β
    rw [Finset.sum_eq_single (y.step β) (fun v _ core_arithmetic_eq_lem_15176 => indicator_of_notMem (fun h => core_arithmetic_eq_lem_15176 h.symm) _)
      (fun h => absurd (hy.mem_toFinset.2 (mem_range_self β)) h),
      indicator_of_mem (show β ∈ y.step ⁻¹' {y.step β} from rfl)]
  rw [e]
  refine Finset.measurable_sum _ fun v _ => measurable_const.indicator (Set.OrdConnected.measurableSet ⟨?_⟩)
  intro a (ha : y.step a = v) b (hb : y.step b = v) c hc
  exact le_antisymm ((y.anti hc.1).trans_eq ha) (hb.symm.trans_le (y.anti hc.2))

theorem integrable_eq_lem_216 (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.IsConvexMeasureEqZeroPred24 y n) := by
  obtain ⟨R, hR, lo, hi⟩ := (convex_measure_eq_lem_3180 hy).convex_measure_exists_lem_244
  have measurable_exp_eq_of_cont_lem_2 : Measurable (P.IsConvexMeasureEqZeroPred24 y n) := (measurable_sum_mem_lem_2 hy fun v => T.convexMeasureDef_562 (P.IsPolynomialRingsExistsPred102 v) n).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have IsMvpolyPolyCardExistsPred10 : ∀ β, ‖P.IsConvexMeasureEqZeroPred24 y n β‖ ≤ ∑ v ∈ hy.toFinset, |T.convexMeasureDef_562 (P.IsPolynomialRingsExistsPred102 v) n| + |T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n| := fun β => by
    have h₁ := Finset.single_le_sum (f := fun v => |T.convexMeasureDef_562 (P.IsPolynomialRingsExistsPred102 v) n|) (fun _ _ => abs_nonneg _)
      (hy.mem_toFinset.2 (mem_range_self β))
    have h₂ : |(if β < 0 then T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n else 0)| ≤ |T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n| := by
      split_ifs <;> simp
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  refine (Measure.integrableOn_of_bounded (s := Icc (-R) R) measure_Icc_lt_top.ne measurable_exp_eq_of_cont_lem_2.aestronglyMeasurable
    (Eventually.of_forall IsMvpolyPolyCardExistsPred10)).integrable_of_forall_notMem_eq_zero fun β hβ => ?_
  rcases not_and_or.1 hβ with h | h
  · exact convex_measure_eq_zero_lem_430 hn (.inl ⟨by linarith, lo β (by linarith)⟩)
  · exact convex_measure_eq_zero_lem_430 hn (.inr ⟨by linarith, hi β (by linarith)⟩)

private def mvpoly_poly_det_exists_lem_2 (F H : T.toConvexMeasureNs1682.X) (β : ℝ) : ℝ :=
  val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt) - val ((Chain2.o : T.toConvexMeasureNs1682.X).pt ⊓ ConvexMeasureNs1242.shift β F.pt) -
    if 0 < β then val H.pt - val (Chain2.o : T.toConvexMeasureNs1682.X).pt else 0

private theorem measurable_eq_lem_186 (F H : T.toConvexMeasureNs1682.X) : Measurable (mvpoly_poly_det_exists_lem_2 F H) := by
  have m : ∀ A : T.toConvexMeasureNs1682.X, Measurable fun β => val (A.pt ⊓ ConvexMeasureNs1242.shift β F.pt) := fun A =>
    (show Monotone fun β => val (A.pt ⊓ ConvexMeasureNs1242.shift β F.pt) from
      fun a b h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_left _ (F.mono_eq_lem_100 h))).measurable
  exact ((m H).sub (m _)).sub (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem abs_le_lem_454 (F H : T.toConvexMeasureNs1682.X) (β : ℝ) : |mvpoly_poly_det_exists_lem_2 F H β| ≤ 2 * dist H Chain2.o := by
  have d := Chain2.cont_le_lem_22 H Chain2.o
  rw [card_eq_lem_390, Real.sqrt_one, one_mul] at d
  have a₁ := abs_le.1 (((ConvexMeasureNs2062.abs_le_lem_772 _ _).trans (ConvexMeasureNs2062.mono_le_lem_122 _ _ _)).trans d :
    |val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt) - val ((Chain2.o : T.toConvexMeasureNs1682.X).pt ⊓ ConvexMeasureNs1242.shift β F.pt)| ≤ _)
  have a₂ := abs_le.1 ((ConvexMeasureNs2062.abs_le_lem_772 H.pt (Chain2.o : T.toConvexMeasureNs1682.X).pt).trans d)
  rw [mvpoly_poly_det_exists_lem_2]
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem integral_eq_lem_42 (h₀ : γ 0 = Chain2.o) (H : T.toConvexMeasureNs1682.X) {t : ℝ≥0} (ht : 0 < t) :
    CoreArithmeticNs176.tendstoDef_14 γ H t = ∫ a, mvpoly_poly_det_exists_lem_2 (γ t) H (-t * a) := by
  have e : (dist (γ t) Chain2.o ^ 2 - dist (γ t) H ^ 2) / 2 = ∫ β, mvpoly_poly_det_exists_lem_2 (γ t) H β :=
    Chain2.integral_lt_lem_12 (γ t) H Chain2.o
  have ht' : (0 : ℝ) < t := ht
  rw [Measure.integral_comp_mul_left (mvpoly_poly_det_exists_lem_2 (γ t) H), ← e, CoreArithmeticNs176.tendstoDef_14, h₀, dist_comm Chain2.o, dist_comm H,
    smul_eq_mul, abs_inv, abs_neg, abs_of_pos ht']
  field_simp

private theorem convex_measure_eq_lem_534 (A F : T.toConvexMeasureNs1682.X) (r : ℝ) :
    val (A.pt ⊓ ConvexMeasureNs1242.shift r F.pt) = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (A.pt.1 ⊓ T.tensorPower (-r) F.pt.1) := by
  rw [← convex_measure_eq_lem_2992]
  rfl

private theorem convex_measure_eq_lem_4336 (hy : (range y.step).Finite) (h : P.ConvexMeasureNs2106 (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    {H : T.toConvexMeasureNs1682.X} (hφ : 0 ≤ φ) (hb : T.Bounded2 H.pt.1 φ) {a : ℝ}
    (e₁ : y.step (a - φ / ξ) = y.step a) (e₂ : y.step (a + φ / ξ) = y.step a) :
    mvpoly_poly_det_exists_lem_2 F H (-ξ * a) = P.IsConvexMeasureEqZeroPred24 y H.pt.1 a := by
  have hs : ConvexMeasureNs504 (ξ • y).step := convex_measure_eq_lem_3180 (abs_eq_lem_826 hy ξ)
  have h_step_hyp_30254 : (0 : ℝ) < ξ := hξ
  have st : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [convex_measure_eq_lem_7182 hξ.ne' y]
    congr 1
    field_simp
    ring
  have key := (h.tensorPower hs (-(ξ * a))).convex_measure_eq_lem_5196 (hs.core_arithmetic_prop_lem_12 _) H.pt.2 hφ hb
    (by rw [st, st, neg_div, ← sub_eq_add_neg, e₁, e₂])
  rw [st, e₂, neg_neg] at key
  have core_arithmetic_eq_lem_15176 : val (Chain2.o : T.toConvexMeasureNs1682.X).pt = 0 := ConvexMeasureNs1242.log_card_sum_le_lem_70
  rw [mvpoly_poly_det_exists_lem_2, IsConvexMeasureEqZeroPred24, convex_measure_eq_lem_534, convex_measure_eq_lem_534, convex_measure_eq_lem_6564, core_arithmetic_eq_lem_15176, neg_mul, neg_neg, ← key, sub_zero]
  congr 1
  exact if_congr ⟨fun h => by nlinarith, fun h => by nlinarith⟩ rfl rfl

private theorem integral_eq_lem_38 (hy : (range y.step).Finite) (h : ∀ ξ, P.ConvexMeasureNs2106 (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = Chain2.o) (H : T.toConvexMeasureNs1682.X) (hφ : 0 ≤ φ) (hb : T.Bounded2 H.pt.1 φ) :
    convexMeasureDef_398 γ H = ∫ β, P.IsConvexMeasureEqZeroPred24 y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (convex_measure_eq_lem_3180 hy).convex_measure_exists_lem_244
  refine CoreArithmeticNs176.core_arithmetic_eq_of_tendsto_lem_2 (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun t : ℝ≥0 => fun a => mvpoly_poly_det_exists_lem_2 (γ t) H (-t * a)) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H Chain2.o)
    (.of_forall fun t => ((measurable_eq_lem_186 (γ t) H).comp (measurable_id.const_mul (-(t : ℝ)))).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (integral_eq_lem_42 h₀ H ht).symm
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine .of_forall fun a => ?_
    have small : φ / t ≤ φ := div_le_self hφ (by exact_mod_cast ht)
    have pos : 0 ≤ φ / t := by positivity
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha, Real.norm_eq_abs]
      exact abs_le_lem_454 _ _ _
    rw [indicator_of_notMem ha]
    rcases not_and_or.1 ha with ha | ha
    · rw [convex_measure_eq_lem_4336 hy (h t) (by positivity) hφ hb (by rw [lo _ (by linarith), lo a (by linarith)])
        (by rw [lo _ (by linarith), lo a (by linarith)]), convex_measure_eq_zero_lem_430 H.pt.2 (.inl ⟨by linarith, lo a (by linarith)⟩),
        norm_zero]
    · rw [convex_measure_eq_lem_4336 hy (h t) (by positivity) hφ hb (by rw [hi _ (by linarith), hi a (by linarith)])
        (by rw [hi _ (by linarith), hi a (by linarith)]), convex_measure_eq_zero_lem_430 H.pt.2 (.inr ⟨by linarith, hi a (by linarith)⟩),
        norm_zero]
  · filter_upwards [convex_measure_eventually_lem_144 hy] with a ha
    have lim : Tendsto (fun t : ℝ≥0 => φ / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have l₁ : Tendsto (fun t : ℝ≥0 => a - φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.sub lim
    have l₂ : Tendsto (fun t : ℝ≥0 => a + φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.add lim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with t h₁ h₂ ht
    exact (convex_measure_eq_lem_4336 hy (h t) ht hφ hb h₁ h₂).symm

private theorem integral_eq_of_cont_lem_10 (hy : (range y.step).Finite) :
    Continuous fun H : T.toConvexMeasureNs1682.X => ∫ β, P.IsConvexMeasureEqZeroPred24 y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (convex_measure_eq_lem_3180 hy).convex_measure_exists_lem_244
  refine (LipschitzWith.of_dist_le' (K := 4 * R) fun H H' => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (integrable_eq_lem_216 hy H.pt.2) (integrable_eq_lem_216 hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (f := fun β => P.IsConvexMeasureEqZeroPred24 y H.pt.1 β - P.IsConvexMeasureEqZeroPred24 y H'.pt.1 β)
    (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · rw [indicator_of_mem hβ, Real.norm_eq_abs, IsConvexMeasureEqZeroPred24, IsConvexMeasureEqZeroPred24]
      have a₁ := abs_le.1 (abs_le_lem_84 (P.pure (y.step β)) H H')
      have a₂ := abs_le.1 (abs_le_lem_2374 H H')
      split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [convex_measure_eq_zero_lem_430 H.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩),
        convex_measure_eq_zero_lem_430 H'.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩), sub_zero, norm_zero]
    · rw [convex_measure_eq_zero_lem_430 H.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩),
        convex_measure_eq_zero_lem_430 H'.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩), sub_zero, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring

theorem integral_eq_lem_344 (hy : (range y.step).Finite) (h : ∀ ξ, P.ConvexMeasureNs2106 (ξ • y).step (γ ξ).pt.1)
    (convex_measure_eq_lem_4730 : CoreArithmeticNs1718 γ c) (h₀ : γ 0 = Chain2.o) (H : T.toConvexMeasureNs1682.X) : convexMeasureDef_398 γ H = ∫ β, P.IsConvexMeasureEqZeroPred24 y H.pt.1 β := by
  obtain ⟨tr, matrix_linear_mem_lem_1702, lim, -⟩ := T.tendsto_eq_lem_608 H
  have core_arithmetic_lt_lem_330 : ∀ k : ℕ, T.Bounded2 (tr k).pt.1 k := fun k => by
    rw [matrix_linear_mem_lem_1702 k]
    exact ⟨le_sup_right, sup_le inf_le_right (convex_measure_le_lem_3892 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) convex_measure_le_lem_1412)⟩
  exact tendsto_nhds_unique (((convex_measure_eq_lem_4730.convex_measure_eq_of_cont_lem_12.tendsto H).comp lim).congr fun k =>
    integral_eq_lem_38 hy h h₀ (tr k) (Nat.cast_nonneg k) (core_arithmetic_lt_lem_330 k)) (((integral_eq_of_cont_lem_10 hy).tendsto H).comp lim)

end ConvexMeasureNs744
end Closed2
end PlacedTensorLiouville
