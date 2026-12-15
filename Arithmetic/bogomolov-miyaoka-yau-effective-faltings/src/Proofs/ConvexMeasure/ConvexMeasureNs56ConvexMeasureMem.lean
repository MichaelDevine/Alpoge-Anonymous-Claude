module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart8
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart8
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart28

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs56
open Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem convex_measure_mem_lem_228 (φ : ℝ) : T.tensorPower φ (T.o.pow ι) ∈ T.C ι := T.submodule_lt_lem_10 φ _ convex_measure_le_lem_3976

theorem card_le_lem_38 (s t : ℝ) : T.tensorPower s (T.tensorPower t (T.o.pow ι)) = T.tensorPower (s + t) (T.o.pow ι) := (core_arithmetic_eq_lem_15122 s t convex_measure_le_lem_3976).symm

theorem card_eq_lem_480 {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.tensorPower φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← convex_measure_eq_lem_4098 (-φ) convex_measure_le_lem_3976 (convex_measure_mem_lem_228 φ), card_le_lem_38, neg_add_cancel, convex_measure_mem_lem_46 convex_measure_le_lem_3976,
    T.prop_fld_156 (-φ) ⟨_, T.matrix_mem_lem_52 ι⟩, neg_neg]
  exact (T.prop_fld_1018 φ ι h).2

theorem card_le_lem_1204 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.tensorPower φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.convex_measure_le_lem_2076 ho _).trans (card_eq_lem_480 h).le

theorem core_arithmetic_ne_lem_116 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.tensorPower φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (card_le_lem_1204 ho h)

theorem convex_measure_eq_lem_1802 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.coeffAbsSumDef S φ) = T.rel S (T.tensorPower φ (T.o.pow ι)) := ENNReal.ofReal_toReal (core_arithmetic_ne_lem_116 ho h)

theorem convex_measure_le_lem_4006 (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.coeffAbsSumDef S φ := ENNReal.toReal_nonneg

theorem core_arithmetic_le_lem_2394 (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.coeffAbsSumDef S φ ≤ T.coeffAbsSumDef S' φ :=
  ENNReal.toReal_mono (core_arithmetic_ne_lem_116 ho h) (T.convex_measure_le_lem_2076 le _)

theorem convex_measure_eq_lem_1932 (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.tensorPower φ (T.o.pow ι)) = T.rel S (T.coreArithmeticDef_804 φ B) + T.rel B (T.tensorPower φ (T.o.pow ι)) := by
  rw [← T.matrix_linear_eq_lem_12718 S, T.rel_add (le_sup_right : _ ≤ T.coreArithmeticDef_804 φ B) (sup_le_sup_right le _), coreArithmeticDef_804, T.matrix_linear_eq_lem_12718,
    sup_comm S, T.core_arithmetic_le_lem_3660 le_sup_right]

def convexMeasureDef_4 (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.tensorPower φ (T.o.pow ι)) (T.tensorPower (φ + ϑ) (T.o.pow ι))

theorem convex_measure_eq_lem_2136 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.tensorPower (φ + ϑ) (T.o.pow ι)) = T.rel S (T.tensorPower φ (T.o.pow ι)) + convexMeasureDef_4 S φ ϑ := by
  have le : T.tensorPower (φ + ϑ) (T.o.pow ι) ≤ T.tensorPower φ (T.o.pow ι) := convex_measure_le_lem_3892 (le_add_of_nonneg_right h) convex_measure_le_lem_3976
  rw [← T.prop_fld_2318, T.rel_add (inf_le_inf_left S le) inf_le_left, T.prop_fld_2318, convexMeasureDef_4]
  congr 1
  exact T.matrix_linear_le_lem_34 (by rw [← inf_assoc, inf_right_comm S _ S, inf_idem])

theorem card_ne_lem_34 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : convexMeasureDef_4 S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  refine (T.convex_measure_le_lem_2076 inf_le_right _).trans_eq ?_
  rw [← card_le_lem_38, convex_measure_eq_lem_4098 φ convex_measure_le_lem_3976 (convex_measure_mem_lem_228 ϑ), card_eq_lem_480 h]

theorem convex_measure_ne_lem_94 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : convexMeasureDef_4 S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (card_ne_lem_34 S φ h)

theorem convex_measure_eq_lem_7174 (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (val_fld_2606 : 0 ≤ ϑ) :
    T.coeffAbsSumDef S (φ + ϑ) - T.coeffAbsSumDef S φ = (convexMeasureDef_4 S φ ϑ).toReal := by
  rw [coeffAbsSumDef, convex_measure_eq_lem_2136 S φ val_fld_2606, ENNReal.toReal_add (core_arithmetic_ne_lem_116 ho hφ) (convex_measure_ne_lem_94 S φ val_fld_2606), coeffAbsSumDef,
    add_sub_cancel_left]

theorem convex_measure_le_lem_2396 (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : convexMeasureDef_4 S φ ϑ ≤ convexMeasureDef_4 S (δ + φ) ϑ := by
  rw [convexMeasureDef_4, convexMeasureDef_4, ← convex_measure_eq_lem_4098 δ ((T.C ι).inf_mem hS (convex_measure_mem_lem_228 φ)) (convex_measure_mem_lem_228 _), convex_measure_eq_lem_2640 δ hS (convex_measure_mem_lem_228 φ),
    card_le_lem_38, card_le_lem_38, add_assoc]
  exact T.convex_measure_le_lem_2076 (inf_le_inf_right _ (T.polynomial_rings_le_lem_388 δ hδ S hS)) _

theorem convex_measure_eq_lem_2054 (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    convexMeasureDef_4 S φ ϑ = T.rel (T.o.pow ι ⊓ T.tensorPower (-φ) S) (T.tensorPower ϑ (T.o.pow ι)) := by
  have hφ := T.submodule_lt_lem_10 (-φ) S hS
  rw [← convex_measure_eq_lem_4098 φ ((T.C ι).inf_mem convex_measure_le_lem_3976 hφ) (convex_measure_mem_lem_228 _), convex_measure_eq_lem_2640 φ convex_measure_le_lem_3976 hφ, ← core_arithmetic_eq_lem_15122 _ _ hS,
    add_neg_cancel, convex_measure_mem_lem_46 hS, card_le_lem_38, inf_comm, convexMeasureDef_4]

theorem cont_card_abs_eq_lem (ho : S ≤ T.o.pow ι) : ContinuousOn (T.coeffAbsSumDef S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_le_add_mul (Fintype.card ι) fun x hx y hy => ?_).continuousOn
  rcases le_total x y with h | h
  · have := convex_measure_eq_lem_7174 ho hx (sub_nonneg.2 h)
    rw [add_sub_cancel] at this
    have h₁ : 0 ≤ ((Fintype.card ι : NNReal) : ℝ) * dist x y := by positivity
    linarith [ENNReal.toReal_nonneg (a := convexMeasureDef_4 S x (y - x))]
  · have := convex_measure_eq_lem_7174 ho hy (sub_nonneg.2 h)
    have h₁ := ENNReal.toReal_le_of_le_ofReal (by positivity [sub_nonneg.2 h]) (card_ne_lem_34 S y (sub_nonneg.2 h))
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), NNReal.coe_natCast]
    linarith

theorem convex_le_lem_4 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.coeffAbsSumDef S) := by
  refine convex_prop_of_cont_lem (cont_card_abs_eq_lem ho) fun c h h₀ hc => ?_
  have h₁ := convex_measure_eq_lem_7174 ho hc h₀
  have h₂ := convex_measure_eq_lem_7174 ho (show 0 ≤ c by linarith) h₀
  have h₃ := ENNReal.toReal_mono (convex_measure_ne_lem_94 S _ h₀) (convex_measure_le_lem_2396 hS (c - h) h h₀)
  rw [add_sub_cancel] at h₃
  rw [sub_add_cancel] at h₁
  linarith

theorem tendsto_eq_lem_556 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => convexMeasureDef_4 S φ t) atTop (𝓝 (T.rel S (T.tensorPower t S))) := by
  have lim := (tendsto_eq_lem_586 hS (T.submodule_lt_lem_10 t S hS)).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  refine lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have e := convex_measure_eq_lem_1932 (T.polynomial_rings_le_lem_388 t ht S hS) (φ + t)
  rw [convex_measure_eq_lem_2136 S φ ht, add_comm φ t, ← card_le_lem_38, convex_measure_eq_lem_4098 t hS (convex_measure_mem_lem_228 φ), add_comm] at e
  change T.rel (T.coreArithmeticDef_804 (φ + t) S) (T.coreArithmeticDef_804 (φ + t) (T.tensorPower t S)) = convexMeasureDef_4 S φ t
  rw [(ENNReal.add_left_inj (core_arithmetic_ne_lem_116 ho hφ)).1 e, add_comm φ t, coreArithmeticDef_804, sup_comm, coreArithmeticDef_804,
    T.core_arithmetic_le_lem_3660 le_sup_right]

theorem convex_measure_ne_lem_98 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.tensorPower t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_eq_lem_556 hS ho ht) fun φ => card_ne_lem_34 S φ ht)

variable (T) in
def rho (S : T.Sub ι) : ℝ := (T.rel S (T.tensorPower 1 S)).toReal

theorem convex_measure_le_lem_266 (S : T.Sub ι) : 0 ≤ rho T S := ENNReal.toReal_nonneg

theorem convex_measure_eq_lem_5016 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.tensorPower t S) = ENNReal.ofReal (t * rho T S) := by
  have lin := convex_measure_eq_lem_1488 (l := fun a => (T.rel S (T.tensorPower a S)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) ht
  · rw [rho, ← lin, ENNReal.ofReal_toReal (convex_measure_ne_lem_98 hS ho ht)]
  · rw [← ENNReal.toReal_add (convex_measure_ne_lem_98 hS ho ha) (convex_measure_ne_lem_98 hS ho hb),
      T.rel_add (convex_measure_le_lem_3892 (le_add_of_nonneg_right hb) hS) (T.polynomial_rings_le_lem_388 a ha S hS), core_arithmetic_eq_lem_15122 a b hS,
      convex_measure_eq_lem_4098 a hS (T.submodule_lt_lem_10 b S hS)]

theorem tendsto_eq_lem_44 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.coeffAbsSumDef S (φ + t) - T.coeffAbsSumDef S φ) atTop (𝓝 (t * rho T S)) := by
  have lim := (ENNReal.tendsto_toReal (convex_measure_ne_lem_98 hS ho ht)).comp (tendsto_eq_lem_556 hS ho ht)
  rw [convex_measure_eq_lem_5016 hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (convex_measure_le_lem_266 S))] at lim
  exact lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (convex_measure_eq_lem_7174 ho hφ ht).symm)

theorem tendsto_eq_lem_474 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.coeffAbsSumDef S φ / φ) atTop (𝓝 (rho T S)) := by
  refine tendsto_eq_of_convex_lem (convex_le_lem_4 hS ho) (convex_measure_le_lem_4006 S) (fun φ hφ => ?_)
    (by simpa using tendsto_eq_lem_44 hS ho zero_le_one)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hφ (convex_measure_le_lem_266 S)) ?_
  rw [← convex_measure_eq_lem_5016 hS ho hφ]
  exact T.convex_measure_le_lem_3936 S ((submodule_abs_le_lem_32 φ hS convex_measure_le_lem_3976).2 ho)

theorem convex_measure_le_lem_1862 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : rho T S ≤ rho T S' :=
  le_of_tendsto_of_tendsto (tendsto_eq_lem_474 hS (le.trans ho)) (tendsto_eq_lem_474 hS' ho)
    ((eventually_ge_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (core_arithmetic_le_lem_2394 ho le hφ) hφ)

theorem convex_measure_eq_lem_4242 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    rho T (S ⊔ S') + rho T (S ⊓ S') = rho T S + rho T S' := by
  have e := T.core_arithmetic_eq_lem_17832 (T.polynomial_rings_le_lem_388 1 zero_le_one S hS) (T.polynomial_rings_le_lem_388 1 zero_le_one S' hS')
  rw [← convex_measure_eq_lem_2176 1 hS hS', ← convex_measure_eq_lem_2640 1 hS hS'] at e
  rw [rho, rho, rho, rho, ← ENNReal.toReal_add (convex_measure_ne_lem_98 hS ho zero_le_one)
    (convex_measure_ne_lem_98 hS' ho' zero_le_one), e, ENNReal.toReal_add
    (convex_measure_ne_lem_98 ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (convex_measure_ne_lem_98 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one)]

theorem core_arithmetic_le_of_matrix_lem_12 (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (CoreArithmeticNs170.Sub.matrix_le_lem_6 g ho).trans (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 g _)

theorem matrix_le_lem_106 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥ ∈ T.C ι :=
  T.convex_measure_prop_of_matrix_lem_4 g S hS ⊥ (T.bot_mem' κ)

theorem convex_measure_eq_of_matrix_lem_120 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    rho T S = rho T (S.map g) + rho T (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥) := by
  have e : T.rel (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥) (T.tensorPower 1 S) =
      T.rel (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥) (T.tensorPower 1 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥)) := by
    rw [convex_measure_eq_of_matrix_lem_60 1 g hS (T.bot_mem' κ), convex_measure_mem_lem_446]
    exact T.matrix_linear_le_lem_34 (by rw [inf_comm (T.tensorPower 1 S), ← inf_assoc, inf_right_idem])
  rw [rho, T.core_arithmetic_eq_of_matrix_lem_782 g (T.polynomial_rings_le_lem_388 1 zero_le_one S hS), e, ← convex_measure_eq_of_matrix_lem_154 1 g hS, ENNReal.toReal_add
    (convex_measure_ne_lem_98 (T.matrix_mem_fld_2 g S hS) (core_arithmetic_le_of_matrix_lem_12 g ho) zero_le_one)
    (convex_measure_ne_lem_98 (matrix_le_lem_106 g hS) (inf_le_left.trans ho) zero_le_one), rho, rho]

theorem convex_measure_eq_lem_1364 (h : T.ConvexMeasureNs26 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.tensorPower t (T.o.pow ι)) = T.rel S (T.tensorPower t S) := by rw [← h.2.2 t ht, T.prop_fld_2318]

theorem convex_measure_le_lem_392 (h : T.ConvexMeasureNs26 S) : T.artinGaloisDef_56 S = rho T S := by rw [artinGaloisDef_56, convex_measure_eq_lem_1364 h zero_le_one, rho]

theorem convex_measure_eq_lem_3168 (h : T.ConvexMeasureNs26 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.tensorPower t S) = ENNReal.ofReal (t * T.artinGaloisDef_56 S) := by rw [convex_measure_eq_lem_5016 h.1 h.2.1 ht, convex_measure_le_lem_392 h]

end PlacedTensorLiouville.ConvexMeasureNs56
