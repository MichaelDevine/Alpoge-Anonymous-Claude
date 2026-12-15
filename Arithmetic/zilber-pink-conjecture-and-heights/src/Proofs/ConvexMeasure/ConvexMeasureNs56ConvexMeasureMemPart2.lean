module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart21
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart59

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs56
open Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem convex_measure_mem_lem_228 (φ : ℝ) : T.tensorPower φ (T.o.pow ι) ∈ T.C ι := T.submodule_lt_lem_10 φ _ convex_measure_le_lem_3976

theorem card_le_lem_38 (s t : ℝ) : T.tensorPower s (T.tensorPower t (T.o.pow ι)) = T.tensorPower (s + t) (T.o.pow ι) :=
  (core_arithmetic_eq_lem_15122 s t convex_measure_le_lem_3976).symm

theorem card_eq_lem_480 {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.tensorPower φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← convex_measure_eq_lem_4098 (-φ) convex_measure_le_lem_3976 (convex_measure_mem_lem_228 φ), card_le_lem_38, neg_add_cancel, convex_measure_mem_lem_46 convex_measure_le_lem_3976,
    show T.tensorPower (-φ) (T.o.pow ι) = _ from T.prop_fld_156 (-φ) ⟨_, T.matrix_mem_lem_52 ι⟩, neg_neg]; exact (T.prop_fld_1018 φ ι h).2

theorem card_le_lem_1204 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.tensorPower φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.convex_measure_le_lem_2076 ho _).trans (card_eq_lem_480 h).le

theorem core_arithmetic_ne_lem_116 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.tensorPower φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (card_le_lem_1204 ho h)

theorem convex_measure_eq_lem_1802 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.coeffAbsSumDef S φ) = T.rel S (T.tensorPower φ (T.o.pow ι)) :=
  ENNReal.ofReal_toReal (core_arithmetic_ne_lem_116 ho h)

theorem convex_measure_le_lem_4006 (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.coeffAbsSumDef S φ := ENNReal.toReal_nonneg

theorem core_arithmetic_le_lem_2394 (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.coeffAbsSumDef S φ ≤ T.coeffAbsSumDef S' φ :=
  ENNReal.toReal_mono (core_arithmetic_ne_lem_116 ho h) (T.convex_measure_le_lem_2076 le _)

private theorem convex_measure_le_lem_4140 (S : T.Sub ι) {Q Q' : T.Sub ι} (h : Q' ≤ Q) :
    T.rel S Q' = T.rel S Q + T.rel (S ⊓ Q) Q' := by
  rw [← T.prop_fld_2318 S Q', T.rel_add (inf_le_inf_left S h) inf_le_left, T.prop_fld_2318]; congr 1
  exact T.matrix_linear_le_lem_34 (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)))

theorem convex_measure_eq_lem_1932 (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.tensorPower φ (T.o.pow ι)) = T.rel S (T.coreArithmeticDef_804 φ B) + T.rel B (T.tensorPower φ (T.o.pow ι)) := by
  rw [convex_measure_le_lem_4140 S (le_sup_right : T.tensorPower φ (T.o.pow ι) ≤ T.coreArithmeticDef_804 φ B)]; congr 1
  rw [inf_comm, sup_inf_assoc_of_le _ le, sup_comm, T.core_arithmetic_le_lem_3660 inf_le_left]

def convexMeasureDef_4 (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.tensorPower φ (T.o.pow ι)) (T.tensorPower (φ + ϑ) (T.o.pow ι))

theorem convex_measure_eq_lem_2136 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.tensorPower (φ + ϑ) (T.o.pow ι)) = T.rel S (T.tensorPower φ (T.o.pow ι)) + convexMeasureDef_4 S φ ϑ :=
  convex_measure_le_lem_4140 S (convex_measure_le_lem_3892 (le_add_of_nonneg_right h) convex_measure_le_lem_3976)

theorem card_ne_lem_34 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : convexMeasureDef_4 S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  unfold convexMeasureDef_4; refine (T.convex_measure_le_lem_2076 inf_le_right _).trans (le_of_eq ?_)
  rw [← card_le_lem_38, convex_measure_eq_lem_4098 φ convex_measure_le_lem_3976 (convex_measure_mem_lem_228 ϑ), card_eq_lem_480 h]

theorem convex_measure_ne_lem_94 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : convexMeasureDef_4 S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (card_ne_lem_34 S φ h)

theorem convex_measure_eq_lem_7174 (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (val_fld_2606 : 0 ≤ ϑ) :
    T.coeffAbsSumDef S (φ + ϑ) - T.coeffAbsSumDef S φ = (convexMeasureDef_4 S φ ϑ).toReal := by
  unfold Closed2.coeffAbsSumDef
  rw [convex_measure_eq_lem_2136 S φ val_fld_2606, ENNReal.toReal_add (core_arithmetic_ne_lem_116 ho hφ) (convex_measure_ne_lem_94 S φ val_fld_2606), add_sub_cancel_left]

theorem convex_measure_le_lem_2396 (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : convexMeasureDef_4 S φ ϑ ≤ convexMeasureDef_4 S (δ + φ) ϑ := by
  unfold convexMeasureDef_4
  rw [← convex_measure_eq_lem_4098 δ ((T.C ι).inf_mem hS (convex_measure_mem_lem_228 φ)) (convex_measure_mem_lem_228 _), card_le_lem_38, convex_measure_eq_lem_2640 δ hS (convex_measure_mem_lem_228 φ),
    card_le_lem_38, ← add_assoc]; exact T.convex_measure_le_lem_2076 (inf_le_inf_right _ (T.polynomial_rings_le_lem_388 δ hδ S hS)) _

theorem convex_measure_eq_lem_2054 (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    convexMeasureDef_4 S φ ϑ = T.rel (T.o.pow ι ⊓ T.tensorPower (-φ) S) (T.tensorPower ϑ (T.o.pow ι)) := by
  unfold convexMeasureDef_4
  rw [← convex_measure_eq_lem_4098 (-φ) ((T.C ι).inf_mem hS (convex_measure_mem_lem_228 φ)) (convex_measure_mem_lem_228 _), convex_measure_eq_lem_2640 (-φ) hS (convex_measure_mem_lem_228 φ),
    card_le_lem_38, card_le_lem_38, neg_add_cancel, neg_add_cancel_left, convex_measure_mem_lem_46 convex_measure_le_lem_3976, inf_comm]

private theorem card_le_lem_354 (ho : S ≤ T.o.pow ι) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ T.coeffAbsSumDef S y - T.coeffAbsSumDef S x ∧ T.coeffAbsSumDef S y - T.coeffAbsSumDef S x ≤ (y - x) * Fintype.card ι := by
  have e := convex_measure_eq_lem_7174 ho hx (sub_nonneg.2 hxy)
  rw [add_sub_cancel] at e
  rw [e]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.2 hxy) (Nat.cast_nonneg _))
    (card_ne_lem_34 S x (sub_nonneg.2 hxy))⟩

theorem cont_card_abs_eq_lem (ho : S ≤ T.o.pow ι) : ContinuousOn (T.coeffAbsSumDef S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (Fintype.card ι : NNReal)) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
  rcases le_total x y with h | h
  · have := card_le_lem_354 ho hx h; rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith [this.1, this.2]
  · have := card_le_lem_354 ho hy h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg this.1]
    linarith [this.2]

theorem convex_le_lem_4 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.coeffAbsSumDef S) :=
  convex_prop_of_cont_lem (cont_card_abs_eq_lem ho) fun c h h₀ h₁ => by
  have e₁ := convex_measure_eq_lem_7174 ho h₁ h₀
  have e₂ := convex_measure_eq_lem_7174 ho (h₁.trans (sub_le_self c h₀)) h₀
  have m := convex_measure_le_lem_2396 hS (c - h) h h₀
  rw [sub_add_cancel] at e₁
  rw [add_sub_cancel] at m
  linarith [ENNReal.toReal_mono (convex_measure_ne_lem_94 S c h₀) m]

theorem tendsto_eq_lem_556 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => convexMeasureDef_4 S φ t) atTop (𝓝 (T.rel S (T.tensorPower t S))) := by
  refine ((tendsto_eq_lem_586 hS (T.submodule_lt_lem_10 t S hS)).comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ
  have e := convex_measure_eq_lem_1932 (T.polynomial_rings_le_lem_388 t ht S hS) (φ + t)
  rw [convex_measure_eq_lem_2136 S φ ht, add_comm φ t, ← card_le_lem_38, convex_measure_eq_lem_4098 t hS (convex_measure_mem_lem_228 φ)] at e
  show T.rel (T.coreArithmeticDef_804 (φ + t) S) (T.coreArithmeticDef_804 (φ + t) (T.tensorPower t S)) = _
  rw [(ENNReal.add_right_inj (core_arithmetic_ne_lem_116 ho hφ)).1 (e.trans (add_comm _ _)), add_comm]
  simp only [Closed2.coreArithmeticDef_804]; rw [sup_comm S, T.core_arithmetic_le_lem_3660 le_sup_right]

private theorem convex_measure_le_lem_1946 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) (φ : ℝ) :
    convexMeasureDef_4 S φ t ≤ T.rel S (T.tensorPower t S) :=
  ge_of_tendsto ((tendsto_eq_lem_556 hS ho ht).comp (tendsto_atTop_add_const_right _ φ tendsto_id))
    ((eventually_ge_atTop 0).mono fun _ hδ => convex_measure_le_lem_2396 hS φ t hδ)

theorem convex_measure_ne_lem_98 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.tensorPower t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_eq_lem_556 hS ho ht) fun φ => card_ne_lem_34 S φ ht)

variable (T) in
def rho (S : T.Sub ι) : ℝ := (T.rel S (T.tensorPower 1 S)).toReal

theorem convex_measure_le_lem_266 (S : T.Sub ι) : 0 ≤ rho T S := ENNReal.toReal_nonneg

theorem convex_measure_eq_lem_5016 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.tensorPower t S) = ENNReal.ofReal (t * rho T S) := by
  have add : ∀ a b, 0 ≤ a → 0 ≤ b → T.rel S (T.tensorPower (a + b) S) = T.rel S (T.tensorPower a S) + T.rel S (T.tensorPower b S) :=
    fun a b ha hb => by
      rw [core_arithmetic_eq_lem_15122 a b hS, T.rel_add ((submodule_abs_le_lem_32 a (T.submodule_lt_lem_10 b S hS) hS).2 (T.polynomial_rings_le_lem_388 b hb S hS)) (T.polynomial_rings_le_lem_388 a ha S hS),
        convex_measure_eq_lem_4098 a hS (T.submodule_lt_lem_10 b S hS)]
  have := convex_measure_eq_lem_1488 (l := fun a => (T.rel S (T.tensorPower a S)).toReal) (fun a b ha hb => by
    simp only [add a b ha hb, ENNReal.toReal_add (convex_measure_ne_lem_98 hS ho ha) (convex_measure_ne_lem_98 hS ho hb)])
    (fun _ _ => ENNReal.toReal_nonneg) ht
  rw [← ENNReal.ofReal_toReal (convex_measure_ne_lem_98 hS ho ht)]; exact congrArg ENNReal.ofReal this

theorem tendsto_eq_lem_44 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.coeffAbsSumDef S (φ + t) - T.coeffAbsSumDef S φ) atTop (𝓝 (t * rho T S)) := by
  have h := (ENNReal.tendsto_toReal (convex_measure_ne_lem_98 hS ho ht)).comp (tendsto_eq_lem_556 hS ho ht)
  rw [convex_measure_eq_lem_5016 hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (convex_measure_le_lem_266 S))] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (convex_measure_eq_lem_7174 ho hφ ht).symm)

theorem tendsto_eq_lem_474 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.coeffAbsSumDef S φ / φ) atTop (𝓝 (rho T S)) := by
  refine tendsto_eq_of_convex_lem (convex_le_lem_4 hS ho) (convex_measure_le_lem_4006 S) (fun x hx => ?_)
    (by simpa only [one_mul] using tendsto_eq_lem_44 hS ho zero_le_one)
  have z : T.coeffAbsSumDef S 0 = 0 := by rw [Closed2.coeffAbsSumDef, convex_measure_mem_lem_46 convex_measure_le_lem_3976, T.convex_measure_eq_zero_lem_766 ho, ENNReal.toReal_zero]
  have e := convex_measure_eq_lem_7174 ho le_rfl hx
  rw [zero_add, z, sub_zero] at e
  rw [e, ← ENNReal.toReal_ofReal (mul_nonneg hx (convex_measure_le_lem_266 S)), ← convex_measure_eq_lem_5016 hS ho hx]
  exact ENNReal.toReal_mono (convex_measure_ne_lem_98 hS ho hx) (convex_measure_le_lem_1946 hS ho hx 0)

theorem convex_measure_le_lem_1862 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : rho T S ≤ rho T S' :=
  le_of_tendsto_of_tendsto (tendsto_eq_lem_474 hS (le.trans ho)) (tendsto_eq_lem_474 hS' ho)
    ((eventually_gt_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (core_arithmetic_le_lem_2394 ho le hφ.le) hφ.le)

theorem convex_measure_eq_lem_4242 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    rho T (S ⊔ S') + rho T (S ⊓ S') = rho T S + rho T S' := by
  have e := T.core_arithmetic_eq_lem_17832 (T.polynomial_rings_le_lem_388 1 zero_le_one S hS) (T.polynomial_rings_le_lem_388 1 zero_le_one S' hS')
  rw [← convex_measure_eq_lem_2176 1 hS hS', ← convex_measure_eq_lem_2640 1 hS hS'] at e
  unfold rho
  rw [← ENNReal.toReal_add (convex_measure_ne_lem_98 ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (convex_measure_ne_lem_98 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one), ← e,
    ENNReal.toReal_add (convex_measure_ne_lem_98 hS ho zero_le_one) (convex_measure_ne_lem_98 hS' ho' zero_le_one)]

theorem core_arithmetic_le_of_matrix_lem_12 (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (CoreArithmeticNs170.Sub.matrix_le_lem_6 g ho).trans (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 g _)

theorem matrix_le_lem_106 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥ ∈ T.C ι :=
  T.convex_measure_prop_of_matrix_lem_4 g S hS ⊥ (T.bot_mem' κ)

theorem convex_measure_eq_of_matrix_lem_120 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    rho T S = rho T (S.map g) + rho T (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥) := by
  have k : T.rel (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥) (T.tensorPower 1 S) = T.rel (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥) (T.tensorPower 1 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥)) := by
    rw [convex_measure_eq_of_matrix_lem_60 1 g hS (T.bot_mem' κ), convex_measure_mem_lem_446]
    exact T.matrix_linear_le_lem_34 (le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left))
  unfold rho
  rw [T.core_arithmetic_eq_of_matrix_lem_782 g (T.polynomial_rings_le_lem_388 1 zero_le_one S hS), ← convex_measure_eq_of_matrix_lem_154 1 g hS, k,
    ENNReal.toReal_add (convex_measure_ne_lem_98 (T.matrix_mem_fld_2 g S hS) (core_arithmetic_le_of_matrix_lem_12 g ho) zero_le_one)
      (convex_measure_ne_lem_98 (matrix_le_lem_106 g hS) (inf_le_left.trans ho) zero_le_one)]

theorem convex_measure_eq_lem_1364 (h : T.ConvexMeasureNs26 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.tensorPower t (T.o.pow ι)) = T.rel S (T.tensorPower t S) := by rw [← T.prop_fld_2318, h.2.2 t ht]

theorem convex_measure_le_lem_392 (h : T.ConvexMeasureNs26 S) : T.artinGaloisDef_56 S = rho T S := by unfold rho Closed2.artinGaloisDef_56; rw [convex_measure_eq_lem_1364 h zero_le_one]

theorem convex_measure_eq_lem_3168 (h : T.ConvexMeasureNs26 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.tensorPower t S) = ENNReal.ofReal (t * T.artinGaloisDef_56 S) := by rw [convex_measure_eq_lem_5016 h.1 h.2.1 ht, convex_measure_le_lem_392 h]

end PlacedTensorLiouville.ConvexMeasureNs56
