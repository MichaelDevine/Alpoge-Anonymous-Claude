module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart50
import Proofs.ConvexMeasure.ConvexMeasureNs1830IntegrableIntegralLePart2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1830
open Chain2 ConvexMeasureNs1242 ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L] (F G H : Chain2 L)

def abelianHeightsDef_4 (β γ : ℝ) : Chain2 L := (F.shift β).convex_measure_prop_lem_8 (G.shift γ)
def term (τ s : ℝ) : Chain2 L := abelianHeightsDef_4 F G (τ * s) (-(1 - τ) * s)
def convex_measure_eq_lem_2594 (τ a δ : ℝ) : ℕ → Chain2 L
  | 0 => term F G τ a
  | k + 1 => (convex_measure_eq_lem_2594 τ a δ k).abs_eq_lem_14 (term F G τ (a + (k + 1) * δ))
def core_arithmetic_prop_lem_2 (s : ℝ) : ℝ := ((F.shift s).convex_measure_prop_lem_8 G).convex_measure_eq_lem_7024
def tensorLiouvilleDef_76 (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).convex_measure_prop_lem_8 G) ^ 2 - 2 * (1 - τ) * (s * core_arithmetic_prop_lem_2 F G s - ∫ r in (0:ℝ)..s, core_arithmetic_prop_lem_2 F G r)

theorem convex_measure_eq_lem_1460 (β γ : ℝ) :
    (abelianHeightsDef_4 F G β γ).pt = ConvexMeasureNs1242.shift β F.pt ⊓ ConvexMeasureNs1242.shift γ G.pt := rfl

theorem convex_measure_eq_lem_672 (β γ : ℝ) : abelianHeightsDef_4 F G β γ = ((F.shift (β - γ)).convex_measure_prop_lem_8 G).shift γ := by
  ext1
  rw [convex_measure_eq_lem_1460, convex_measure_mem_lem_274, convex_measure_eq_lem_3744, convex_measure_mem_lem_274, OrderIso.map_inf, ← ConvexMeasureNs1242.shift_add, add_sub_cancel]

theorem convex_measure_eq_lem_2668 (β γ : ℝ) : dist H (abelianHeightsDef_4 F G β γ) ^ 2 = dist H ((F.shift (β - γ)).convex_measure_prop_lem_8 G) ^ 2 +
    2 * γ * (core_arithmetic_prop_lem_2 F G (β - γ) - H.convex_measure_eq_lem_7024) + γ ^ 2 * rank L := by
  rw [convex_measure_eq_lem_672, dist_comm, Chain2.convex_measure_eq_lem_2162, dist_comm]
  rfl

theorem convex_measure_eq_lem_2822 (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).convex_measure_prop_lem_8 G) ^ 2 -
    2 * (1 - τ) * s * (core_arithmetic_prop_lem_2 F G s - H.convex_measure_eq_lem_7024) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, convex_measure_eq_lem_2668, show τ * s - -(1 - τ) * s = s by ring]
  ring

theorem abs_le_lem_1736 (s : ℝ) : core_arithmetic_prop_lem_2 F G s = G.convex_measure_eq_lem_7024 - coeffAbsSumDef G F s := by
  unfold core_arithmetic_prop_lem_2 Chain2.convex_measure_eq_lem_7024 Chain2.coeffAbsSumDef ConvexMeasureNs2062.rel
  rw [convex_measure_eq_lem_3744, convex_measure_mem_lem_274, inf_comm]
  ring

theorem convex_measure_eq_lem_5918 (r : ℝ) : (F.shift (-r)).convex_measure_prop_lem_8 G = ((G.shift r).convex_measure_prop_lem_8 F).shift (-r) := by
  ext1
  simp only [convex_measure_eq_lem_3744, convex_measure_mem_lem_274, OrderIso.map_inf, ConvexMeasureNs1242.convex_measure_eq_lem_4456, inf_comm]

theorem mono_eq_lem_62 (r : ℝ) : core_arithmetic_prop_lem_2 F G (-r) = core_arithmetic_prop_lem_2 G F r - r * rank L := by
  unfold core_arithmetic_prop_lem_2
  rw [convex_measure_eq_lem_5918, Chain2.card_abs_eq_lem_18]
  ring

theorem cont_mono_eq_lem : Monotone (core_arithmetic_prop_lem_2 F G) := fun _ _ h =>
  ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_right _ (Chain2.mono_eq_lem_100 F h))

theorem cont_eq_lem_256 : Continuous (core_arithmetic_prop_lem_2 F G) :=
  Chain2.cont_eq_lem_156.comp (Chain2.cont_eq_lem_120 F G)

private theorem cont_eq_lem_48 : Continuous fun s => dist H ((F.shift s).convex_measure_prop_lem_8 G) :=
  continuous_const.dist (Chain2.cont_eq_lem_120 F G)

theorem cont_eq_lem_124 (τ : ℝ) : Continuous (tensorLiouvilleDef_76 F G H τ) := by
  have := intervalIntegral.continuous_primitive
    ((cont_eq_lem_256 F G).intervalIntegrable (μ := volume)) 0
  have := cont_eq_lem_48 F G H
  have := cont_eq_lem_256 F G
  unfold tensorLiouvilleDef_76
  fun_prop

theorem cont_eq_lem_62 (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  simp_rw [convex_measure_eq_lem_2822]
  have := cont_eq_lem_48 F G H
  have := cont_eq_lem_256 F G
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem abs_le_lem_538 (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) :
    (term F G τ (a + j * δ)).pt ≤ (convex_measure_eq_lem_2594 F G τ a δ k).pt := by
  induction k with
  | zero => simp [Nat.le_zero.mp h, convex_measure_eq_lem_2594]
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · exact (ih h).trans le_sup_left
    · simp [convex_measure_eq_lem_2594]

theorem convex_measure_le_lem_556 {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (convex_measure_eq_lem_2594 F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [convex_measure_eq_lem_2594] using h 0 le_rfl
  | succ k ih =>
    exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by exact_mod_cast h (k + 1) le_rfl)

include hτ

theorem convex_measure_eq_lem_1224 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (convex_measure_eq_lem_2594 F G τ a δ k).convex_measure_prop_lem_8 (term F G τ (a + (k + 1) * δ)) =
      abelianHeightsDef_4 F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have h0 := hτ.1
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  ext1
  refine le_antisymm (le_inf (inf_le_left.trans (convex_measure_le_lem_556 F G fun j hj =>
    inf_le_left.trans (Chain2.mono_eq_lem_100 F (by gcongr))))
      (inf_le_right.trans inf_le_right)) (le_inf ?_ ?_)
  · exact (inf_le_inf_left _ (Chain2.mono_eq_lem_100 G (by nlinarith [mul_nonneg h1 hδ]))).trans
      (abs_le_lem_538 F G τ a δ le_rfl)
  · exact inf_le_inf_right _ (Chain2.mono_eq_lem_100 F (by nlinarith [mul_nonneg h0 hδ]))

theorem submodule_le_of_witt_mvpoly_lem (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (abelianHeightsDef_4 F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤
      tensorLiouvilleDef_76 F G H τ s - tensorLiouvilleDef_76 F G H τ (s - τ * δ) := by
  have hss : s - τ * δ ≤ s := by nlinarith [mul_nonneg hτ.1 hδ]
  have hc := cont_eq_lem_256 F G
  have hint : (s - (s - τ * δ)) * core_arithmetic_prop_lem_2 F G (s - τ * δ) ≤
      (∫ r in (0:ℝ)..s, core_arithmetic_prop_lem_2 F G r) - ∫ r in (0:ℝ)..(s - τ * δ), core_arithmetic_prop_lem_2 F G r := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    simpa using intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ => core_arithmetic_prop_lem_2 F G (s - τ * δ)) hss
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun r hr => cont_mono_eq_lem F G hr.1)
  rw [convex_measure_eq_lem_2668, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, convex_measure_eq_lem_2822]
  unfold tensorLiouvilleDef_76
  nlinarith [mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hτ.2)]

theorem sum_le_lem_1436 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (convex_measure_eq_lem_2594 F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k,
        (tensorLiouvilleDef_76 F G H τ (a + (j + 1) * δ) - tensorLiouvilleDef_76 F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [convex_measure_eq_lem_2594]
  | succ k ih =>
    have h := Chain2.convex_measure_le_lem_1992 H (convex_measure_eq_lem_2594 F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have := submodule_le_of_witt_mvpoly_lem F G H hτ (a + (k + 1) * δ) hδ
    rw [convex_measure_eq_lem_1224 F G hτ a hδ k] at h
    rw [show a + ((k:ℝ) + 1) * δ - δ = a + k * δ by ring] at this
    rw [Finset.sum_range_succ, convex_measure_eq_lem_2594]
    linarith

theorem abs_le_lem_776 (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  simp only [term, convex_measure_eq_lem_1460]
  refine (core_arithmetic_le_lem_3182 _ _ _).trans ((add_le_add
    ((convex_measure_le_lem_2076 inf_le_left _).trans (Chain2.abs_le_lem_154 F _ _))
    ((convex_measure_le_lem_2076 inf_le_right _).trans (Chain2.abs_le_lem_154 G _ _))).trans ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ.1,
    abs_of_nonneg (sub_nonneg.mpr hτ.2)]
  linarith

omit hτ

theorem combinatorics_graph_eq_lem_4364 (τ c : ℝ) :
    dist H (term F G τ (-c)) ^ 2 + τ * (tensorLiouvilleDef_76 F G H τ c - tensorLiouvilleDef_76 F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).convex_measure_prop_lem_8 F) ^ 2 + τ * dist H ((F.shift c).convex_measure_prop_lem_8 G) ^ 2 -
      τ * (1 - τ) * (2 * (((∫ r in (0:ℝ)..c, coeffAbsSumDef F G r) - c * coeffAbsSumDef F G c) +
        ((∫ r in (0:ℝ)..c, coeffAbsSumDef G F r) - c * coeffAbsSumDef G F c))) := by
  have e : ∀ (X Y : Chain2 L) r, coeffAbsSumDef Y X r = Y.convex_measure_eq_lem_7024 - core_arithmetic_prop_lem_2 X Y r := fun X Y r => by
    rw [abs_le_lem_1736]; ring
  have h_step_hyp_43428 : ∀ X Y : Chain2 L,
      ∫ r in (0:ℝ)..c, coeffAbsSumDef Y X r = c * Y.convex_measure_eq_lem_7024 - ∫ r in (0:ℝ)..c, core_arithmetic_prop_lem_2 X Y r := fun X Y => by
    simp_rw [e X Y]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((cont_eq_lem_256 X Y).intervalIntegrable _ _)]
    simp
  have h_step_hyp_63304 : ∫ r in (0:ℝ)..(-c), core_arithmetic_prop_lem_2 F G r =
      -(∫ r in (0:ℝ)..c, core_arithmetic_prop_lem_2 G F r) + rank L * c ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := c) (fun r => core_arithmetic_prop_lem_2 F G r)
    simp only [mono_eq_lem_62, neg_zero] at h
    rw [intervalIntegral.integral_sub ((cont_eq_lem_256 G F).intervalIntegrable _ _)
      ((continuous_mul_const _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_id,
      intervalIntegral.integral_symm (0:ℝ) (-c)] at h
    linarith
  have hX : dist H ((F.shift (-c)).convex_measure_prop_lem_8 G) ^ 2 =
      dist H ((G.shift c).convex_measure_prop_lem_8 F) ^ 2 - 2 * c * (core_arithmetic_prop_lem_2 G F c - H.convex_measure_eq_lem_7024) + c ^ 2 * rank L := by
    rw [convex_measure_eq_lem_5918, dist_comm, Chain2.convex_measure_eq_lem_2162, dist_comm]
    unfold core_arithmetic_prop_lem_2
    ring
  unfold tensorLiouvilleDef_76
  rw [convex_measure_eq_lem_2822, hX, mono_eq_lem_62, h_step_hyp_63304, h_step_hyp_43428 F G, h_step_hyp_43428 G F, e G F c, e F G c]
  ring

theorem tendsto_eq_lem_582 (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (tensorLiouvilleDef_76 F G H τ c - tensorLiouvilleDef_76 F G H τ (-c)))
      atTop (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  simp_rw [combinatorics_graph_eq_lem_4364]
  have d (X Y : Chain2 L) := ((tendsto_const_nhds (x := H)).dist (Chain2.tendsto_integral_eq_lem_2 X Y)).pow 2
  have i (X Y : Chain2 L) := tendsto_integral_eq_of_integrable_lem_2 (Chain2.integral_eq_lem_276 X Y)
    (Chain2.convex_measure_le_lem_4006 X Y) (Chain2.integrable_eq_lem_38 X Y)
  rw [Chain2.integral_eq_lem_174 F G, integral_add (Chain2.integrable_eq_lem_38 F G) (Chain2.integrable_eq_lem_38 G F)]
  exact ((tendsto_const_nhds.mul (d G F)).add (tendsto_const_nhds.mul (d F G))).sub
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((i F G).add (i G F))))

end PlacedTensorLiouville.ConvexMeasureNs1830
