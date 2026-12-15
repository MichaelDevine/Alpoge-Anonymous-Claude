module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart17
import Proofs.ConvexMeasure.ConvexMeasureNs1830IntegrableIntegralLe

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

theorem convex_measure_eq_lem_1460 (β γ : ℝ) : (abelianHeightsDef_4 F G β γ).pt = ConvexMeasureNs1242.shift β F.pt ⊓ ConvexMeasureNs1242.shift γ G.pt := rfl

theorem convex_measure_eq_lem_672 (β γ : ℝ) : abelianHeightsDef_4 F G β γ = ((F.shift (β - γ)).convex_measure_prop_lem_8 G).shift γ :=
  Chain2.ext (by simp only [convex_measure_eq_lem_1460, convex_measure_mem_lem_274, convex_measure_eq_lem_3744, OrderIso.map_inf, ← shift_add, add_sub_cancel])

theorem convex_measure_eq_lem_2668 (β γ : ℝ) : dist H (abelianHeightsDef_4 F G β γ) ^ 2 = dist H ((F.shift (β - γ)).convex_measure_prop_lem_8 G) ^ 2 +
    2 * γ * (core_arithmetic_prop_lem_2 F G (β - γ) - H.convex_measure_eq_lem_7024) + γ ^ 2 * rank L := by
  rw [convex_measure_eq_lem_672, dist_comm, convex_measure_eq_lem_2162, dist_comm, core_arithmetic_prop_lem_2]

theorem convex_measure_eq_lem_2822 (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).convex_measure_prop_lem_8 G) ^ 2 -
    2 * (1 - τ) * s * (core_arithmetic_prop_lem_2 F G s - H.convex_measure_eq_lem_7024) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, convex_measure_eq_lem_2668, show τ * s - -(1 - τ) * s = s by ring]; ring

theorem abs_le_lem_1736 (s : ℝ) : core_arithmetic_prop_lem_2 F G s = G.convex_measure_eq_lem_7024 - coeffAbsSumDef G F s := by
  simp only [core_arithmetic_prop_lem_2, convex_measure_eq_lem_7024, coeffAbsSumDef, rel, convex_measure_eq_lem_3744, convex_measure_mem_lem_274, inf_comm G.pt, sub_sub_cancel]

theorem convex_measure_eq_lem_5918 (r : ℝ) : (F.shift (-r)).convex_measure_prop_lem_8 G = ((G.shift r).convex_measure_prop_lem_8 F).shift (-r) :=
  Chain2.ext (by simp only [convex_measure_mem_lem_274, convex_measure_eq_lem_3744, OrderIso.map_inf, convex_measure_eq_lem_4456, inf_comm])

theorem mono_eq_lem_62 (r : ℝ) : core_arithmetic_prop_lem_2 F G (-r) = core_arithmetic_prop_lem_2 G F r - r * rank L := by
  rw [core_arithmetic_prop_lem_2, convex_measure_eq_lem_5918, card_abs_eq_lem_18, core_arithmetic_prop_lem_2]; ring

theorem cont_mono_eq_lem : Monotone (core_arithmetic_prop_lem_2 F G) := fun _ _ h => convex_measure_le_lem_2072 (inf_le_inf_right _ (F.mono_eq_lem_100 h))

theorem cont_eq_lem_256 : Continuous (core_arithmetic_prop_lem_2 F G) := cont_eq_lem_156.comp (cont_eq_lem_120 F G)

theorem cont_eq_lem_124 (τ : ℝ) : Continuous (tensorLiouvilleDef_76 F G H τ) := by
  have h₁ := cont_eq_lem_120 F G
  have h₂ := cont_eq_lem_256 F G
  have h₃ : Continuous fun s => ∫ r in (0:ℝ)..s, core_arithmetic_prop_lem_2 F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold tensorLiouvilleDef_76
  fun_prop

theorem cont_eq_lem_62 (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have h₁ := cont_eq_lem_120 F G
  have h₂ := cont_eq_lem_256 F G
  simp only [convex_measure_eq_lem_2822]
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem abs_le_lem_538 (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) : (term F G τ (a + j * δ)).pt ≤ (convex_measure_eq_lem_2594 F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [convex_measure_eq_lem_2594]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left

theorem convex_measure_le_lem_556 {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (convex_measure_eq_lem_2594 F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [convex_measure_eq_lem_2594] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k + 1) le_rfl)

include hτ

theorem convex_measure_eq_lem_1224 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (convex_measure_eq_lem_2594 F G τ a δ k).convex_measure_prop_lem_8 (term F G τ (a + (k + 1) * δ)) =
      abelianHeightsDef_4 F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have upper : (convex_measure_eq_lem_2594 F G τ a δ k).pt ≤ ConvexMeasureNs1242.shift (τ * (a + k * δ)) F.pt := convex_measure_le_lem_556 F G fun j hj =>
    inf_le_left.trans (F.mono_eq_lem_100 (by have := hτ.1; gcongr))
  refine Chain2.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (abs_le_lem_538 F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.mono_eq_lem_100 (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.mono_eq_lem_100 (by nlinarith [mul_nonneg hτ.1 hδ]))

theorem submodule_le_of_witt_mvpoly_lem (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (abelianHeightsDef_4 F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤ tensorLiouvilleDef_76 F G H τ s - tensorLiouvilleDef_76 F G H τ (s - τ * δ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (cont_mono_eq_lem F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low : ∫ _ in (s - τ * δ)..s, core_arithmetic_prop_lem_2 F G (s - τ * δ) ≤ ∫ r in (s - τ * δ)..s, core_arithmetic_prop_lem_2 F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => cont_mono_eq_lem F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [convex_measure_eq_lem_2822, convex_measure_eq_lem_2668, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, tensorLiouvilleDef_76, tensorLiouvilleDef_76]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]

theorem sum_le_lem_1436 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (convex_measure_eq_lem_2594 F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k, (tensorLiouvilleDef_76 F G H τ (a + (j + 1) * δ) - tensorLiouvilleDef_76 F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [convex_measure_eq_lem_2594]
  | succ k ih =>
    have sub := convex_measure_le_lem_1992 H (convex_measure_eq_lem_2594 F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have step := submodule_le_of_witt_mvpoly_lem F G H hτ (a + (k + 1) * δ) hδ
    rw [show a + (k + 1) * δ - δ = a + k * δ by ring] at step
    rw [convex_measure_eq_lem_1224 F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, convex_measure_eq_lem_2594]
    linarith

theorem abs_le_lem_776 (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  have h₁ := (convex_measure_le_lem_2076 (inf_le_left : (term F G τ s).pt ≤ _) _).trans (abs_le_lem_154 F (τ * s) (τ * t))
  have h₂ := (convex_measure_le_lem_2076 (inf_le_right : (term F G τ s).pt ≤ _) _).trans
    (abs_le_lem_154 G (-(1 - τ) * s) (-(1 - τ) * t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (core_arithmetic_le_lem_3182 ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit hτ

theorem combinatorics_graph_eq_lem_4364 (τ c : ℝ) : dist H (term F G τ (-c)) ^ 2 + τ * (tensorLiouvilleDef_76 F G H τ c - tensorLiouvilleDef_76 F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).convex_measure_prop_lem_8 F) ^ 2 + τ * dist H ((F.shift c).convex_measure_prop_lem_8 G) ^ 2 - τ * (1 - τ) *
      (2 * (((∫ r in (0:ℝ)..c, coeffAbsSumDef F G r) - c * coeffAbsSumDef F G c) + ((∫ r in (0:ℝ)..c, coeffAbsSumDef G F r) - c * coeffAbsSumDef G F c))) := by
  have right : ∀ F G : Chain2 L, ∫ r in (0:ℝ)..c, core_arithmetic_prop_lem_2 F G r = c * G.convex_measure_eq_lem_7024 - ∫ r in (0:ℝ)..c, coeffAbsSumDef G F r := fun F G => by
    simp only [abs_le_lem_1736]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (integral_eq_lem_276 G F).intervalIntegrable]
    simp
  have left : ∫ r in (0:ℝ)..(-c), core_arithmetic_prop_lem_2 F G r = c ^ 2 / 2 * rank L - ∫ r in (0:ℝ)..c, core_arithmetic_prop_lem_2 G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (core_arithmetic_prop_lem_2 F G)
    simp only [mono_eq_lem_62] at flip
    rw [intervalIntegral.integral_sub (cont_mono_eq_lem G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have log_eventually_lem_8 : dist H ((F.shift (-c)).convex_measure_prop_lem_8 G) ^ 2 =
      dist H ((G.shift c).convex_measure_prop_lem_8 F) ^ 2 - 2 * c * (core_arithmetic_prop_lem_2 G F c - H.convex_measure_eq_lem_7024) + c ^ 2 * rank L := by
    rw [convex_measure_eq_lem_5918, dist_comm, convex_measure_eq_lem_2162, dist_comm, core_arithmetic_prop_lem_2]; ring
  rw [convex_measure_eq_lem_2822, tensorLiouvilleDef_76, tensorLiouvilleDef_76, log_eventually_lem_8, left, right, right, mono_eq_lem_62, abs_le_lem_1736, abs_le_lem_1736]
  ring

theorem tendsto_eq_lem_582 (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (tensorLiouvilleDef_76 F G H τ c - tensorLiouvilleDef_76 F G H τ (-c))) atTop
      (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have tail := fun F G : Chain2 L => tendsto_integral_eq_of_integrable_lem_2 (integral_eq_lem_276 F G) (convex_measure_le_lem_4006 F G) (integrable_eq_lem_38 F G)
  have sum_ne_zero_of_abs_lem := fun F G : Chain2 L => (tendsto_const_nhds (x := H).dist (tendsto_integral_eq_lem_2 F G)).pow 2
  simp only [combinatorics_graph_eq_lem_4364]
  rw [integral_eq_lem_174 F G, integral_add (integrable_eq_lem_38 F G) (integrable_eq_lem_38 G F)]
  exact (((sum_ne_zero_of_abs_lem G F).const_mul _).add ((sum_ne_zero_of_abs_lem F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)

end PlacedTensorLiouville.ConvexMeasureNs1830
