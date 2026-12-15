module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart30
import Proofs.ConvexMeasure.ConvexMeasureNs1830IntegrableIntegralLe
import Proofs.ConvexMeasure.ConvexMeasureNs1830AbsLe2338
import Proofs.ConvexMeasure.ConvexMeasureNs1830AbelianHeights4

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1830
open Chain2 ConvexMeasureNs1242 ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

private theorem tendsto_eq_lem_560 {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M) {J : ℕ → L}
    (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => convexMeasureDef_34 (J n) M) atTop (𝓝 0) := by
  have h_subset_hyp_254 : supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => convex_measure_le_lem_3808 ..) (fun _ => convex_measure_le_lem_306 ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', h_step_hyp_14974, val'⟩ := core_arithmetic_exists_lem_18 supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact convex_measure_le_lem_2072 (lub.1 hx)⟩
  obtain rfl := lub.unique h_step_hyp_14974
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (convex_measure_le_lem_3026 ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, sum_ne_zero_of_abs_lem, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(h_subset_hyp_254 hx).eventually_lt_const (half_pos hε)] with n hn
  rw [convex_measure_eq_lem_1834 (le n)]
  linarith [abs_le_lem_1380 x (J n), convex_measure_le_lem_3808 (J n) x]

variable (F G : Chain2 L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem tendsto_eq_lem_630 : ∃ M : Chain2 L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper : (F.abs_eq_lem_14 G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.mono_eq_lem_100 (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [convex_measure_eq_lem_4136] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.mono_eq_lem_100 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [convex_measure_eq_lem_4136] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := core_arithmetic_exists_lem_18 (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.abs_eq_lem_14 G).pt, by rintro _ ⟨x, hx, rfl⟩; exact convex_measure_le_lem_2072 (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := integrable_eq_lem_204 (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((ConvexMeasureNs1242.shift r).monotone (lub.1 (mem_range_self s)))

private theorem convex_measure_le_lem_4304 {M : Chain2 L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt) (H : Chain2 L) :
    dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos IsConvexMeasureLePred64 start stop sum using fun n : ℕ =>
    sum_exists_of_cont_lem (cont_eq_lem_62 F G H τ) (cont_eq_lem_124 F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => convexMeasureDef_34 (convex_measure_eq_lem_2594 F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_eq_lem_560 (range_nonempty _) hM (fun n => convex_measure_le_lem_556 F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => convex_measure_le_lem_3808 ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [matrix_linear_mem_of_mvpoly_poly_lem_134.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n log_eventually_lem_8 one
    obtain ⟨j, hj, sum_ne_zero_of_abs_lem⟩ := abs_exists_lem_10 (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (convex_measure_le_lem_3936 _ (abs_le_lem_538 F G τ _ _ hj)).trans ((abs_le_lem_776 F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (sum_ne_zero_of_abs_lem.trans (IsConvexMeasureLePred64 n)) convex_measure_le_lem_3202
  have bound := ((tendsto_eq_lem_582 F G H τ).comp matrix_linear_mem_of_mvpoly_poly_lem_134).add small
  refine le_of_forall_pos_le_add fun ε hε => convex_measure_le_of_tendsto_lem_8 lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (sum_le_lem_1436 F G H hτ _ (pos n).le _).trans ((sum n).trans hn)

theorem convex_measure_le_lem_2422 : ∃ M : Chain2 L,
    IsLUB (range fun s => ConvexMeasureNs1242.shift (τ * s) F.pt ⊓ ConvexMeasureNs1242.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 :=
  (tendsto_eq_lem_630 F G hτ).imp fun _ hM => ⟨hM, convex_measure_le_lem_4304 F G hτ hM⟩

end PlacedTensorLiouville.ConvexMeasureNs1830
