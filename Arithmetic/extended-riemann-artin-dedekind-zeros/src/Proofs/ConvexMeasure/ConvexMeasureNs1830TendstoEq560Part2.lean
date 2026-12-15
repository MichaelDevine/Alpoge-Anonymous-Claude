module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart74
import Proofs.ConvexMeasure.ConvexMeasureNs1830IntegrableIntegralLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs1830AbsLe2338Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1830AbelianHeights4Part2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1830
open Chain2 ConvexMeasureNs1242 ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

private theorem tendsto_eq_lem_560 {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M)
    {J : ℕ → L} (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => convexMeasureDef_34 (J n) M) atTop (𝓝 0) := by
  let T : Set L := {y | y ≤ M ∧ Tendsto (fun n => rel y (J n)) atTop (𝓝 0)}
  have hST : S ⊆ T := fun x hx => ⟨hM.1 hx, h x hx⟩
  have hsup : SupClosed T := fun y hy z hz => ⟨sup_le hy.1 hz.1,
    squeeze_zero (fun _ => convex_measure_le_lem_3808 _ _) (fun _ => convex_measure_le_lem_306 _ _ _)
      (by simpa using hy.2.add hz.2)⟩
  obtain ⟨b, hb, hvb⟩ := core_arithmetic_exists_lem_18 hsup.directedOn (ne.mono hST)
    ⟨val M, by rintro _ ⟨y, hy, rfl⟩; exact convex_measure_le_lem_2072 hy.1⟩
  obtain rfl : b = M := hb.unique ⟨fun y hy => hy.1, fun z hz => hM.2 fun x hx => hz (hST hx)⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hy', -⟩ := hvb.exists_between (sub_lt_self (val b) (half_pos hε))
  refine (Metric.tendsto_atTop.1 hy.2 _ (half_pos hε)).imp fun N hN n hn => ?_
  have h1 := hN n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (convex_measure_le_lem_3808 _ _), ConvexMeasureNs2062.rel] at h1
  rw [Real.dist_0_eq_abs, abs_of_nonneg (convex_measure_le_lem_3026 _ _), convex_measure_eq_lem_1834 (le n)]
  linarith [convex_measure_le_lem_2072 (inf_le_right : y ⊓ J n ≤ J n)]

variable (F G : Chain2 L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem tendsto_eq_lem_630 : ∃ M : Chain2 L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  set R := range fun s => (term F G τ s).pt
  have mvpoly_poly_ideal_exists_lem_42 : F.pt ⊔ G.pt ∈ upperBounds R := by
    rintro _ ⟨s, rfl⟩
    simp only [term, convex_measure_eq_lem_1460]
    rcases le_total 0 s with hs | hs
    · refine le_sup_of_le_right (inf_le_right.trans ?_)
      simpa [convex_measure_eq_lem_4136] using G.mono_eq_lem_100 (show -(1 - τ) * s ≤ 0 by nlinarith [hτ.2])
    · refine le_sup_of_le_left (inf_le_left.trans ?_)
      simpa [convex_measure_eq_lem_4136] using F.mono_eq_lem_100 (show τ * s ≤ 0 by nlinarith [hτ.1])
  have h0 : (term F G τ 0).pt ∈ R := ⟨0, rfl⟩
  obtain ⟨b, hb, -⟩ := core_arithmetic_exists_lem_18 (s := lowerBounds (upperBounds R))
    (SupClosed.directedOn fun y hy z hz u hu => sup_le (hy hu) (hz hu)) ⟨_, fun u hu => hu h0⟩
    ⟨val (F.pt ⊔ G.pt), by rintro _ ⟨y, hy, rfl⟩; exact convex_measure_le_lem_2072 (hy mvpoly_poly_ideal_exists_lem_42)⟩
  have h_step_hyp_29220 : IsLUB R b :=
    ⟨fun x hx => hb.1 fun u hu => hu hx, fun u hu => hb.2 fun y hy => hy hu⟩
  have hlo : (F.convex_measure_prop_lem_8 G).pt ≤ b := by simpa [term, convex_measure_eq_lem_1460, ConvexMeasureNs1242.convex_measure_eq_lem_4136] using h_step_hyp_29220.1 h0
  have hhi : b ≤ (F.abs_eq_lem_14 G).pt := by simpa using h_step_hyp_29220.2 mvpoly_poly_ideal_exists_lem_42
  obtain ⟨f₁, f₂⟩ := Chain2.integrable_eq_lem_204 hlo hhi
  refine ⟨⟨b, fun s hs => h_step_hyp_29220.2 ?_, f₁, f₂⟩, h_step_hyp_29220⟩
  rintro _ ⟨t, rfl⟩
  exact ((term F G τ t).chain s hs).trans ((ConvexMeasureNs1242.shift s).monotone (h_step_hyp_29220.1 ⟨t, rfl⟩))

private theorem convex_measure_le_lem_4304 {M : Chain2 L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt)
    (H : Chain2 L) : dist H M ^ 2 ≤
      (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  choose a δ k hδ h_le_hyp_7184 ha hb hsum using fun n : ℕ =>
    sum_exists_of_cont_lem (a := -((n:ℝ) + 1)) (b := (n:ℝ) + 1) (ε := 1 / ((n:ℝ) + 1))
      (cont_eq_lem_62 F G H τ) (cont_eq_lem_124 F G H τ) (by linarith) hτ (by positivity)
  have hlim : Tendsto (fun n => convexMeasureDef_34 (convex_measure_eq_lem_2594 F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_eq_lem_560 (range_nonempty _) hM
      (fun n => convex_measure_le_lem_556 F G fun j _ => hM.1 ⟨_, rfl⟩) ?_
    rintro _ ⟨s, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => convex_measure_le_lem_3808 _ _) ?_
      (by simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (rank L))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have e1 : 1 / ((n:ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    obtain ⟨j, hj, hj'⟩ := abs_exists_lem_10 (a := a n) (t := s) (k := k n) (hδ n)
      (by linarith [ha n, neg_abs_le s]) (by linarith [hb n, le_abs_self s])
    refine (convex_measure_le_lem_2974 _ (term F G τ (a n + j * δ n)).pt _).trans ?_
    rw [convex_measure_eq_zero_lem_766 (abs_le_lem_538 F G τ (a n) (δ n) hj), add_zero]
    exact (abs_le_lem_776 F G hτ _ _).trans
      (mul_le_mul_of_nonneg_right (hj'.trans (h_le_hyp_7184 n)) convex_measure_le_lem_3202)
  have hc := ((tendsto_eq_lem_582 F G H τ).comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_forall_pos_le_add fun η hη => convex_measure_le_of_tendsto_lem_8 hlim H ?_
  filter_upwards [hc.eventually (gt_mem_nhds (add_lt_add_right hη _))] with n hn
  exact ((sum_le_lem_1436 F G H hτ (a n) (hδ n).le (k n)).trans (hsum n)).trans hn.le

theorem convex_measure_le_lem_2422 : ∃ M : Chain2 L,
    IsLUB (range fun s => ConvexMeasureNs1242.shift (τ * s) F.pt ⊓ ConvexMeasureNs1242.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  obtain ⟨M, hM⟩ := tendsto_eq_lem_630 F G hτ
  exact ⟨M, by simpa only [term, convex_measure_eq_lem_1460] using hM, convex_measure_le_lem_4304 F G hτ hM⟩

end PlacedTensorLiouville.ConvexMeasureNs1830
