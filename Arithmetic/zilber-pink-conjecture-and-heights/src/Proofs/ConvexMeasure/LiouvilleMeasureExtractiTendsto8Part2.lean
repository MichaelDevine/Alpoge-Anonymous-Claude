module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiMatrixLinearExistsPart2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004Part2
import Proofs.ConvexMeasure.ConvexMeasureNs604TendstoExistsConvexPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {D S C R : Type}

private theorem tendsto_prop_lem_8 {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ}
    {g : D → ℝ} {a : ℝ} (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m)))
    (hg : Tendsto g 𝒟 (𝓝 a)) : Tendsto f (abs_le_lem_10 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U ⟨ha, hU⟩ => tensor_liouville_iff_lem_48.2 ?_
  filter_upwards [h, hg (hU.mem_nhds ha)] with m hm hgm
  exact hm (hU.mem_nhds hgm)

def matrixDef_808 {𝒜 : S → Type} (u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) (c : C) (z : ℕ × S) : TensorLiouvilleTellNs (𝒜 z.2) :=
  (u c z.2).tensorLiouvilleDef_6 (1 / (z.1 + 1))

def ConvexMeasureNs784 (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).sum_mem_of_ideal_lem_10 ≤ B

def ConvexMeasureNs2014 (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) (t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱,
    (mvpoly_poly_eq_lem_28 1 ((t k σ).tensorLiouvilleDef_6 η) ((u c σ).tensorLiouvilleDef_6 η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.WittSubspaceNs908) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}

private theorem tendsto_log_eq_lem_28 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) polynomial_rings_prop_lem_16 (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem ConvexMeasureNs784.convex_measure_prop_lem_1778 (h : ConvexMeasureNs784 (𝒱 : Filter S) u) :
    CombinatoricsGraphNs74 (A := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)) (matrixDef_808 u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have h0 : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1)) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱) (𝓝 0) :=
    tendsto_prop_lem_8 (.of_forall fun _ => tendsto_const_nhds) tendsto_log_eq_lem_28
  refine squeeze_zero' (.of_forall fun z => TensorLiouvilleTellNs.norm_le_lem_1004 _) ?_ (by simpa using h0.const_mul B)
  refine tensor_liouville_iff_lem_48.2 (.of_forall fun m => hB.mono fun σ hσ => ?_)
  show ((u c σ).tensorLiouvilleDef_6 (1 / ((m : ℝ) + 1))).sum_mem_of_ideal_lem_10 ≤ B * ((m : ℝ) + 1)⁻¹
  rw [TensorLiouvilleTellNs.tensor_liouville_eq_lem_278 _ (by positivity), one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hσ (by positivity)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem ConvexMeasureNs784.ncard_eq_lem (h : ConvexMeasureNs784 (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).sum_mem_of_ideal_lem_10 ≤ B := by
  choose B hB using fun i => h (c i)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  exact ⟨M, eventually_all.2 fun i => (hB i).mono fun σ hσ => hσ.trans (hM i)⟩

private theorem ConvexMeasureNs2014.ncard_eq_lem (h : ConvexMeasureNs2014 F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι]
    [Fintype κ] (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S),
      ∀ k i, (mvpoly_poly_eq_lem_28 1 ((t (r k) σ).tensorLiouvilleDef_6 η) ((u (c i) σ).tensorLiouvilleDef_6 η)).ex F 1 ≤ B := by
  choose B hB using fun p : κ × ι => h (c p.2) (r p.1)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  refine ⟨M, fun η hη => ?_⟩
  filter_upwards [eventually_all.2 fun p => hB p η hη] with σ hσ k i
  exact (hσ (k, i)).trans (hM (k, i))

section ArtinGaloisStruct368
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
  (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (ConvexMeasureNs604.convexMeasureDef_234 (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ)
    (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem convex_measure_eventually_lem_102 (hu : ConvexMeasureNs784 (𝒱 : Filter S) u) (ht : ConvexMeasureNs784 (𝒱 : Filter S) t)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨h_step_hyp_17918, h_step_hyp_18228⟩ := hu.ncard_eq_lem fun i => (a i).c
  obtain ⟨ArtinGaloisNs2632, h_eq_hyp_2992⟩ := ht.ncard_eq_lem fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.ncard_eq_lem (fun i => (a i).c) fun k => (b k).c
  have hR := le_max_right 0 (max h_step_hyp_17918 ArtinGaloisNs2632)
  exact ⟨_, fun η hη => (h_step_hyp_18228.and (h_eq_hyp_2992.and (hB η hη))).mono fun σ h =>
    ConvexMeasureNs604.exp_sum_le_lem_42 F _ _ _ _ m hη (le_max_left _ _)
      (fun k => (h.2.1 k).trans ((le_max_right _ _).trans hR))
      (fun i => (h.1 i).trans ((le_max_left _ _).trans hR)) h.2.2⟩

private theorem tendsto_exists_lem_50 (hu : ConvexMeasureNs784 (𝒱 : Filter S) u) (ht : ConvexMeasureNs784 (𝒱 : Filter S) t)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧
        Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := convex_measure_eventually_lem_102 b a m hu ht hb
  have h0 : ∀ η σ, 0 ≤ val F u t b a m η σ := fun _ _ => CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _
  have hG : ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (val F u t b a m η) 𝒱 (𝓝 (tendstoDef_26 𝒱 (val F u t b a m η))) := fun η hη =>
    tendsto_eq_lem_214 𝒱 ((hB η hη).mono fun σ h => abs_le.2 ⟨by linarith [h0 η σ], h⟩)
  have hc : ConvexOn ℝ (Set.Ioc 0 1) fun η => tendstoDef_26 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p q hp hq hpq => ?_⟩
    obtain rfl : p = 1 - q := by linarith
    simp only [smul_eq_mul]
    refine le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hq hpq))
      (((hG x hx).const_mul _).add ((hG y hy).const_mul _)) fun σ => ?_
    exact ConvexMeasureNs604.convex_measure_le_lem_1536 F _ _ _ _ m x y ⟨hq, by linarith⟩
  obtain ⟨L, hL⟩ := ConvexMeasureNs604.tendsto_exists_of_convex_lem_2 hc fun η hη =>
    ⟨ge_of_tendsto (hG η hη) (.of_forall (h0 η)), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem tendsto_eq_lem_312 (hu : ConvexMeasureNs784 (𝒱 : Filter S) u) (ht : ConvexMeasureNs784 (𝒱 : Filter S) t)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (poly_exists_lem_16 s (fun k => (matrixDef_808 t (b k).c z).up (-(s * (b k).h)))
        (fun i => (matrixDef_808 u (a i).c z).up (s * (a i).h)) m).ex F s) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := tendsto_exists_lem_50 b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) polynomial_rings_prop_lem_16 (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using tendsto_log_eq_lem_28.div_const s, .of_forall fun n => div_pos (by positivity) hs⟩
  refine tendsto_prop_lem_8 ?_ (hL.comp hη)
  filter_upwards [hη.eventually (Ioc_mem_nhdsGT one_pos)] with n hn
  refine (hG _ hn).congr fun σ => ?_
  exact (ConvexMeasureNs604.convex_measure_eq_lem_3172 F (fun k => t (b k).c σ) (fun k => (b k).h)
    (fun i => u (a i).c σ) (fun i => (a i).h) m hF hs (1 / (n + 1))).symm

end ArtinGaloisStruct368

include hF in
theorem convex_measure_prop_lem_1320 (hu : ConvexMeasureNs784 (𝒱 : Filter S) u) (ht : ConvexMeasureNs784 (𝒱 : Filter S) t)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u t) : ∃ r : PolynomialRingsNs2058 C R, r.HasHasseSchmidtDerivationKernel ∧ ∀ s > (0 : ℝ),
      TensorLiouvilleNs54 F (A := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)) s (matrixDef_808 u) (matrixDef_808 t)
        r := by
  obtain ⟨r, hr, h_coeff_eq_hyp_48⟩ := tensor_liouville_prop_lem_150 F (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱) one_pos (matrixDef_808 u) (matrixDef_808 t) hu.convex_measure_prop_lem_1778
    ht.convex_measure_prop_lem_1778 fun c k => (hb c k).imp fun B hB => tensor_liouville_iff_lem_48.2 (.of_forall fun n =>
      hB (1 / (n + 1)) ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩)
  refine ⟨r, h_coeff_eq_hyp_48, fun s hs => ?_⟩
  intro ι κ _ _ b a m
  obtain ⟨L, hL⟩ := tendsto_eq_lem_312 hF b a m hu ht hb
  rw [← tendsto_nhds_unique (hL 1 one_pos) (hr b a m)]
  exact hL s hs

end PlacedTensorLiouville.LiouvilleMeasureExtraction
