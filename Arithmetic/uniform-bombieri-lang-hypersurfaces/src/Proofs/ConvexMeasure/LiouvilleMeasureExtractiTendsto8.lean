module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiMatrixLinearExists
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004
import Proofs.ConvexMeasure.ConvexMeasureNs604TendstoExistsConvex

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {D S C R : Type}

private theorem tendsto_prop_lem_8 {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ} {g : D → ℝ} {a : ℝ}
    (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m))) (hg : Tendsto g 𝒟 (𝓝 a)) :
    Tendsto f (abs_le_lem_10 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U hU => tensor_liouville_iff_lem_48.2 ?_
  filter_upwards [h, hg (hU.2.mem_nhds hU.1)] with m hm h_step_hyp_2074
  exact hm (hU.2.mem_nhds h_step_hyp_2074)

def matrixDef_808 {𝒜 : S → Type} (u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) (c : C) (z : ℕ × S) : TensorLiouvilleTellNs (𝒜 z.2) :=
  (u c z.2).tensorLiouvilleDef_6 (1 / (z.1 + 1))

def ConvexMeasureNs784 (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).sum_mem_of_ideal_lem_10 ≤ B

def ConvexMeasureNs2014 (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] (u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ))
    (t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱, (mvpoly_poly_eq_lem_28 1 ((t k σ).tensorLiouvilleDef_6 η) ((u c σ).tensorLiouvilleDef_6 η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.WittSubspaceNs908) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}

private theorem tendsto_log_eq_lem_28 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) polynomial_rings_prop_lem_16 (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem ConvexMeasureNs784.convex_measure_prop_lem_1778 (h : ConvexMeasureNs784 (𝒱 : Filter S) u) :
    CombinatoricsGraphNs74 (A := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)) (matrixDef_808 u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have hlim : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1) * B) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱) (𝓝 0) :=
    tendsto_prop_lem_8 (g := fun m : ℕ => (1 : ℝ) / (m + 1) * B) (.of_forall fun _ => tendsto_const_nhds)
      (by simpa only [zero_mul] using tendsto_log_eq_lem_28.mul_const B)
  refine squeeze_zero' (.of_forall fun _ => TensorLiouvilleTellNs.norm_le_lem_1004 _) (tensor_liouville_iff_lem_48.2 (.of_forall fun m => ?_)) hlim
  filter_upwards [hB] with σ hσ
  have hδ : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  exact ((u c σ).tensor_liouville_eq_lem_278 hδ).trans_le (mul_le_mul_of_nonneg_left hσ hδ)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem ConvexMeasureNs784.ncard_eq_lem (h : ConvexMeasureNs784 (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).sum_mem_of_ideal_lem_10 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => B (c i)
  exact ⟨M, eventually_all.2 fun i => (hB (c i)).mono fun _ hσ => hσ.trans (hM i)⟩

private theorem ConvexMeasureNs2014.ncard_eq_lem (h : ConvexMeasureNs2014 F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), ∀ k i,
      (mvpoly_poly_eq_lem_28 1 ((t (r k) σ).tensorLiouvilleDef_6 η) ((u (c i) σ).tensorLiouvilleDef_6 η)).ex F 1 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : κ × ι => B (c p.2) (r p.1)
  exact ⟨M, fun η hη => eventually_all.2 fun k => eventually_all.2 fun i =>
    (hB (c i) (r k) η hη).mono fun _ hσ => hσ.trans (hM (k, i))⟩

section ArtinGaloisStruct368
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (ConvexMeasureNs604.convexMeasureDef_234 (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ) (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem convex_measure_eventually_lem_102 (hu : ConvexMeasureNs784 (𝒱 : Filter S) u) (ht : ConvexMeasureNs784 (𝒱 : Filter S) t)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨h_step_hyp_17918, h_step_hyp_18228⟩ := hu.ncard_eq_lem fun i => (a i).c
  obtain ⟨ArtinGaloisNs2632, h_eq_hyp_2992⟩ := ht.ncard_eq_lem fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.ncard_eq_lem (fun i => (a i).c) fun k => (b k).c
  exact ⟨_, fun η hη => (h_step_hyp_18228.and (h_eq_hyp_2992.and (hB η hη))).mono fun σ ⟨h1, h2, h3⟩ =>
    ConvexMeasureNs604.exp_sum_le_lem_42 F _ _ _ _ m (R := max 0 (max h_step_hyp_17918 ArtinGaloisNs2632)) hη (le_max_left ..)
      (fun k => le_max_of_le_right (le_max_of_le_right (h2 k)))
      (fun i => le_max_of_le_right (le_max_of_le_left (h1 i))) h3⟩

private theorem tendsto_exists_lem_50 (hu : ConvexMeasureNs784 (𝒱 : Filter S) u) (ht : ConvexMeasureNs784 (𝒱 : Filter S) t)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧ Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := convex_measure_eventually_lem_102 b a m hu ht hb
  have h0 (η σ) : 0 ≤ val F u t b a m η σ := CoreArithmeticNs3752.exp_ne_zero_lem_4 ..
  have hG (η) (hη : η ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (val F u t b a m η) 𝒱 (𝓝 (tendstoDef_26 𝒱 (val F u t b a m η))) :=
    tendsto_eq_lem_214 𝒱 ((hB η hη).mono fun σ hσ => (abs_of_nonneg (h0 η σ)).trans_le hσ)
  have hconv : ConvexOn ℝ (Set.Ioc 0 1) fun η => tendstoDef_26 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p θ hp hθ h_step_hyp_27978 => ?_⟩
    obtain rfl : p = 1 - θ := eq_sub_of_add_eq h_step_hyp_27978
    exact le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hθ h_step_hyp_27978))
      (((hG x hx).const_mul (1 - θ)).add ((hG y hy).const_mul θ))
      fun σ => ConvexMeasureNs604.convex_measure_le_lem_1536 F _ _ _ _ m x y ⟨hθ, sub_nonneg.1 hp⟩
  obtain ⟨L, hL⟩ := ConvexMeasureNs604.tendsto_exists_of_convex_lem_2 (B := B) hconv fun η hη =>
    ⟨ge_of_tendsto' (hG η hη) (h0 η), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem tendsto_eq_lem_312 (hu : ConvexMeasureNs784 (𝒱 : Filter S) u) (ht : ConvexMeasureNs784 (𝒱 : Filter S) t)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (poly_exists_lem_16 s (fun k => (matrixDef_808 t (b k).c z).up (-(s * (b k).h)))
        (fun i => (matrixDef_808 u (a i).c z).up (s * (a i).h)) m).ex F s) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := tendsto_exists_lem_50 b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) polynomial_rings_prop_lem_16 (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_div] using tendsto_log_eq_lem_28.div_const s,
      .of_forall fun n => show (0 : ℝ) < 1 / (n + 1) / s by positivity⟩
  refine tendsto_prop_lem_8 ?_ (hL.comp hη)
  filter_upwards [hη (Ioc_mem_nhdsGT one_pos)] with n hn
  exact (hG _ hn).congr fun σ => (ConvexMeasureNs604.convex_measure_eq_lem_3172 F _ _ _ _ m hF hs _).symm

end ArtinGaloisStruct368

include hF in
theorem convex_measure_prop_lem_1320 (hu : ConvexMeasureNs784 (𝒱 : Filter S) u) (ht : ConvexMeasureNs784 (𝒱 : Filter S) t)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u t) : ∃ r : PolynomialRingsNs2058 C R, r.HasHasseSchmidtDerivationKernel ∧ ∀ s > (0 : ℝ),
      TensorLiouvilleNs54 F (A := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)) s (matrixDef_808 u) (matrixDef_808 t) r := by
  have hδ (n : ℕ) : (1 : ℝ) / (n + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)⟩
  have h_step_hyp_18170 (c k) : ∃ B : ℝ, ∀ᶠ z in (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)),
      (mvpoly_poly_eq_lem_28 1 (matrixDef_808 t k z) (matrixDef_808 u c z)).ex F 1 ≤ B := by
    obtain ⟨B, hB⟩ := hb c k
    refine ⟨B, tensor_liouville_iff_lem_48.2 (.of_forall fun n => ?_)⟩
    filter_upwards [hB _ (hδ n)] with σ hσ
    exact hσ
  obtain ⟨r, hr, hshift⟩ := tensor_liouville_prop_lem_150 F (𝒜 := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱) one_pos (matrixDef_808 u) (matrixDef_808 t)
    hu.convex_measure_prop_lem_1778 ht.convex_measure_prop_lem_1778 h_step_hyp_18170
  refine ⟨r, hshift, fun s hs ι κ _ _ b a m => ?_⟩
  obtain ⟨L, hL⟩ := tendsto_eq_lem_312 hF b a m hu ht hb
  rw [tendsto_nhds_unique (hr b a m) (hL 1 one_pos)]
  exact hL s hs

end PlacedTensorLiouville.LiouvilleMeasureExtraction
