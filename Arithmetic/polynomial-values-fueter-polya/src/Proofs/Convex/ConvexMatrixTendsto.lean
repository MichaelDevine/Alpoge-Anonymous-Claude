module

public import Proofs.Matrix.MatrixTendstoEventually5
public import Proofs.Matrix.MatrixEuclideanTendstoLe
import Proofs.Convex.ConvexMatrixTendstoExists

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {D S C R : Type}

private theorem tendsto_nhds_of_eventually_lem_3 {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ} {g : D → ℝ} {a : ℝ}
    (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m))) (hg : Tendsto g 𝒟 (𝓝 a)) :
    Tendsto f (aux_decl_214 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U hU => eventually_filter_iff_lem_3.2 ?_
  filter_upwards [h, hg (hU.2.mem_nhds hU.1)] with m hm h_step_1791
  exact hm (hU.2.mem_nhds h_step_1791)

def aux_sym_9348 {𝒜 : S → Type} (u : C → ∀ σ, aux_sym_340 (𝒜 σ)) (c : C) (z : ℕ × S) : aux_sym_340 (𝒜 z.2) :=
  (u c z.2).aux_sym_226 (1 / (z.1 + 1))

def AuxNs2510 (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, aux_sym_340 (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).aux_sym_6549 ≤ B

def AuxNs6276 (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] (u : C → ∀ σ, aux_sym_340 (𝒜 σ))
    (t : R → ∀ σ, aux_sym_340 (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱, (aux_sym_352 1 ((t k σ).aux_sym_226 η) ((u c σ).aux_sym_226 η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.AuxNs5223) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t : R → ∀ σ, aux_sym_340 (𝒜 σ)}

private theorem tendsto_lem_5 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) aux_sym_265 (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem AuxNs2510.aux_sym_10753 (h : AuxNs2510 (𝒱 : Filter S) u) :
    AuxNs641 (A := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)) (aux_sym_9348 u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have hlim : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1) * B) (aux_decl_214 aux_sym_265 𝒱) (𝓝 0) :=
    tendsto_nhds_of_eventually_lem_3 (g := fun m : ℕ => (1 : ℝ) / (m + 1) * B) (.of_forall fun _ => tendsto_const_nhds)
      (by simpa only [zero_mul] using tendsto_lem_5.mul_const B)
  refine squeeze_zero' (.of_forall fun _ => aux_sym_340.aux_le_lem_8747 _) (eventually_filter_iff_lem_3.2 (.of_forall fun m => ?_)) hlim
  filter_upwards [hB] with σ hσ
  have hδ : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  exact ((u c σ).aux_eq_lem_4988 hδ).trans_le (mul_le_mul_of_nonneg_left hσ hδ)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem AuxNs2510.aux_sym_250 (h : AuxNs2510 (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).aux_sym_6549 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => B (c i)
  exact ⟨M, eventually_all.2 fun i => (hB (c i)).mono fun _ hσ => hσ.trans (hM i)⟩

private theorem AuxNs6276.aux_sym_250 (h : AuxNs6276 F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), ∀ k i,
      (aux_sym_352 1 ((t (r k) σ).aux_sym_226 η) ((u (c i) σ).aux_sym_226 η)).ex F 1 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : κ × ι => B (c p.2) (r p.1)
  exact ⟨M, fun η hη => eventually_all.2 fun k => eventually_all.2 fun i =>
    (hB (c i) (r k) η hη).mono fun _ hσ => hσ.trans (hM (k, i))⟩

section aux_decl_755
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (ConvexMatrixNs.aux_sym_2918 (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ) (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem eventually_filter_le_lem_80 (hu : AuxNs2510 (𝒱 : Filter S) u) (ht : AuxNs2510 (𝒱 : Filter S) t)
    (hb : AuxNs6276 F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨h_step_15821, h_step_16104⟩ := hu.aux_sym_250 fun i => (a i).c
  obtain ⟨aux_sym_9152, h_step_17170⟩ := ht.aux_sym_250 fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.aux_sym_250 (fun i => (a i).c) fun k => (b k).c
  exact ⟨_, fun η hη => (h_step_16104.and (h_step_17170.and (hB η hη))).mono fun σ ⟨h1, h2, h3⟩ =>
    ConvexMatrixNs.exp_sum_le_lem_21 F _ _ _ _ m (R := max 0 (max h_step_15821 aux_sym_9152)) hη (le_max_left ..)
      (fun k => le_max_of_le_right (le_max_of_le_right (h2 k)))
      (fun i => le_max_of_le_right (le_max_of_le_left (h1 i))) h3⟩

private theorem tendsto_nhds_mem_of_filter_lem (hu : AuxNs2510 (𝒱 : Filter S) u) (ht : AuxNs2510 (𝒱 : Filter S) t)
    (hb : AuxNs6276 F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧ Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := eventually_filter_le_lem_80 b a m hu ht hb
  have h0 (η σ) : 0 ≤ val F u t b a m η σ := aux_sym_10314.aux_le_lem_863 ..
  have hG (η) (hη : η ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (val F u t b a m η) 𝒱 (𝓝 (aux_sym_10758 𝒱 (val F u t b a m η))) :=
    tendsto_nhds_lem_109 𝒱 ((hB η hη).mono fun σ hσ => (abs_of_nonneg (h0 η σ)).trans_le hσ)
  have hconv : ConvexOn ℝ (Set.Ioc 0 1) fun η => aux_sym_10758 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p θ hp hθ h_step_24719 => ?_⟩
    obtain rfl : p = 1 - θ := eq_sub_of_add_eq h_step_24719
    exact le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hθ h_step_24719))
      (((hG x hx).const_mul (1 - θ)).add ((hG y hy).const_mul θ))
      fun σ => ConvexMatrixNs.aux_le_lem_3789 F _ _ _ _ m x y ⟨hθ, sub_nonneg.1 hp⟩
  obtain ⟨L, hL⟩ := ConvexMatrixNs.tendsto_nhds_exists_of_convex_lem_2 (B := B) hconv fun η hη =>
    ⟨ge_of_tendsto' (hG η hη) (h0 η), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem tendsto_nhds_exists_of_filter_lem (hu : AuxNs2510 (𝒱 : Filter S) u) (ht : AuxNs2510 (𝒱 : Filter S) t)
    (hb : AuxNs6276 F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (aux_sym_5631 s (fun k => (aux_sym_9348 t (b k).c z).up (-(s * (b k).h)))
        (fun i => (aux_sym_9348 u (a i).c z).up (s * (a i).h)) m).ex F s) (aux_decl_214 aux_sym_265 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := tendsto_nhds_mem_of_filter_lem b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) aux_sym_265 (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_div] using tendsto_lem_5.div_const s,
      .of_forall fun n => show (0 : ℝ) < 1 / (n + 1) / s by positivity⟩
  refine tendsto_nhds_of_eventually_lem_3 ?_ (hL.comp hη)
  filter_upwards [hη (Ioc_mem_nhdsGT one_pos)] with n hn
  exact (hG _ hn).congr fun σ => (ConvexMatrixNs.aux_lem_14041 F _ _ _ _ m hF hs _).symm

end aux_decl_755

include hF in
theorem filter_exists_lem_2 (hu : AuxNs2510 (𝒱 : Filter S) u) (ht : AuxNs2510 (𝒱 : Filter S) t)
    (hb : AuxNs6276 F (𝒱 : Filter S) u t) : ∃ r : aux_sym_9784 C R, r.AuxNs4561 ∧ ∀ s > (0 : ℝ),
      AuxNs1708 F (A := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)) s (aux_sym_9348 u) (aux_sym_9348 t) r := by
  have hδ (n : ℕ) : (1 : ℝ) / (n + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)⟩
  have h_step_16059 (c k) : ∃ B : ℝ, ∀ᶠ z in (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)),
      (aux_sym_352 1 (aux_sym_9348 t k z) (aux_sym_9348 u c z)).ex F 1 ≤ B := by
    obtain ⟨B, hB⟩ := hb c k
    refine ⟨B, eventually_filter_iff_lem_3.2 (.of_forall fun n => ?_)⟩
    filter_upwards [hB _ (hδ n)] with σ hσ
    exact hσ
  obtain ⟨r, hr, hshift⟩ := exists_of_eventually_filter_lem_4 F (𝒜 := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱) one_pos (aux_sym_9348 u) (aux_sym_9348 t)
    hu.aux_sym_10753 ht.aux_sym_10753 h_step_16059
  refine ⟨r, hshift, fun s hs ι κ _ _ b a m => ?_⟩
  obtain ⟨L, hL⟩ := tendsto_nhds_exists_of_filter_lem hF b a m hu ht hb
  rw [tendsto_nhds_unique (hr b a m) (hL 1 one_pos)]
  exact hL s hs

end aux_sym_4249.AuxNs65
