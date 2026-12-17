module

public import Proofs.Matrix.MatrixTendstoEventually13
public import Proofs.Matrix.MatrixEuclideanTendstoLe3
import Proofs.Convex.ConvexMatrixTendstoExists2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {D S C R : Type}

private theorem tendsto_nhds_of_eventually_lem_3 {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ}
    {g : D → ℝ} {a : ℝ} (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m)))
    (hg : Tendsto g 𝒟 (𝓝 a)) : Tendsto f (aux_decl_214 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U ⟨ha, hU⟩ => eventually_filter_iff_lem_3.2 ?_
  filter_upwards [h, hg (hU.mem_nhds ha)] with m hm hgm
  exact hm (hU.mem_nhds hgm)

def aux_sym_9348 {𝒜 : S → Type} (u : C → ∀ σ, aux_sym_340 (𝒜 σ)) (c : C) (z : ℕ × S) : aux_sym_340 (𝒜 z.2) :=
  (u c z.2).aux_sym_226 (1 / (z.1 + 1))

def AuxNs2510 (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, aux_sym_340 (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).aux_sym_6549 ≤ B

def AuxNs6276 (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, aux_sym_340 (𝒜 σ)) (t : R → ∀ σ, aux_sym_340 (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱,
    (aux_sym_352 1 ((t k σ).aux_sym_226 η) ((u c σ).aux_sym_226 η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.AuxNs5223) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t : R → ∀ σ, aux_sym_340 (𝒜 σ)}

private theorem tendsto_lem_5 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) aux_sym_265 (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem AuxNs2510.aux_sym_10753 (h : AuxNs2510 (𝒱 : Filter S) u) :
    AuxNs641 (A := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)) (aux_sym_9348 u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have h0 : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1)) (aux_decl_214 aux_sym_265 𝒱) (𝓝 0) :=
    tendsto_nhds_of_eventually_lem_3 (.of_forall fun _ => tendsto_const_nhds) tendsto_lem_5
  refine squeeze_zero' (.of_forall fun z => aux_sym_340.aux_le_lem_8747 _) ?_ (by simpa using h0.const_mul B)
  refine eventually_filter_iff_lem_3.2 (.of_forall fun m => hB.mono fun σ hσ => ?_)
  show ((u c σ).aux_sym_226 (1 / ((m : ℝ) + 1))).aux_sym_6549 ≤ B * ((m : ℝ) + 1)⁻¹
  rw [aux_sym_340.aux_eq_lem_4988 _ (by positivity), one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hσ (by positivity)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem AuxNs2510.aux_sym_250 (h : AuxNs2510 (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).aux_sym_6549 ≤ B := by
  choose B hB using fun i => h (c i)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  exact ⟨M, eventually_all.2 fun i => (hB i).mono fun σ hσ => hσ.trans (hM i)⟩

private theorem AuxNs6276.aux_sym_250 (h : AuxNs6276 F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι]
    [Fintype κ] (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S),
      ∀ k i, (aux_sym_352 1 ((t (r k) σ).aux_sym_226 η) ((u (c i) σ).aux_sym_226 η)).ex F 1 ≤ B := by
  choose B hB using fun p : κ × ι => h (c p.2) (r p.1)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  refine ⟨M, fun η hη => ?_⟩
  filter_upwards [eventually_all.2 fun p => hB p η hη] with σ hσ k i
  exact (hσ (k, i)).trans (hM (k, i))

section aux_decl_755
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
  (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (ConvexMatrixNs.aux_sym_2918 (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ)
    (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem eventually_filter_le_lem_80 (hu : AuxNs2510 (𝒱 : Filter S) u) (ht : AuxNs2510 (𝒱 : Filter S) t)
    (hb : AuxNs6276 F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨h_step_15821, h_step_16104⟩ := hu.aux_sym_250 fun i => (a i).c
  obtain ⟨aux_sym_9152, h_step_17170⟩ := ht.aux_sym_250 fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.aux_sym_250 (fun i => (a i).c) fun k => (b k).c
  have hR := le_max_right 0 (max h_step_15821 aux_sym_9152)
  exact ⟨_, fun η hη => (h_step_16104.and (h_step_17170.and (hB η hη))).mono fun σ h =>
    ConvexMatrixNs.exp_sum_le_lem_21 F _ _ _ _ m hη (le_max_left _ _)
      (fun k => (h.2.1 k).trans ((le_max_right _ _).trans hR))
      (fun i => (h.1 i).trans ((le_max_left _ _).trans hR)) h.2.2⟩

private theorem tendsto_nhds_mem_of_filter_lem (hu : AuxNs2510 (𝒱 : Filter S) u) (ht : AuxNs2510 (𝒱 : Filter S) t)
    (hb : AuxNs6276 F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧
        Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := eventually_filter_le_lem_80 b a m hu ht hb
  have h0 : ∀ η σ, 0 ≤ val F u t b a m η σ := fun _ _ => aux_sym_10314.aux_le_lem_863 _ _ _
  have hG : ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (val F u t b a m η) 𝒱 (𝓝 (aux_sym_10758 𝒱 (val F u t b a m η))) := fun η hη =>
    tendsto_nhds_lem_109 𝒱 ((hB η hη).mono fun σ h => abs_le.2 ⟨by linarith [h0 η σ], h⟩)
  have hc : ConvexOn ℝ (Set.Ioc 0 1) fun η => aux_sym_10758 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p q hp hq hpq => ?_⟩
    obtain rfl : p = 1 - q := by linarith
    simp only [smul_eq_mul]
    refine le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hq hpq))
      (((hG x hx).const_mul _).add ((hG y hy).const_mul _)) fun σ => ?_
    exact ConvexMatrixNs.aux_le_lem_3789 F _ _ _ _ m x y ⟨hq, by linarith⟩
  obtain ⟨L, hL⟩ := ConvexMatrixNs.tendsto_nhds_exists_of_convex_lem_2 hc fun η hη =>
    ⟨ge_of_tendsto (hG η hη) (.of_forall (h0 η)), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem tendsto_nhds_exists_of_filter_lem (hu : AuxNs2510 (𝒱 : Filter S) u) (ht : AuxNs2510 (𝒱 : Filter S) t)
    (hb : AuxNs6276 F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (aux_sym_5631 s (fun k => (aux_sym_9348 t (b k).c z).up (-(s * (b k).h)))
        (fun i => (aux_sym_9348 u (a i).c z).up (s * (a i).h)) m).ex F s) (aux_decl_214 aux_sym_265 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := tendsto_nhds_mem_of_filter_lem b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) aux_sym_265 (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using tendsto_lem_5.div_const s, .of_forall fun n => div_pos (by positivity) hs⟩
  refine tendsto_nhds_of_eventually_lem_3 ?_ (hL.comp hη)
  filter_upwards [hη.eventually (Ioc_mem_nhdsGT one_pos)] with n hn
  refine (hG _ hn).congr fun σ => ?_
  exact (ConvexMatrixNs.aux_lem_14041 F (fun k => t (b k).c σ) (fun k => (b k).h)
    (fun i => u (a i).c σ) (fun i => (a i).h) m hF hs (1 / (n + 1))).symm

end aux_decl_755

include hF in
theorem filter_exists_lem_2 (hu : AuxNs2510 (𝒱 : Filter S) u) (ht : AuxNs2510 (𝒱 : Filter S) t)
    (hb : AuxNs6276 F (𝒱 : Filter S) u t) : ∃ r : aux_sym_9784 C R, r.AuxNs4561 ∧ ∀ s > (0 : ℝ),
      AuxNs1708 F (A := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)) s (aux_sym_9348 u) (aux_sym_9348 t)
        r := by
  obtain ⟨r, hr, h_step_45126⟩ := exists_of_eventually_filter_lem_4 F (aux_decl_214 aux_sym_265 𝒱) one_pos (aux_sym_9348 u) (aux_sym_9348 t) hu.aux_sym_10753
    ht.aux_sym_10753 fun c k => (hb c k).imp fun B hB => eventually_filter_iff_lem_3.2 (.of_forall fun n =>
      hB (1 / (n + 1)) ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩)
  refine ⟨r, h_step_45126, fun s hs => ?_⟩
  intro ι κ _ _ b a m
  obtain ⟨L, hL⟩ := tendsto_nhds_exists_of_filter_lem hF b a m hu ht hb
  rw [← tendsto_nhds_unique (hL 1 one_pos) (hr b a m)]
  exact hL s hs

end aux_sym_4249.AuxNs65
