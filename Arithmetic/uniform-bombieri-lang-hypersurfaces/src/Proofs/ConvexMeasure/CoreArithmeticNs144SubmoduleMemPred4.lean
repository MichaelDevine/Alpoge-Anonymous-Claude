import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1512

open MeasureTheory Set Filter Topology Hyperbolic
open scoped ENNReal

variable {n : ℕ} {X : Type} [TopologicalSpace X] (U : MatrixLinearNs626 X n)

open Classical in
def IsSubmoduleMemPred4 (z : U.Ω) (σ : Space2 n → X) (ξ : Space2 n) : U.Ω :=
  if h : σ ξ ∈ U.Ω then ⟨σ ξ, h⟩ else z

omit [TopologicalSpace X] in
theorem convex_measure_eq_lem_3710 {z : U.Ω} {σ : Space2 n → X} {ξ : Space2 n} (h : σ ξ ∈ U.Ω) :
    (IsSubmoduleMemPred4 U z σ ξ : X) = σ ξ := by
  simp [IsSubmoduleMemPred4, h]

theorem convex_measure_prop_of_mvpoly_poly_lem_4 [MeasurableSpace U.Ω] (hU : U.IsMvpolyPolyAbsNeZeroPred2) (C : CoreArithmeticNs1474 U.Ω n)
    (hp : ∀ x, C.p x = U.p x) (hb : C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}) (z : U.Ω)
    {O : Set (Space2 n)} {σ : Space2 n → X} (h : U.IsDiffOnDiffMemPred O σ) : C.IsDiffOnDiffMemPred O (IsSubmoduleMemPred4 U z σ) := by
  obtain ⟨hO, hc, hσ⟩ := h
  refine ⟨hO, fun ξ hξ => ?_, ?_, fun ξ hξ => ?_⟩
  · rw [hb]
    have := hU.2.1 _ (hσ ξ hξ).1
    rwa [(hσ ξ hξ).2] at this
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hc.congr fun ξ hξ => convex_measure_eq_lem_3710 U (hσ ξ hξ).1
  · rw [hp, convex_measure_eq_lem_3710 U (hσ ξ hξ).1, (hσ ξ hξ).2]

theorem convex_measure_eq_lem_128 (h_step_hyp_47996 : ∀ O σ, U.IsDiffOnDiffMemPred O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x)
    {O O' : Set (Space2 n)} {σ τ : Space2 n → X} (hσ : U.IsDiffOnDiffMemPred O σ) (hτ : U.IsDiffOnDiffMemPred O' τ)
    {ξ : Space2 n} (hξ : ξ ∈ O) (h_step_hyp_30254 : ξ ∈ O') (he : σ ξ = τ ξ) : σ =ᶠ[𝓝 ξ] τ := by
  have hO : O ∈ 𝓝 ξ := hσ.1.mem_nhds hξ
  have ht : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (τ ξ)) := by
    rw [← he, tendsto_nhdsWithin_iff]
    exact ⟨(hσ.2.1.continuousAt hO).tendsto,
      Filter.mem_of_superset hO fun η h => (hσ.2.2 η h).1⟩
  filter_upwards [ht.eventually (h_step_hyp_47996 O' τ hτ ξ h_step_hyp_30254), hO] with η h1 h2
  rw [(hσ.2.2 η h2).2] at h1
  exact h1.symm

end ConvexMeasureNs1512

open ConvexMeasureNs1512 MeasureTheory Set Filter Topology Hyperbolic in
open scoped ENNReal in
open Classical in
theorem ConvexMeasureNs1512 : IsCoreArithmeticEqPred1976 := by
  intro h_step_hyp_24302 val_fld_2658 val_fld_4658 n X _ U _ _ hU
  obtain ⟨hpc, -, hsplit, h_step_hyp_47996, h_step_hyp_59684, -, -, -⟩ := val_fld_2658 n X U hU
  obtain ⟨⟨polynomial_rings_eq_lem_2624, mvpoly_poly_supp_mem_lem_114, -, hμ⟩, -⟩ := val_fld_4658 n X U hU
  obtain ⟨μ, -, -, h_sum_hyp_258⟩ := hμ
  have hbase : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1
  have hex : ∀ x : U.Ω, ∃ (O : Set (Space2 n)) (σ : Space2 n → X),
      U.IsDiffOnDiffMemPred O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x
    have h0 : U.ComplexAnalyticNs154 0 := fun O σ _ => (differentiableOn_const (0 : ℂ)).congr fun _ _ => rfl
    obtain ⟨O, σ, hs, hO, hx, -⟩ := (h_step_hyp_59684 0).1 h0 x x.2
    exact ⟨O, σ, hs, hO, hx⟩
  choose O σ hs hO hx using hex
  let C : CoreArithmeticNs1474 U.Ω n :=
    ⟨fun x => U.p x, fun x => IsSubmoduleMemPred4 U x (σ x), {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}, μ⟩
  have h_coeff_eq_hyp_48 : ∀ (z : U.Ω) {O' : Set (Space2 n)} {τ : Space2 n → X}, U.IsDiffOnDiffMemPred O' τ →
      C.IsDiffOnDiffMemPred O' (IsSubmoduleMemPred4 U z τ) := fun z _ _ h => convex_measure_prop_of_mvpoly_poly_lem_4 U hU C (fun _ => rfl) rfl z h
  refine ⟨C, ⟨polynomial_rings_eq_lem_2624, mvpoly_poly_supp_mem_lem_114, inferInstance, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl, rfl, ?_, ?_⟩
  · exact isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  · exact continuousOn_iff_continuous_domRestrict.mp hpc
  · intro x _
    refine ⟨⟨O x, h_coeff_eq_hyp_48 x (hs x), hO x⟩, ?_⟩
    have hT : Tendsto (fun y : U.Ω => (y : X)) (𝓝 x) (𝓝[U.Ω] (x : X)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Filter.Eventually.of_forall fun y => y.2⟩
    have h1 := h_step_hyp_47996 _ _ (hs x) _ (hO x)
    rw [hx x] at h1
    filter_upwards [hT.eventually h1] with y hy
    apply Subtype.ext
    change ((IsSubmoduleMemPred4 U x (σ x) (U.p y) : U.Ω) : X) = y
    rw [convex_measure_eq_lem_3710 U (by rw [hy]; exact y.2), hy]
  · intro O' h_eq_hyp_4800 hc hsub
    rcases isEmpty_or_nonempty U.Ω with hE | hN
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun ξ _ =>
        ⟨fun i _ => i.elim0, fun i _ => i.elim0, fun y _ => isEmptyElim y⟩⟩
    obtain ⟨z⟩ := hN
    obtain ⟨τ, hτ, hbij⟩ := hsplit O' h_eq_hyp_4800 hc fun ξ h => hsub h
    refine ⟨U.deg_ne_lem, fun i => IsSubmoduleMemPred4 U z (τ i), ⟨fun i => h_coeff_eq_hyp_48 z (hτ i), fun ξ hξ => ?_⟩⟩
    have hb := hbij ξ hξ
    have hm : ∀ i, τ i ξ ∈ U.abs_le_lem_6 ξ := fun i => hb.mapsTo (mem_univ i)
    refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_, fun y hy => ?_⟩
    · change U.p (IsSubmoduleMemPred4 U z (τ i) ξ : X) = ξ
      rw [convex_measure_eq_lem_3710 U (hm i).1]
      exact (hm i).2
    · apply hb.injOn (mem_univ i) (mem_univ j)
      have := congrArg Subtype.val hij
      simp only at this
      rwa [convex_measure_eq_lem_3710 U (hm i).1, convex_measure_eq_lem_3710 U (hm j).1] at this
    · obtain ⟨i, -, hi⟩ := hb.surjOn (show (y : X) ∈ U.abs_le_lem_6 ξ from ⟨y.2, hy⟩)
      refine ⟨i, mem_univ i, Subtype.ext ?_⟩
      simp only at hi ⊢
      rw [convex_measure_eq_lem_3710 U (hm i).1, hi]
  · intro g hg
    let g' : X → ℝ≥0∞ := fun y => if h : y ∈ U.Ω then g ⟨y, h⟩ else 0
    have hr : U.Ω.domRestrict g' = g := funext fun x => by simp [Set.domRestrict, g', x.2]
    obtain ⟨-, hm⟩ := h_sum_hyp_258 g' (by rw [hr]; exact hg)
    have hg' : ∀ x : U.Ω, g' x = g x := fun x => by simp [g', x.2]
    calc ∫⁻ x, g x ∂C.μ = ∫⁻ x, g' x ∂μ := lintegral_congr fun x => (hg' x).symm
      _ = ∫⁻ ξ, ∑' x : U.abs_le_lem_6 ξ, g' x := hm.symm
      _ = ∫⁻ ξ in C.base, ∑' x : U.abs_le_lem_6 ξ, g' x := by
        refine (setLIntegral_eq_of_support_subset fun ξ hξ => ?_).symm
        by_contra hn
        apply hξ
        have : IsEmpty (U.abs_le_lem_6 ξ) :=
          ⟨fun y => hn ((show U.p y = ξ from y.2.2) ▸ hbase y y.2.1)⟩
        exact tsum_empty
      _ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x := by
        refine lintegral_congr fun ξ => ?_
        let e : (C.p ⁻¹' {ξ}) ≃ U.abs_le_lem_6 ξ :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact (e.tsum_eq fun y => g' y).symm.trans (tsum_congr fun x => hg' x.1)
  · intro f
    constructor
    · intro hf x _
      have hN : O x ∈ 𝓝 (U.p x) := (hs x).1.mem_nhds (hO x)
      refine ((hf _ _ (hs x)).differentiableAt hN).congr_of_eventuallyEq ?_
      filter_upwards [hN] with η hη
      change f (IsSubmoduleMemPred4 U x (σ x) η : X) = f (σ x η)
      rw [convex_measure_eq_lem_3710 U ((hs x).2.2 η hη).1]
    · intro hf O' τ hτ ξ hξ
      let x : U.Ω := ⟨τ ξ, (hτ.2.2 ξ hξ).1⟩
      have hpx : U.p x = ξ := (hτ.2.2 ξ hξ).2
      have hd := hf x (hbase x x.2)
      have h_mvpoly_poly_eq_hyp_16 : ξ ∈ O x := hpx ▸ hO x
      have he : τ ξ = σ x ξ := by
        have := hx x
        rw [hpx] at this
        exact this.symm
      have hg := convex_measure_eq_lem_128 U h_step_hyp_47996 hτ (hs x) hξ h_mvpoly_poly_eq_hyp_16 he
      have hN : O x ∈ 𝓝 ξ := (hs x).1.mem_nhds h_mvpoly_poly_eq_hyp_16
      rw [show C.p x = ξ from hpx] at hd
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hg, hN] with η h1 h2
      change f (τ η) = f (IsSubmoduleMemPred4 U x (σ x) η : X)
      rw [convex_measure_eq_lem_3710 U ((hs x).2.2 η h2).1, h1]
  · exact fun g hg => (h_sum_hyp_258 g hg).2

end Arithmetic2.MilnorWood.CoreArithmeticNs144
