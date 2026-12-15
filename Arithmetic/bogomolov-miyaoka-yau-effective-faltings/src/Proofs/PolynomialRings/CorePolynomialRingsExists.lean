import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic2.MilnorWood.Core
open Hyperbolic (Space2)

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

private lemma polynomial_rings_exists_lem_182 (l : CoreArithmeticNs134) {V : MatrixLinearNs626 Y m} (hV : V.IsMvpolyPolyAbsNeZeroPred2) {x : Y} (hx : x ∈ V.Ω) :
    ∃ (r : ℝ) (σ : Space2 m → Y), 0 < r ∧ V.IsDiffOnDiffMemPred (ball (V.p x) r) σ ∧ σ (V.p x) = x := by
  obtain ⟨-, -, hsplit, -⟩ := l.deriv_sum_eq_of_analytic_lem m Y V hV
  have hopen : IsOpen {ξ : Space2 m | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (V.p x) (hV.2.1 x hx)
  obtain ⟨σ, hσ, hbij⟩ := hsplit (ball (V.p x) r) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  obtain ⟨i, -, hi⟩ := (hbij (V.p x) (mem_ball_self hr)).surjOn (show x ∈ V.abs_le_lem_6 (V.p x) from ⟨hx, rfl⟩)
  exact ⟨r, σ i, hr, hσ i, hi⟩

private lemma polynomial_rings_mem_lem_320 (l : CoreArithmeticNs134) {V : MatrixLinearNs626 Y m} (hV : V.IsMvpolyPolyAbsNeZeroPred2) {x : Y}
    (hx : x ∈ V.Ω) : connectedComponentIn V.Ω x ∈ 𝓝[V.Ω] x := by
  obtain ⟨hcont, -, -, hloc, -⟩ := l.deriv_sum_eq_of_analytic_lem m Y V hV
  obtain ⟨r, σ, hr, hσ, h_step_hyp_32424⟩ := polynomial_rings_exists_lem_182 l hV hx
  have hsub : σ '' ball (V.p x) r ⊆ connectedComponentIn V.Ω x := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨V.p x, mem_ball_self hr, h_step_hyp_32424⟩ ?_
    · exact (convex_ball _ _).isPreconnected.image _ hσ.2.1
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact (hσ.2.2 ξ hξ).1
  have h₁ : ∀ᶠ y in 𝓝[V.Ω] x, σ (V.p y) = y := by
    have h := hloc _ σ hσ (V.p x) (mem_ball_self hr)
    rwa [h_step_hyp_32424] at h
  have h₂ : ∀ᶠ y in 𝓝[V.Ω] x, V.p y ∈ ball (V.p x) r := (hcont x hx) (ball_mem_nhds _ hr)
  filter_upwards [h₁, h₂] with y hy hyb
  exact hsub ⟨V.p y, hyb, hy⟩

private lemma polynomial_rings_exists_lem_762 (l : CoreArithmeticNs134) {V : MatrixLinearNs626 Y m} (hV : V.IsMvpolyPolyAbsNeZeroPred2) :
    ∃ T : Set Y, T.Countable ∧ T ⊆ V.Ω ∧
      ∀ y ∈ V.Ω, ∃ x ∈ T, connectedComponentIn V.Ω y = connectedComponentIn V.Ω x := by
  obtain ⟨⟨-, mvpoly_poly_supp_mem_lem_114, -⟩, -⟩ := l.mass m Y V hV
  let W : V.Ω → Set V.Ω := fun x => Subtype.val ⁻¹' connectedComponentIn V.Ω x
  have hW : ∀ x, IsOpen (W x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hxy : connectedComponentIn V.Ω x = connectedComponentIn V.Ω y := connectedComponentIn_eq hy
    show Subtype.val ⁻¹' connectedComponentIn V.Ω x ∈ 𝓝 y
    rw [hxy, preimage_coe_mem_nhds_subtype]
    exact polynomial_rings_mem_lem_320 l hV y.2
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  refine ⟨Subtype.val '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro y hy
    have hmem : (⟨y, hy⟩ : V.Ω) ∈ ⋃ x ∈ S, W x := by
      rw [hSU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_connectedComponentIn hy⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hmem
    exact ⟨x, ⟨x, hx, rfl⟩, (connectedComponentIn_eq hyx).symm⟩

private lemma polynomial_rings_ne_zero_lem_422 (l : CoreArithmeticNs134) {V : MatrixLinearNs626 Y m} (hV : V.IsMvpolyPolyAbsNeZeroPred2) {x : Y} (hx : x ∈ V.Ω) :
    volume (V.p '' V.Ω) ≠ 0 := by
  obtain ⟨r, σ, hr, hσ, -⟩ := polynomial_rings_exists_lem_182 l hV hx
  intro h
  refine (measure_ball_pos volume (V.p x) hr).ne' (measure_mono_null ?_ h)
  intro ξ hξ
  exact ⟨σ ξ, (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩

theorem polynomial_rings_eq_lem_3098 : IsPolynomialRingsEqPred1702 := by
  intro l v us iso detDef_26 n X _ A U hU hA
  obtain ⟨c, hc⟩ := us (n + 1) U.Δ
  have h_eq_hyp_6454 : ∀ j, (U.pull (A.proj j)).IsMvpolyPolyAbsNeZeroPred2 := fun j =>
    (l.cover (n + 1) X (A.CoreArithmeticNs172 j) U (A.proj j) _ hU.1 ((v X A j).2.1 (n + 1) U)).1
  have hsep : ∀ j, (U.pull (A.proj j)).ArtinGaloisNs3030 c := fun j => hc _ _ (h_eq_hyp_6454 j) rfl
  refine ⟨c, fun μ => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  choose T h_mem_hyp_1064 h_ideal_mem_hyp_60 hT using fun j => polynomial_rings_exists_lem_762 l (h_eq_hyp_6454 j)
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  apply polynomial_rings_ne_zero_lem_422 l hU.1 hx₀
  refine measure_mono_null (t := ⋃ j, ⋃ z ∈ T j, (U.p ∘ A.proj j) ''
    {w ∈ ((U.pull (A.proj j)).comp z).Ω | ((U.pull (A.proj j)).comp z).ConvexMeasureNs280 c w μ}) ?_
    (measure_iUnion_null fun j => (measure_biUnion_null_iff (h_mem_hyp_1064 j)).2 fun z hz => coeff_ne_zero_of_val_lem j z (h_ideal_mem_hyp_60 j hz))
  rintro _ ⟨x, hx, rfl⟩
  have h_step_hyp_11710 : (A.proj 0 ⁻¹' {x}).Nonempty := by
    rw [← Set.encard_ne_zero, ((v X A 0).2.1 (n + 1) U).2 x hx]
    exact_mod_cast (v X A 0).1.ne'
  obtain ⟨y₀, hy₀⟩ := h_step_hyp_11710
  obtain ⟨z₀, rfl⟩ := Quotient.mk''_surjective y₀
  have hπ : A.π z₀ = x := hy₀
  have hz₀ : A.π z₀ ∈ U.Ω := hπ ▸ hx
  obtain ⟨j, hfin⟩ := iso (n + 1) c μ X A U z₀ hU.1 hA hsep hz₀
  have hy : (Quotient.mk'' z₀ : A.CoreArithmeticNs172 j) ∈ (U.pull (A.proj j)).Ω := hz₀
  have h_step_hyp_39224 := (detDef_26 n c μ (A.CoreArithmeticNs172 j) (U.pull (A.proj j)) (h_eq_hyp_6454 j) (hsep j) _ hy hfin).2
  obtain ⟨z, h_eq_hyp_6356, hcomp⟩ := hT j _ hy
  have hreg : (U.pull (A.proj j)).comp (Quotient.mk'' z₀) = (U.pull (A.proj j)).comp z := by
    unfold MatrixLinearNs626.comp
    rw [hcomp]
  rw [hreg] at h_step_hyp_39224
  refine mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨z, h_eq_hyp_6356, Quotient.mk'' z₀, ⟨?_, h_step_hyp_39224⟩, congrArg U.p hπ⟩⟩
  show _ ∈ connectedComponentIn _ z
  rw [← hcomp]
  exact mem_connectedComponentIn hy

end Arithmetic2.MilnorWood.Core
