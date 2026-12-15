import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.Core.MatrixLinearNs1406
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X]

private lemma mvpoly_poly_exists_lem_254 {Y : Type} [TopologicalSpace Y] {m : ℕ} {W : MatrixLinearNs626 Y m} {f g : Y → ℂ} (hf : W.ComplexAnalyticNs154 f)
    (h : ∀ y ∈ W.Ω, f y = g y) : W.ComplexAnalyticNs154 g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h _ (hσ.2.2 ξ hξ).1).symm

theorem matrix_linear_prop_of_exp_norm_lem_2 (hl : CoreArithmeticNs134) (hT : WittSubspaceNs48) {n r : ℕ} {X' : Type} [TopologicalSpace X']
    {U V : MatrixLinearNs626 X (n + 1)} {J : X → ℂ} (hU : U.IsMatrixLinearEqPred1430) (hUV : U.IsCoeffEqZeroPred6 V J) (x : Fin r → X)
    (hxU : ∀ i, x i ∈ U.Ω) (π : X' → X) (d μ : ℕ) (hπ : U.AbelianHeightsNs8 π d) {L : X → ℝ} (hL : U.ConvexMeasureAlgebraNs L)
    {φ : X' → ℝ} (hφ : (V.pull π).ConvexMeasureAlgebraNs φ)
    (hB : ∀ f ∈ (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π), (∀ i z, π z = x i → (U.pull π).VanishesAt f z μ) →
      ∃ C : ℝ, ∀ w ∈ π ⁻¹' V.Ω, ‖f w‖ ^ 2 ≤ C * Real.exp (φ w)) :
    dim ((U.pull π).core_arithmetic_eq_lem_244 (L ∘ π)) ≤ dim ((V.pull π).core_arithmetic_eq_lem_244 φ) + r * (d * (μ + n).choose (n + 1)) := by
  classical
  have h_eq_hyp_304 := hl.cover (n + 1) X X' U π d hU.1 hπ
  have hU' : (U.pull π).IsMvpolyPolyAbsNeZeroPred2 := h_eq_hyp_304.1
  have h_step_hyp_25770 : (U.pull π).ConvexMeasureAlgebraNs (L ∘ π) := h_eq_hyp_304.2.2.2.2.2.1 L hL
  have hLc : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) :=
    ((hl.matrix_linear_prop_of_norm_lem_16 (n + 1) X' (U.pull π) hU').2.2.2.2.2.2.2.2 _ h_step_hyp_25770).1
  obtain ⟨h_step_hyp_36406, -, -, h_eq_hyp_8672⟩ := hl.change (n + 1) X U V J hU hUV
  obtain ⟨h_step_hyp_40604, h_step_hyp_57534, -, -, hφc⟩ := h_eq_hyp_8672 X' π d hπ
  obtain ⟨-, schemes_curves_eq_lem_3492, -, h_eq_hyp_7808⟩ := hφc (L ∘ π) hLc
  have hV' : (V.pull π).IsMvpolyPolyAbsNeZeroPred2 := (hl.cover (n + 1) X X' V π d h_step_hyp_36406.1 h_step_hyp_40604).1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, h_step_hyp_61992, _⟩, _⟩ := hUV
    rw [h_step_hyp_61992]; exact fun w hw => hw.1
  set A := Submodule.span ℂ ((U.pull π).core_arithmetic_eq_lem_244 (L ∘ π)) with h_step_hyp_60346
  set B := Submodule.span ℂ ((V.pull π).core_arithmetic_eq_lem_244 φ) with h_step_hyp_21066
  have h_eq_hyp_6916 : (A : Set (X' → ℂ)) = (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π) :=
    (hl.mass (n + 1) X' (U.pull π) hU').2.2.1 _
  have h_log_supp_eq_hyp_2 : Module.Finite ℂ A := ((hl.val_fld_2340 (n + 1) X' (U.pull π) hU').2 _ h_step_hyp_25770).2.1
  have h_finite_hyp_64 : Module.Finite ℂ B := ((hl.val_fld_2340 (n + 1) X' (V.pull π) hV').2 _ hφ).2.1
  have h_iff_hyp_24 : ∀ f : A, (f : X' → ℂ) ∈ (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π) := fun f => by
    rw [← h_eq_hyp_6916]; exact f.2
  let R : (X' → ℂ) →ₗ[ℂ] (X' → ℂ) :=
    { toFun := fun f => (π ⁻¹' V.Ω).indicator f
      map_add' := fun f g => by
        ext w; simp only [Set.indicator_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c f => by
        ext w; simp only [Set.indicator_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hR : ∀ f w, R f w = (π ⁻¹' V.Ω).indicator f w := fun _ _ => rfl
  have h_step_hyp_51774 : ∀ f, (U.pull π).ComplexAnalyticNs154 f → (V.pull π).ComplexAnalyticNs154 (R f) := fun f hf =>
    mvpoly_poly_exists_lem_254 (h_step_hyp_57534 f hf) fun y hy => (Set.indicator_of_mem (s := π ⁻¹' V.Ω) hy f).symm
  have h_mem_hyp_424 : ∀ f, ∀ w ∉ (V.pull π).Ω, R f w = 0 := fun f w hw => by
    exact Set.indicator_of_notMem (s := π ⁻¹' V.Ω) hw f
  let CoreArithmeticNs1730 := R ∘ₗ A.subtype
  have hrange : LinearMap.range CoreArithmeticNs1730 = Submodule.span ℂ ((V.pull π).core_arithmetic_eq_lem_244 (L ∘ π)) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      apply Submodule.subset_span
      obtain ⟨hfh, -, C, hC⟩ := h_iff_hyp_24 f
      refine ⟨h_step_hyp_51774 _ hfh, h_mem_hyp_424 _, C, fun w hw => ?_⟩
      simp only [CoreArithmeticNs1730, LinearMap.comp_apply, Submodule.subtype_apply, hR]
      rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
      exact hC w (hVU hw)
    · rw [Submodule.span_le]
      intro g hg
      obtain ⟨f, hf, hfg⟩ := schemes_curves_eq_lem_3492 g hg
      refine ⟨⟨f, by rw [← SetLike.mem_coe, h_eq_hyp_6916]; exact hf⟩, ?_⟩
      ext w
      simp only [CoreArithmeticNs1730, LinearMap.comp_apply, Submodule.subtype_apply, hR, Set.indicator_apply]
      split_ifs with hw
      · exact hfg hw
      · exact (hg.2.1 w hw).symm
  have hinj : Function.Injective CoreArithmeticNs1730 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker CoreArithmeticNs1730
    rw [hrange] at h1
    have h2 : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).core_arithmetic_eq_lem_244 (L ∘ π))) = Module.finrank ℂ A := h_eq_hyp_7808
    rw [h2] at h1
    have h3 : Module.finrank ℂ (LinearMap.ker CoreArithmeticNs1730) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp h3
  have hfin : ∀ i, (π ⁻¹' {x i}).Finite := fun i => Set.finite_of_encard_eq_coe (hπ.2 (x i) (hxU i))
  have hcard : ∀ i, Nat.card (π ⁻¹' {x i}) = d := fun i => by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hπ.2 (x i) (hxU i)]; rfl
  have : ∀ i, Finite (π ⁻¹' {x i}) := fun i => (hfin i).to_subtype
  let I := Σ i : Fin r, (π ⁻¹' {x i})
  have : Fintype I := Fintype.ofFinite I
  have h_mem_hyp_792 : ∀ f ∈ A, (U.pull π).ComplexAnalyticNs154 f := fun f hf => by
    rw [← SetLike.mem_coe, h_eq_hyp_6916] at hf; exact hf.1
  have h_eq_hyp_5496 : ∀ p : I, ∃ l : A →ₗ[ℂ] (Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ),
      ∀ f, l f = 0 → (U.pull π).VanishesAt f.1 p.2.1 μ := by
    rintro ⟨i, z, hz⟩
    have h_mem_hyp_2812 : z ∈ (U.pull π).Ω := by
      show π z ∈ U.Ω
      rw [show π z = x i from hz]; exact hxU i
    exact (hT (n + 1) μ X' (U.pull π) hU' z h_mem_hyp_2812).2.2 A h_mem_hyp_792
  choose l hlv using h_eq_hyp_5496
  let Φ : A →ₗ[ℂ] (I → Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ) := LinearMap.pi l
  let K := LinearMap.ker Φ
  let T := CoreArithmeticNs1730 ∘ₗ K.subtype
  have h_inj_hyp_76 : Function.Injective T := hinj.comp Subtype.val_injective
  have h_step_hyp_44922 : LinearMap.range T ≤ B := by
    rintro _ ⟨f, rfl⟩
    apply Submodule.subset_span
    have core_arithmetic_eq_zero_lem_46 : ∀ p, l p f.1 = 0 := fun p => by
      have := congrFun (LinearMap.mem_ker.mp f.2) p
      simpa [Φ] using this
    have h_mem_hyp_1406 : ∀ i z, π z = x i → (U.pull π).VanishesAt (f.1 : X' → ℂ) z μ := fun i z hz =>
      hlv ⟨i, z, hz⟩ f.1 (core_arithmetic_eq_zero_lem_46 _)
    obtain ⟨C, hC⟩ := hB _ (h_iff_hyp_24 f.1) h_mem_hyp_1406
    refine ⟨h_step_hyp_51774 _ (h_iff_hyp_24 f.1).1, h_mem_hyp_424 _, C, fun w hw => ?_⟩
    simp only [T, CoreArithmeticNs1730, LinearMap.comp_apply, Submodule.subtype_apply, hR]
    rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
    exact hC w hw
  have hK : Module.finrank ℂ K ≤ Module.finrank ℂ B := by
    rw [← LinearMap.finrank_range_of_inj h_inj_hyp_76]
    exact Submodule.finrank_mono h_step_hyp_44922
  have hΦ : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * (μ + n).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_eq_nat_card, Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show μ + (n + 1) - 1 = μ + n by omega]; ring
  have hrn : Module.finrank ℂ (LinearMap.range Φ) + Module.finrank ℂ K = Module.finrank ℂ A :=
    LinearMap.finrank_range_add_finrank_ker Φ
  show Module.finrank ℂ A ≤ Module.finrank ℂ B + _
  omega

end Arithmetic2.MilnorWood.Core.MatrixLinearNs1406
