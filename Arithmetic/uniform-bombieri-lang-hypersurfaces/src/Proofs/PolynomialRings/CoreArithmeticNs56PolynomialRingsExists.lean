import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14
import Proofs.CoreArithmetic.CoreArithmeticNs1192DiffOnDiff
import Proofs.CoreArithmetic.CoreArithmeticNs3064CoreArithmetic2168
import Proofs.CoreArithmetic.CoreArithmeticNs268ConvexMeasureNs564

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)
open ConvexMeasureNs1032.CoreArithmeticNs640.CoreArithmeticNs1192 ConvexMeasureNs1032.CoreArithmeticNs640.CoreArithmeticNs3064 ConvexMeasureNs1032.CoreArithmeticNs640.CoreArithmeticNs268

private theorem MatrixLinearNs626.polynomial_rings_exists_lem_720 (hS : IsMvpolyPolyDerivNeZeroPred) {X : Type} [TopologicalSpace X] {n : ℕ} (U : MatrixLinearNs626 X n)
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h_step_hyp_61992 : IsOpen U.Ω) {x : X} (hx : x ∈ U.Ω) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x := by
  obtain ⟨hpc, -, h_coeff_eq_hyp_48, matrix_linear_eq_of_mvpoly_poly_lem_12, -⟩ := hS n X U hU
  have hΔ : MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1 x hx
  have hopen : IsOpen {ζ : Hyperbolic.Space2 n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨r, hr, core_arithmetic_eq_lem_22782⟩ := Metric.isOpen_iff.mp hopen (U.p x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := h_coeff_eq_hyp_48 (Metric.ball (U.p x) r) Metric.isOpen_ball (convex_ball _ r) fun ζ hζ => core_arithmetic_eq_lem_22782 hζ
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (Metric.mem_ball_self hr)).surjOn (show x ∈ U.abs_le_lem_6 (U.p x) from ⟨hx, rfl⟩)
  replace hi : σ i (U.p x) = x := hi
  have h_cont_hyp_160 : ContinuousAt (σ i) (U.p x) :=
    (hσ i).2.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hN' : σ i ⁻¹' N ∈ 𝓝 (U.p x) := h_cont_hyp_160.preimage_mem_nhds (by rwa [hi])
  obtain ⟨s, hs, hsN⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hN' (Metric.ball_mem_nhds (U.p x) hr))
  have hsr : Metric.ball (U.p x) s ⊆ Metric.ball (U.p x) r := fun ζ hζ => (hsN hζ).2
  have h_ne_zero_hyp_1246 : U.IsDiffOnDiffMemPred (Metric.ball (U.p x) s) (σ i) :=
    ⟨Metric.isOpen_ball, (hσ i).2.1.mono hsr, fun ζ hζ => (hσ i).2.2 ζ (hsr hζ)⟩
  refine ⟨σ i '' Metric.ball (U.p x) s, ?_, (convex_ball _ s).isPreconnected.image _ h_ne_zero_hyp_1246.2.1, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact (hsN hζ).1
  · have h1 := matrix_linear_eq_of_mvpoly_poly_lem_12 _ _ h_ne_zero_hyp_1246 (U.p x) (Metric.mem_ball_self hs)
    rw [hi, nhdsWithin_eq_nhds.mpr (h_step_hyp_61992.mem_nhds hx)] at h1
    have h2 : ∀ᶠ x' in 𝓝 x, U.p x' ∈ Metric.ball (U.p x) s :=
      (hpc.continuousAt (h_step_hyp_61992.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ hs)
    filter_upwards [h1, h2] with x' h_eq_hyp_8490 h2'
    exact ⟨U.p x', h2', h_eq_hyp_8490⟩

theorem polynomial_rings_eq_lem_1946 : IsMatrixLinearEqPred14 := by
  intro hL hC n d m X _ U y hU h_step_hyp_61992 hy hm
  obtain ⟨mvpoly_poly_submodule_exists_lem_6, hconn⟩ := hU
  set E := coreArithmeticDef_250 (d + 2) m hm with h_step_hyp_46612
  obtain ⟨-, -, -, -, hE, -⟩ := hC n d X U y mvpoly_poly_submodule_exists_lem_6 hy
  obtain ⟨h_closed_hyp_24, h_step_hyp_54654⟩ := hE E
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨z₀, hz₀⟩ : ((E.proj y) ⁻¹' {x₀}).Nonempty := by
    rw [← Set.encard_pos, h_step_hyp_54654.2 x₀ hx₀]
    exact_mod_cast E.deg_pos
  have h_mem_hyp_4306 : E.proj y z₀ ∈ U.Ω := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz₀
    rw [hz₀]; exact hx₀
  obtain ⟨e, he, hcov, hcard⟩ := ncard_lt_lem_4 (E.proj y) U.Ω E.deg h_step_hyp_61992 hconn
    (fun x hx N hN => MatrixLinearNs626.polynomial_rings_exists_lem_720 hL.deriv_sum_eq_of_analytic_lem U mvpoly_poly_submodule_exists_lem_6 h_step_hyp_61992 hx hN) h_step_hyp_54654.1 h_step_hyp_54654.2 z₀
    h_mem_hyp_4306
  set C := connectedComponentIn (E.proj y ⁻¹' U.Ω) z₀ with h_step_hyp_33144
  set π : C → X := E.proj y ∘ Subtype.val with h_step_hyp_21618
  have h_ideal_hyp_106 : Continuous π := h_closed_hyp_24.comp continuous_subtype_val
  have h_step_hyp_9298 : U.AbelianHeightsNs8 π e := ⟨hcov, hcard⟩
  have hsub : ∀ w : C, π w ∈ U.Ω := fun w => (connectedComponentIn_subset (E.proj y ⁻¹' U.Ω) z₀ w.2 : _)
  have hyi : ∀ i, U.ComplexAnalyticNs154 fun x => y x i := fun i => (hy.2.2 i).1
  refine ⟨C, inferInstance, π, e, he, h_step_hyp_9298, h_ideal_hyp_106, ⟨(hL.cover n X C U π e mvpoly_poly_submodule_exists_lem_6 h_step_hyp_9298).1, ?_⟩, ?_, ?_⟩
  · have : (U.pull π).Ω = Set.univ := Set.eq_univ_of_forall hsub
    rw [this]
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp
      (isConnected_connectedComponentIn_iff.mpr h_mem_hyp_4306)
    exact isConnected_univ
  · refine ⟨E, fun w => w.1.1.2, by fun_prop, fun w => w.1.2.symm, fun w w' hw => ?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Prod.fst hw) (congrArg Prod.snd hw)))
  · intro i j hij
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ w : C, (w.1.1.2 : ArtinGaloisNs14 (d + 2) m).1.2 ⟨(i, j), hij⟩ ^ m = y (π w) i - y (π w) j := by
      intro w
      have h1 := (w.1.1.2 : ArtinGaloisNs14 (d + 2) m).2 ⟨(i, j), hij⟩
      have h2 : y w.1.1.1 = E.q w.1.1.2 := w.1.2
      rw [h1]
      exact congrArg₂ (· - ·) (congrFun h2 i).symm (congrFun h2 j).symm
    have hrc : Continuous fun w : C => (w.1.1.2 : ArtinGaloisNs14 (d + 2) m).1.2 ⟨(i, j), hij⟩ :=
      (continuous_apply _).comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp ((continuous_subtype_val : Continuous (Subtype.val : E.Over y → X × E.E)).comp
          continuous_subtype_val))))
    have coeff_ne_zero_of_val_lem : ∀ x, y x i - y x j ≠ 0 := fun x h => hij ((hy.2.1 x).1 (sub_eq_zero.mp h))
    refine ⟨fun w => (w.1.1.2 : ArtinGaloisNs14 (d + 2) m).1.2 ⟨(i, j), hij⟩, ⟨?_, ?_⟩, fun w _ => witt_subspace_prop_of_mvpoly_poly_lem_138 w⟩
    · intro O σ hσ
      have hs : U.IsDiffOnDiffMemPred O (π ∘ σ) := ⟨hσ.1, h_ideal_hyp_106.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact diff_on_diff_prop_lem_28 hm hσ.1 (hrc.comp_continuousOn hσ.2.1)
        ((hyi i O _ hs).sub (hyi j O _ hs)) (fun ξ _ => witt_subspace_prop_of_mvpoly_poly_lem_138 (σ ξ)) (fun ξ _ => coeff_ne_zero_of_val_lem _)
    · obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, h_eq_hyp_6194, heq, -⟩ := hL.matrix_linear_prop_of_norm_lem_16 n X U mvpoly_poly_submodule_exists_lem_6
      have hneg : U.MatrixLinearNs1264 fun _ => -1 := by simpa using matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.C (-1))
      have hg : U.MatrixLinearNs1264 fun x => y x i - y x j :=
        heq _ _ (h_eq_hyp_6194 _ _ (hy.2.2 i) (h_eq_hyp_6194 _ _ hneg (hy.2.2 j)).2).1 (fun x _ => by
          simp only [Pi.add_apply, Pi.mul_apply]; ring)
      obtain ⟨b, K', hK'⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_444 U.Δ).2
      obtain ⟨a, K, hK⟩ := hg.2
      refine ⟨a, max 1 K' ^ a + K, fun w hw => ?_⟩
      have hw' : π w ∈ U.Ω := hw
      change ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ ^ a * ‖_‖ ≤ _ * (1 + matrixNormSumDef (U.p (π w))) ^ (a * (U.Δ.totalDegree + 1))
      set t := ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ with ht
      set P := 1 + matrixNormSumDef (U.p (π w)) with hP
      set D := U.Δ.totalDegree
      have hP1 : 1 ≤ P := by
        have : 0 ≤ matrixNormSumDef (U.p (π w)) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have h_step_hyp_9322 : 1 ≤ P ^ (D + 1) := one_le_pow₀ hP1
      have matrix_linear_exists_lem_1318 : 0 ≤ t := norm_nonneg _
      have val_prod_le_lem_4 : t ^ b * t ≤ K' * P ^ (b * (D + 1)) := hK' _ hw'
      have h_step_hyp_22374 : t ≤ max 1 K' * P ^ (D + 1) := by
        rcases le_or_gt t (P ^ (D + 1)) with h | h
        · exact h.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        · have hQb : P ^ (b * (D + 1)) ≤ t ^ b := by
            rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h.le b
          have h_lt_hyp_1390 : 0 < t ^ b := pow_pos (lt_of_le_of_lt (by positivity) h) b
          have h_le_hyp_6014 : 0 ≤ K' := by
            by_contra h_eventually_hyp_108
            replace h_eventually_hyp_108 := not_le.mp h_eventually_hyp_108
            have : K' * P ^ (b * (D + 1)) < 0 := mul_neg_of_neg_of_pos h_eventually_hyp_108 (by positivity)
            nlinarith [mul_nonneg h_lt_hyp_1390.le matrix_linear_exists_lem_1318]
          have : t ≤ K' := by
            by_contra hlt
            replace hlt := not_le.mp hlt
            have := mul_lt_mul_of_pos_left hlt h_lt_hyp_1390
            nlinarith [mul_le_mul_of_nonneg_left hQb h_le_hyp_6014]
          exact this.trans ((le_max_right 1 K').trans (le_mul_of_one_le_right (by positivity) h_step_hyp_9322))
      have hr : ‖(w.1.1.2 : ArtinGaloisNs14 (d + 2) m).1.2 ⟨(i, j), hij⟩‖ ≤ 1 + ‖y (π w) i - y (π w) j‖ := by
        rcases le_or_gt ‖(w.1.1.2 : ArtinGaloisNs14 (d + 2) m).1.2 ⟨(i, j), hij⟩‖ 1 with h | h
        · linarith [norm_nonneg (y (π w) i - y (π w) j)]
        · have := le_self_pow₀ h.le hm.ne'
          rw [← norm_pow, witt_subspace_prop_of_mvpoly_poly_lem_138 w] at this
          linarith
      have h_step_hyp_46626 : t ^ a * ‖y (π w) i - y (π w) j‖ ≤ K * P ^ (a * (D + 1)) := hK _ hw'
      have core_arithmetic_prop_lem_2528 : t ^ a ≤ max 1 K' ^ a * P ^ (a * (D + 1)) := by
        rw [mul_comm a, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ matrix_linear_exists_lem_1318 h_step_hyp_22374 a
      calc t ^ a * ‖(w.1.1.2 : ArtinGaloisNs14 (d + 2) m).1.2 ⟨(i, j), hij⟩‖
          ≤ t ^ a * (1 + ‖y (π w) i - y (π w) j‖) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = t ^ a + t ^ a * ‖y (π w) i - y (π w) j‖ := by ring
        _ ≤ max 1 K' ^ a * P ^ (a * (D + 1)) + K * P ^ (a * (D + 1)) := add_le_add core_arithmetic_prop_lem_2528 h_step_hyp_46626
        _ = (max 1 K' ^ a + K) * P ^ (a * (D + 1)) := by ring

end Arithmetic2.MilnorWood.CoreArithmeticNs56
