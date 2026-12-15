module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEqPart2
import Proofs.ConvexMeasure.CoreArithmeticNs3408MatrixLinearEq

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs398
variable {K K' : Set EuclideanPlaneR2} {p : EuclideanPlaneR2}

theorem core_arithmetic_lt_lem_608 (h : K' ⊆ K) (coeff_ne_zero_of_val_lem : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : coreArithmeticDef_100 K' θ < coreArithmeticDef_100 K θ) : integralDef_36 K' < integralDef_36 K := by
  obtain ⟨y, hy, h_step_hyp_24312⟩ :=
    ((CoreArithmeticNs3408.tensor_liouville_eq_lem_98 K).sub (CoreArithmeticNs3408.tensor_liouville_eq_lem_98 K')).exists_mem_Ico₀
      Real.two_pi_pos θ
  simp only [Pi.sub_apply] at h_step_hyp_24312
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos (cont_abs_eq_lem_2 (hK.subset h)).continuousOn (cont_abs_eq_lem_2 hK).continuousOn
    (fun x _ => CoreArithmeticNs3408.tensor_liouville_le_lem_196 h coeff_ne_zero_of_val_lem hK x) ⟨y, Set.Ico_subset_Icc_self hy, by linarith⟩
  unfold integralDef_36; linarith

def MatrixLinearNs1664 (K : Set EuclideanPlaneR2) (p : EuclideanPlaneR2) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧
    ∀ q ∈ K, ρ * coreArithmeticDef_940 θ q + η * dist q p ^ 2 ≤ ρ * coreArithmeticDef_940 θ p

theorem MatrixLinearNs1664.core_arithmetic_lt_lem_160 (hp : MatrixLinearNs1664 K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (coeff_ne_zero_of_val_lem : (K \ Metric.ball p r).Nonempty) : integralDef_36 (K \ Metric.ball p r) < integralDef_36 K := by
  obtain ⟨h_nat_deg_eq_hyp_32, ρ, θ, η, hρ, hη, hq⟩ := hp
  obtain ⟨q₀, hq₀⟩ := coeff_ne_zero_of_val_lem
  have hd : ∀ q ∈ K \ Metric.ball p r, ρ * coreArithmeticDef_940 θ q + η * r ^ 2 ≤ ρ * coreArithmeticDef_940 θ p :=
    fun q h_step_hyp_29984 => by
      have h1 : r ≤ dist q p := not_lt.1 h_step_hyp_29984.2
      nlinarith [hq q h_step_hyp_29984.1, mul_le_mul_of_nonneg_left (mul_self_le_mul_self hr.le h1) hη.le]
  have h_le_hyp_10960 : 0 < ρ := hρ.lt_of_ne fun h0 => by
    subst h0; linarith [hd q₀ hq₀, mul_pos hη (pow_pos hr 2)]
  refine core_arithmetic_lt_lem_608 Set.sdiff_subset ⟨q₀, hq₀⟩ hK (θ := θ) ?_
  calc coreArithmeticDef_100 (K \ Metric.ball p r) θ ≤ coreArithmeticDef_940 θ p - η * r ^ 2 / ρ :=
        CoreArithmeticNs3408.tensor_liouville_le_lem_72 ⟨q₀, hq₀⟩ fun q h_step_hyp_29984 => by
          refine le_of_mul_le_mul_left ?_ h_le_hyp_10960
          rw [mul_sub, mul_div_cancel₀ _ h_le_hyp_10960.ne']
          linarith [hd q h_step_hyp_29984]
    _ < coreArithmeticDef_940 θ p := by linarith [div_pos (by positivity : 0 < η * r ^ 2) h_le_hyp_10960]
    _ ≤ coreArithmeticDef_100 K θ := CoreArithmeticNs3408.tensor_liouville_le_lem_12 hK h_nat_deg_eq_hyp_32 θ

private theorem core_arithmetic_prop_of_norm_lem_10 (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, coreArithmeticDef_940 θ q + η * ‖q‖ ^ 2 ≤ coreArithmeticDef_940 θ p + η * ‖p‖ ^ 2) : MatrixLinearNs1664 K p := by
  obtain ⟨ρ, φ, hρ, ha, hb⟩ : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ ρ * Real.cos φ = Real.cos θ + 2 * η * p 0 ∧
      ρ * Real.sin φ = Real.sin θ + 2 * η * p 1 :=
    ⟨_, _, norm_nonneg _, Complex.norm_mul_cos_arg ⟨_, _⟩, Complex.norm_mul_sin_arg ⟨_, _⟩⟩
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have h1 := h q hq
  simp only [coreArithmeticDef_940, PiLp.sub_apply, dist_eq_norm, CoreArithmeticNs3408.euclid_norm_eq_lem] at h1 ⊢
  linear_combination h1 + (q 0 - p 0) * ha + (q 1 - p 1) * hb

theorem core_arithmetic_le_of_compact_lem (hK : IsCompact K) (coeff_ne_zero_of_val_lem : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset EuclideanPlaneR2, P.Nonempty ∧ (∀ p ∈ P, MatrixLinearNs1664 K p) ∧ integralDef_36 K - ε ≤ integralDef_36 P := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, h_norm_sum_lt_hyp⟩ : ∃ δ, 0 < δ ∧ Real.pi * δ = ε / 2 :=
    ⟨ε / 2 / Real.pi, by positivity, mul_div_cancel₀ _ Real.pi_ne_zero⟩
  have hη : 0 < δ / R ^ 2 := by positivity
  have h_step_hyp_39768 : IsBounded {p | MatrixLinearNs1664 K p} := hK.isBounded.subset fun p hp => hp.1
  have key : ∀ θ, ∃ p ∈ {p | MatrixLinearNs1664 K p}, coreArithmeticDef_100 K θ ≤ coreArithmeticDef_940 θ p + δ := fun θ => by
    have hc : Continuous fun q : EuclideanPlaneR2 => coreArithmeticDef_940 θ q + δ / R ^ 2 * ‖q‖ ^ 2 := by
      unfold coreArithmeticDef_940; fun_prop
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn coeff_ne_zero_of_val_lem hc.continuousOn
    have hm := isMaxOn_iff.1 hmax
    refine ⟨p, core_arithmetic_prop_of_norm_lem_10 hp hη hm, CoreArithmeticNs3408.tensor_liouville_le_lem_72 coeff_ne_zero_of_val_lem fun q hq => ?_⟩
    have h2 : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hRK p hp, norm_nonneg p]
    nlinarith [hm q hq, mul_nonneg hη.le (sq_nonneg ‖q‖), mul_le_mul_of_nonneg_left h2 hη.le,
      div_mul_cancel₀ δ (pow_pos hR 2).ne']
  have h_le_hyp_5670 := CoreArithmeticNs3408.convex_measure_le_lem_1544 hK.isBounded h_step_hyp_39768 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := key θ
    rw [CoreArithmeticNs3408.tensor_liouville_eq_zero_lem_46, add_zero]
    linarith [CoreArithmeticNs3408.tensor_liouville_le_lem_12 h_step_hyp_39768 hp θ]
  obtain ⟨S, h_nonempty_hyp_44, h_step_hyp_17984, hS⟩ := convex_measure_le_lem_4130 h_step_hyp_39768 (let ⟨p, hp, _⟩ := key 0; ⟨p, hp⟩)
    (half_pos hε)
  exact ⟨S, h_nonempty_hyp_44, fun p hp => h_step_hyp_17984 hp, by linarith⟩

variable {B : Type} [Fintype B]

structure CoreArithmeticNs3618 (K : B → Set EuclideanPlaneR2) (ε : ℝ) (P : B → Finset EuclideanPlaneR2) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  val_fld_704 : 0 < γ₀
  mem : ∀ b, (P b : Set EuclideanPlaneR2) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ integralDef_36 (K b) - ε ≤ integralDef_36 (P b)
  IsMatrixLePred24 : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  abelian_heights_eq_lem_3072 : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ integralDef_36 (K b) - integralDef_36 (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

private theorem cont_eventually_lem_6 (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have h : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝 (c * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  exact h.eventually (eventually_le_nhds (by rwa [mul_zero]))

theorem core_arithmetic_exists_of_compact_lem (K : B → Set EuclideanPlaneR2) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P r γ₀, CoreArithmeticNs3618 K ε P r γ₀ := by
  classical
  have hS : ∀ b, ∃ P : Finset EuclideanPlaneR2, ((K b).Subsingleton → P = ∅) ∧
      (¬(K b).Subsingleton → P.Nonempty ∧ integralDef_36 (K b) - ε ≤ integralDef_36 P) ∧
      ∀ p ∈ P, MatrixLinearNs1664 (K b) p ∧ (K b).Nontrivial := fun b => by
    by_cases h : (K b).Subsingleton
    · exact ⟨∅, fun _ => rfl, fun h' => (h' h).elim, by simp⟩
    · obtain ⟨P, coeff_ne_zero_of_val_lem, hs, hV⟩ := core_arithmetic_le_of_compact_lem (hK b).2 (hK b).1 hε
      exact ⟨P, fun h' => (h h').elim, fun _ => ⟨coeff_ne_zero_of_val_lem, hV⟩,
        fun p hp => ⟨hs p hp, Set.not_subsingleton_iff.1 h⟩⟩
  choose P h_step_hyp_61922 h_step_hyp_58338 hPs using hS
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p _ =>
      (eventually_all_finset _).2 fun q _ =>
        eventually_imp_distrib_left.2 fun hpq => cont_eventually_lem_6 2 (dist_pos.2 hpq)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => by
      obtain ⟨q, hq, hqp⟩ := (hPs b p hp).2.exists_ne p
      exact (cont_eventually_lem_6 1 (dist_pos.2 hqp)).mono fun r h =>
        ⟨q, hq, fun hb => by linarith [Metric.mem_ball.1 hb]⟩
  obtain ⟨r, ⟨happ, hout, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩, hr0⟩ := ((h1.and (h2.and
    (cont_eventually_lem_6 ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have hg : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b,
      2 * γ ≤ integralDef_36 (K b) - integralDef_36 (K b \ Metric.ball p r) :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => cont_eventually_lem_6 2
      (sub_pos.2 ((hPs b p hp).1.core_arithmetic_lt_lem_160 (hK b).2.isBounded hr0 (hout b p hp)))
  obtain ⟨γ₀, val_fld_2332, hγ⟩ := (hg.and self_mem_nhdsWithin).exists
  exact ⟨P, r, γ₀, ⟨hr0, hγ, fun b p hp => (hPs b p hp).1.1, h_step_hyp_61922, h_step_hyp_58338, happ, hout, val_fld_2332,
    by rw [← mul_assoc]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560⟩⟩

theorem CoreArithmeticNs3618.core_arithmetic_exists_of_compact_lem_4 {K : B → Set EuclideanPlaneR2} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlaneR2}
    (h : CoreArithmeticNs3618 K ε P r γ₀) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset EuclideanPlaneR2)
    (hS : ∀ b, (S b : Set EuclideanPlaneR2) ⊆ K b) (b : B) :
    ∃ V : Finset EuclideanPlaneR2, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set EuclideanPlaneR2) ⊆ K b ∧ integralDef_36 (K b) - γ₀ ≤ integralDef_36 V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  choose o ho using h.out b
  obtain ⟨N, h_ne_zero_hyp_106, val_fld_532, h_step_hyp_50254⟩ := convex_measure_le_lem_4130 (hK b).2.isBounded (hK b).1 h.val_fld_704
  refine ⟨N ∪ S b ∪ P b ∪ (P b).attach.image fun p => o p.1 p.2, h_ne_zero_hyp_106.mono fun x hx => by simp [hx],
    fun x hx => by simp [hx], fun x hx => by simp [hx], ?_,
    h_step_hyp_50254.trans (abs_le_lem_514 (fun x hx => by simp [hx]) (Finset.finite_toSet _).isBounded),
    fun p hp => ⟨o p hp, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _
      ⟨p, hp⟩)), (ho p hp).2⟩⟩
  simp only [Finset.coe_union, Finset.coe_image]
  exact Set.union_subset (Set.union_subset (Set.union_subset val_fld_532 (hS b)) (h.mem b))
    (Set.image_subset_iff.2 fun p _ => (ho p.1 p.2).1)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs398
