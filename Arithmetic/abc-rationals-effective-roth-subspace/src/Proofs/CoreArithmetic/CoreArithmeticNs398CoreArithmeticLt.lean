module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEq
import Proofs.ConvexMeasure.CoreArithmeticNs3408IntegralEq332

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs398
variable {K K' : Set EuclideanPlaneR2} {p : EuclideanPlaneR2}

theorem core_arithmetic_lt_lem_608 (h : K' ⊆ K) (coeff_ne_zero_of_val_lem : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : coreArithmeticDef_100 K' θ < coreArithmeticDef_100 K θ) : integralDef_36 K' < integralDef_36 K := by
  have hper : Function.Periodic (fun θ => coreArithmeticDef_100 K θ - coreArithmeticDef_100 K' θ) (2 * Real.pi) :=
    (CoreArithmeticNs3408.tensor_liouville_eq_lem_98 K).sub (CoreArithmeticNs3408.tensor_liouville_eq_lem_98 K')
  obtain ⟨φ, hφ, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
    (cont_abs_eq_lem_2 (hK.subset h)).continuousOn (cont_abs_eq_lem_2 hK).continuousOn
    (fun θ _ => CoreArithmeticNs3408.tensor_liouville_le_lem_196 h coeff_ne_zero_of_val_lem hK θ) ⟨φ, Set.Ico_subset_Icc_self hφ, by linarith⟩
  unfold integralDef_36
  linarith

def MatrixLinearNs1664 (K : Set EuclideanPlaneR2) (p : EuclideanPlaneR2) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧ ∀ q ∈ K, ρ * coreArithmeticDef_940 θ q + η * dist q p ^ 2 ≤ ρ * coreArithmeticDef_940 θ p

theorem MatrixLinearNs1664.core_arithmetic_lt_lem_160 (hp : MatrixLinearNs1664 K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (coeff_ne_zero_of_val_lem : (K \ Metric.ball p r).Nonempty) : integralDef_36 (K \ Metric.ball p r) < integralDef_36 K := by
  obtain ⟨h_nat_deg_eq_hyp_32, ρ, θ, η, hρ, hη, hmax⟩ := hp
  have h_norm_le_hyp_172 : ∀ q ∈ K \ Metric.ball p r, ρ * coreArithmeticDef_940 θ q + η * r ^ 2 ≤ ρ * coreArithmeticDef_940 θ p := fun q hq => by
    have hd : r ≤ dist q p := not_lt.1 hq.2
    have : η * r ^ 2 ≤ η * dist q p ^ 2 := by gcongr
    linarith [hmax q hq.1]
  have val_fld_2332 : 0 < η * r ^ 2 := by positivity
  have h_le_hyp_10960 : 0 < ρ := by
    refine hρ.lt_of_ne ?_
    rintro rfl
    obtain ⟨q, hq⟩ := coeff_ne_zero_of_val_lem
    linarith [h_norm_le_hyp_172 q hq]
  refine core_arithmetic_lt_lem_608 Set.sdiff_subset coeff_ne_zero_of_val_lem hK (θ := θ) ?_
  have hle : coreArithmeticDef_100 (K \ Metric.ball p r) θ ≤ coreArithmeticDef_940 θ p - η * r ^ 2 / ρ := CoreArithmeticNs3408.tensor_liouville_le_lem_72 coeff_ne_zero_of_val_lem fun q hq => by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ h_le_hyp_10960]
    linarith [h_norm_le_hyp_172 q hq]
  linarith [CoreArithmeticNs3408.tensor_liouville_le_lem_12 hK h_nat_deg_eq_hyp_32 θ, div_pos val_fld_2332 h_le_hyp_10960]

private theorem core_arithmetic_eq_lem_8062 (a b : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ∀ q : EuclideanPlaneR2, ρ * coreArithmeticDef_940 θ q = a * q 0 + b * q 1 := by
  let z : ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun q => ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [coreArithmeticDef_940]
  linear_combination q 0 * h1 + q 1 * h2

private theorem core_arithmetic_prop_of_norm_lem_10 (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, coreArithmeticDef_940 θ q + η * ‖q‖ ^ 2 ≤ coreArithmeticDef_940 θ p + η * ‖p‖ ^ 2) : MatrixLinearNs1664 K p := by
  obtain ⟨ρ, φ, hρ, hφ⟩ := core_arithmetic_eq_lem_8062 (Real.cos θ + 2 * η * p 0) (Real.sin θ + 2 * η * p 1)
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have hq' := h q hq
  rw [CoreArithmeticNs3408.euclid_norm_eq_lem, CoreArithmeticNs3408.euclid_norm_eq_lem, coreArithmeticDef_940, coreArithmeticDef_940] at hq'
  rw [hφ, hφ, dist_eq_norm, CoreArithmeticNs3408.euclid_norm_eq_lem, PiLp.sub_apply, PiLp.sub_apply]
  linarith

theorem core_arithmetic_le_of_compact_lem (hK : IsCompact K) (coeff_ne_zero_of_val_lem : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset EuclideanPlaneR2, P.Nonempty ∧ (∀ p ∈ P, MatrixLinearNs1664 K p) ∧ integralDef_36 K - ε ≤ integralDef_36 P := by
  obtain ⟨R, h_step_hyp_14068, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hπ := Real.pi_pos
  set δ := ε / 2 / Real.pi with hδ
  have prop_fld_1244 : 0 < δ := by positivity
  have hη : 0 < δ / R ^ 2 := by positivity
  have hmax : ∀ θ, ∃ p, MatrixLinearNs1664 K p ∧ coreArithmeticDef_100 K θ ≤ coreArithmeticDef_940 θ p + δ := fun θ => by
    have hc : Continuous fun q : EuclideanPlaneR2 => coreArithmeticDef_940 θ q + δ / R ^ 2 * ‖q‖ ^ 2 :=
      (CoreArithmeticNs3408.cont_norm_le_lem θ).fun_add (by fun_prop)
    obtain ⟨p, hp, h_step_hyp_17222⟩ := hK.exists_isMaxOn coeff_ne_zero_of_val_lem hc.continuousOn
    refine ⟨p, core_arithmetic_prop_of_norm_lem_10 hp hη h_step_hyp_17222, CoreArithmeticNs3408.tensor_liouville_le_lem_72 coeff_ne_zero_of_val_lem fun q hq => ?_⟩
    have h1 : coreArithmeticDef_940 θ q + δ / R ^ 2 * ‖q‖ ^ 2 ≤ coreArithmeticDef_940 θ p + δ / R ^ 2 * ‖p‖ ^ 2 := h_step_hyp_17222 hq
    have h2 : δ / R ^ 2 * ‖p‖ ^ 2 ≤ δ / R ^ 2 * R ^ 2 := by gcongr; exact hR p hp
    have h3 : 0 ≤ δ / R ^ 2 * ‖q‖ ^ 2 := by positivity
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hE : IsBounded {p | MatrixLinearNs1664 K p} := hK.isBounded.subset fun p hp => hp.1
  have h_le_hyp_5670 : integralDef_36 K ≤ integralDef_36 {p | MatrixLinearNs1664 K p} + Real.pi * δ := CoreArithmeticNs3408.convex_measure_le_lem_1544 hK.isBounded hE 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := hmax θ
    rw [CoreArithmeticNs3408.tensor_liouville_eq_zero_lem_46]
    linarith [CoreArithmeticNs3408.tensor_liouville_le_lem_12 hE hp θ]
  obtain ⟨P, h_ne_hyp_196, hP, h_step_hyp_46258⟩ := convex_measure_le_lem_4130 hE ⟨_, (hmax 0).choose_spec.1⟩ (half_pos hε)
  rw [hδ, mul_div_cancel₀ _ hπ.ne'] at h_le_hyp_5670
  exact ⟨P, h_ne_hyp_196, fun p hp => hP hp, by linarith⟩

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

private theorem cont_eventually_lem_6 (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have hc : Continuous fun r : ℝ => c * r := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const (by simpa using hd))

theorem core_arithmetic_exists_of_compact_lem (K : B → Set EuclideanPlaneR2) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P r γ₀, CoreArithmeticNs3618 K ε P r γ₀ := by
  classical
  choose P₀ coeff_ne_zero_of_val_lem h_step_hyp_49114 h_le_hyp_5670 using fun b => core_arithmetic_le_of_compact_lem (hK b).2 (hK b).1 hε
  let P : B → Finset EuclideanPlaneR2 := fun b => if (K b).Subsingleton then ∅ else P₀ b
  have hP : ∀ b, ∀ p ∈ P b, ¬(K b).Subsingleton ∧ MatrixLinearNs1664 (K b) p := fun b p hp => by
    by_cases hb : (K b).Subsingleton
    · simp [P, hb] at hp
    · exact ⟨hb, h_step_hyp_49114 b p (by simpa [P, hb] using hp)⟩
  have h_eventually_hyp_104 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p _ q _ hpq => cont_eventually_lem_6 2 (dist_pos.2 hpq)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty := by
    simp only [eventually_all, eventually_all_finset]
    intro b p hp
    obtain ⟨q, hq, hqp⟩ := (Set.not_subsingleton_iff.1 (hP b p hp).1).exists_ne p
    filter_upwards [cont_eventually_lem_6 1 (dist_pos.2 hqp)] with r hr
    exact ⟨q, hq, by simpa using hr⟩
  obtain ⟨r, ⟨hr1, norm_le_lem_480, h_le_hyp_5428⟩, hr⟩ := ((h_eventually_hyp_104.and (hout.and
    (cont_eventually_lem_6 ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have val_fld_2332 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, 2 * γ ≤ integralDef_36 (K b) - integralDef_36 (K b \ Metric.ball p r) := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p hp =>
      cont_eventually_lem_6 2 (sub_pos.2 ((hP b p hp).2.core_arithmetic_lt_lem_160 (hK b).2.isBounded hr (norm_le_lem_480 b p hp)))
  obtain ⟨γ₀, hγ, h_le_hyp_8336⟩ := (val_fld_2332.and self_mem_nhdsWithin).exists
  refine ⟨P, r, γ₀, hr, h_le_hyp_8336, fun b p hp => (hP b p hp).2.1, fun b hb => ite_eq_left hb, fun b hb => ?_, hr1, norm_le_lem_480, hγ,
    by rwa [← mul_assoc]⟩
  simp only [P, ite_eq_right hb]
  exact ⟨coeff_ne_zero_of_val_lem b, h_le_hyp_5670 b⟩

theorem CoreArithmeticNs3618.core_arithmetic_exists_of_compact_lem_4 {K : B → Set EuclideanPlaneR2} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlaneR2} (h : CoreArithmeticNs3618 K ε P r γ₀)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset EuclideanPlaneR2) (hS : ∀ b, (S b : Set EuclideanPlaneR2) ⊆ K b) (b : B) :
    ∃ V : Finset EuclideanPlaneR2, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set EuclideanPlaneR2) ⊆ K b ∧ integralDef_36 (K b) - γ₀ ≤ integralDef_36 V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  obtain ⟨N, h_ne_zero_hyp_106, hN, h_step_hyp_23584⟩ := convex_measure_le_lem_4130 (hK b).2.isBounded (hK b).1 h.val_fld_704
  choose! o ho using h.out b
  refine ⟨N ∪ S b ∪ P b ∪ (P b).image o, h_ne_zero_hyp_106.mono fun q hq => by simp [hq], fun q hq => by simp [hq],
    fun q hq => by simp [hq], ?_, h_step_hyp_23584.trans (abs_le_lem_514 (fun q hq => by simp [mem_coe.1 hq])
      (Finset.finite_toSet _).isBounded), fun p hp => ⟨o p, ?_, (ho p hp).2⟩⟩
  · simp only [coe_union, coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨⟨⟨hN, hS b⟩, h.mem b⟩, fun p hp => (ho p hp).1⟩
  · exact mem_union_right _ (mem_image_of_mem o hp)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs398
