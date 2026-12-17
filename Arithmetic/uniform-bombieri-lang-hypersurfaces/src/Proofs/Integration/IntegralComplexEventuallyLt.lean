module

public import Proofs.Convex.ConvexMeasureIntegralEq
import Proofs.Integration.IntegralComplexContinuousEq

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs754
variable {K K' : Set AuxNs119} {p : AuxNs119}

theorem aux_lt_lem_896 (h : K' ⊆ K) (aux_sym_8036 : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : aux_decl_429 K' θ < aux_decl_429 K θ) : aux_sym_8658 K' < aux_sym_8658 K := by
  have hper : Function.Periodic (fun θ => aux_decl_429 K θ - aux_decl_429 K' θ) (2 * Real.pi) :=
    (AuxNs5795.aux_lem_3022 K).sub (AuxNs5795.aux_lem_3022 K')
  obtain ⟨φ, hφ, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
    (continuous_lem_33 (hK.subset h)).continuousOn (continuous_lem_33 hK).continuousOn
    (fun θ _ => AuxNs5795.aux_le_lem_7122 h aux_sym_8036 hK θ) ⟨φ, Set.Ico_subset_Icc_self hφ, by linarith⟩
  unfold aux_sym_8658
  linarith

def aux_sym_6479 (K : Set AuxNs119) (p : AuxNs119) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧ ∀ q ∈ K, ρ * aux_sym_3581 θ q + η * dist q p ^ 2 ≤ ρ * aux_sym_3581 θ p

theorem aux_sym_6479.dist_lt_lem_3 (hp : aux_sym_6479 K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (aux_sym_8036 : (K \ Metric.ball p r).Nonempty) : aux_sym_8658 (K \ Metric.ball p r) < aux_sym_8658 K := by
  obtain ⟨h_step_48447, ρ, θ, η, hρ, hη, hmax⟩ := hp
  have h_step_54295 : ∀ q ∈ K \ Metric.ball p r, ρ * aux_sym_3581 θ q + η * r ^ 2 ≤ ρ * aux_sym_3581 θ p := fun q hq => by
    have hd : r ≤ dist q p := not_lt.1 hq.2
    have : η * r ^ 2 ≤ η * dist q p ^ 2 := by gcongr
    linarith [hmax q hq.1]
  have aux_sym_3898 : 0 < η * r ^ 2 := by positivity
  have h_step_39170 : 0 < ρ := by
    refine hρ.lt_of_ne ?_
    rintro rfl
    obtain ⟨q, hq⟩ := aux_sym_8036
    linarith [h_step_54295 q hq]
  refine aux_lt_lem_896 Set.sdiff_subset aux_sym_8036 hK (θ := θ) ?_
  have hle : aux_decl_429 (K \ Metric.ball p r) θ ≤ aux_sym_3581 θ p - η * r ^ 2 / ρ := AuxNs5795.aux_le_lem_2254 aux_sym_8036 fun q hq => by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ h_step_39170]
    linarith [h_step_54295 q hq]
  linarith [AuxNs5795.aux_le_lem_192 hK h_step_48447 θ, div_pos aux_sym_3898 h_step_39170]

private theorem aux_le_lem_3272 (a b : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ∀ q : AuxNs119, ρ * aux_sym_3581 θ q = a * q 0 + b * q 1 := by
  let z : ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun q => ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [aux_sym_3581]
  linear_combination q 0 * h1 + q 1 * h2

private theorem of_norm_lem_22 (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, aux_sym_3581 θ q + η * ‖q‖ ^ 2 ≤ aux_sym_3581 θ p + η * ‖p‖ ^ 2) : aux_sym_6479 K p := by
  obtain ⟨ρ, φ, hρ, hφ⟩ := aux_le_lem_3272 (Real.cos θ + 2 * η * p 0) (Real.sin θ + 2 * η * p 1)
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have hq' := h q hq
  rw [AuxNs5795.norm_eq_lem_9, AuxNs5795.norm_eq_lem_9, aux_sym_3581, aux_sym_3581] at hq'
  rw [hφ, hφ, dist_eq_norm, AuxNs5795.norm_eq_lem_9, PiLp.sub_apply, PiLp.sub_apply]
  linarith

theorem finset_le_of_compact_lem (hK : IsCompact K) (aux_sym_8036 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset AuxNs119, P.Nonempty ∧ (∀ p ∈ P, aux_sym_6479 K p) ∧ aux_sym_8658 K - ε ≤ aux_sym_8658 P := by
  obtain ⟨R, h_step_12408, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hπ := Real.pi_pos
  set δ := ε / 2 / Real.pi with hδ
  have aux_sym_6035 : 0 < δ := by positivity
  have hη : 0 < δ / R ^ 2 := by positivity
  have hmax : ∀ θ, ∃ p, aux_sym_6479 K p ∧ aux_decl_429 K θ ≤ aux_sym_3581 θ p + δ := fun θ => by
    have hc : Continuous fun q : AuxNs119 => aux_sym_3581 θ q + δ / R ^ 2 * ‖q‖ ^ 2 :=
      (AuxNs5795.continuous_lem_11 θ).fun_add (by fun_prop)
    obtain ⟨p, hp, h_step_15199⟩ := hK.exists_isMaxOn aux_sym_8036 hc.continuousOn
    refine ⟨p, of_norm_lem_22 hp hη h_step_15199, AuxNs5795.aux_le_lem_2254 aux_sym_8036 fun q hq => ?_⟩
    have h1 : aux_sym_3581 θ q + δ / R ^ 2 * ‖q‖ ^ 2 ≤ aux_sym_3581 θ p + δ / R ^ 2 * ‖p‖ ^ 2 := h_step_15199 hq
    have h2 : δ / R ^ 2 * ‖p‖ ^ 2 ≤ δ / R ^ 2 * R ^ 2 := by gcongr; exact hR p hp
    have h3 : 0 ≤ δ / R ^ 2 * ‖q‖ ^ 2 := by positivity
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hE : IsBounded {p | aux_sym_6479 K p} := hK.isBounded.subset fun p hp => hp.1
  have h_step_20369 : aux_sym_8658 K ≤ aux_sym_8658 {p | aux_sym_6479 K p} + Real.pi * δ := AuxNs5795.aux_le_lem_3811 hK.isBounded hE 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := hmax θ
    rw [AuxNs5795.aux_eq_zero_lem_1202]
    linarith [AuxNs5795.aux_le_lem_192 hE hp θ]
  obtain ⟨P, h_step_22978, hP, h_step_40847⟩ := finset_le_lem_37 hE ⟨_, (hmax 0).choose_spec.1⟩ (half_pos hε)
  rw [hδ, mul_div_cancel₀ _ hπ.ne'] at h_step_20369
  exact ⟨P, h_step_22978, fun p hp => hP hp, by linarith⟩

variable {B : Type} [Fintype B]

structure AuxNs6214 (K : B → Set AuxNs119) (ε : ℝ) (P : B → Finset AuxNs119) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  fld_329 : 0 < γ₀
  mem : ∀ b, (P b : Set AuxNs119) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ aux_sym_8658 (K b) - ε ≤ aux_sym_8658 (P b)
  aux_sym_6434 : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  aux_sym_10411 : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ aux_sym_8658 (K b) - aux_sym_8658 (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

private theorem eventually_nhds_le_lem_2 (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have hc : Continuous fun r : ℝ => c * r := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const (by simpa using hd))

theorem exists_of_compact_lem (K : B → Set AuxNs119) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P r γ₀, AuxNs6214 K ε P r γ₀ := by
  classical
  choose P₀ aux_sym_8036 h_step_43446 h_step_20369 using fun b => finset_le_of_compact_lem (hK b).2 (hK b).1 hε
  let P : B → Finset AuxNs119 := fun b => if (K b).Subsingleton then ∅ else P₀ b
  have hP : ∀ b, ∀ p ∈ P b, ¬(K b).Subsingleton ∧ aux_sym_6479 (K b) p := fun b p hp => by
    by_cases hb : (K b).Subsingleton
    · simp [P, hb] at hp
    · exact ⟨hb, h_step_43446 b p (by simpa [P, hb] using hp)⟩
  have h_step_24763 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p _ q _ hpq => eventually_nhds_le_lem_2 2 (dist_pos.2 hpq)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty := by
    simp only [eventually_all, eventually_all_finset]
    intro b p hp
    obtain ⟨q, hq, hqp⟩ := (Set.not_subsingleton_iff.1 (hP b p hp).1).exists_ne p
    filter_upwards [eventually_nhds_le_lem_2 1 (dist_pos.2 hqp)] with r hr
    exact ⟨q, hq, by simpa using hr⟩
  obtain ⟨r, ⟨hr1, aux_sym_4352, h_step_19514⟩, hr⟩ := ((h_step_24763.and (hout.and
    (eventually_nhds_le_lem_2 ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have aux_sym_3898 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, 2 * γ ≤ aux_sym_8658 (K b) - aux_sym_8658 (K b \ Metric.ball p r) := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p hp =>
      eventually_nhds_le_lem_2 2 (sub_pos.2 ((hP b p hp).2.dist_lt_lem_3 (hK b).2.isBounded hr (aux_sym_4352 b p hp)))
  obtain ⟨γ₀, hγ, h_step_29846⟩ := (aux_sym_3898.and self_mem_nhdsWithin).exists
  refine ⟨P, r, γ₀, hr, h_step_29846, fun b p hp => (hP b p hp).2.1, fun b hb => ite_eq_left hb, fun b hb => ?_, hr1, aux_sym_4352, hγ,
    by rwa [← mul_assoc]⟩
  simp only [P, ite_eq_right hb]
  exact ⟨aux_sym_8036 b, h_step_20369 b⟩

theorem AuxNs6214.dist_finset_le_of_compact_lem {K : B → Set AuxNs119} {ε r γ₀ : ℝ} {P : B → Finset AuxNs119} (h : AuxNs6214 K ε P r γ₀)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset AuxNs119) (hS : ∀ b, (S b : Set AuxNs119) ⊆ K b) (b : B) :
    ∃ V : Finset AuxNs119, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set AuxNs119) ⊆ K b ∧ aux_sym_8658 (K b) - γ₀ ≤ aux_sym_8658 V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  obtain ⟨N, h_step_2910, hN, h_step_20899⟩ := finset_le_lem_37 (hK b).2.isBounded (hK b).1 h.fld_329
  choose! o ho using h.out b
  refine ⟨N ∪ S b ∪ P b ∪ (P b).image o, h_step_2910.mono fun q hq => by simp [hq], fun q hq => by simp [hq],
    fun q hq => by simp [hq], ?_, h_step_20899.trans (aux_le_lem_2406 (fun q hq => by simp [mem_coe.1 hq])
      (Finset.finite_toSet _).isBounded), fun p hp => ⟨o p, ?_, (ho p hp).2⟩⟩
  · simp only [coe_union, coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨⟨⟨hN, hS b⟩, h.mem b⟩, fun p hp => (ho p hp).1⟩
  · exact mem_union_right _ (mem_image_of_mem o hp)

end aux_sym_4249.AuxNs65.AuxNs754
