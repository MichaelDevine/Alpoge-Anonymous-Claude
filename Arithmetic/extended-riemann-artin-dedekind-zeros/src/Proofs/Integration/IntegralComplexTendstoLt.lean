module

public import Proofs.Convex.ConvexMeasureIntegralEq2
import Proofs.Measure.MeasureIntegralComplex24

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs754
variable {K K' : Set AuxNs119} {p : AuxNs119}

theorem aux_lt_lem_896 (h : K' ⊆ K) (aux_sym_8036 : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : aux_decl_429 K' θ < aux_decl_429 K θ) : aux_sym_8658 K' < aux_sym_8658 K := by
  obtain ⟨y, hy, h_step_21550⟩ :=
    ((AuxNs5795.aux_lem_3022 K).sub (AuxNs5795.aux_lem_3022 K')).exists_mem_Ico₀
      Real.two_pi_pos θ
  simp only [Pi.sub_apply] at h_step_21550
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos (continuous_lem_33 (hK.subset h)).continuousOn (continuous_lem_33 hK).continuousOn
    (fun x _ => AuxNs5795.aux_le_lem_7122 h aux_sym_8036 hK x) ⟨y, Set.Ico_subset_Icc_self hy, by linarith⟩
  unfold aux_sym_8658; linarith

def aux_sym_6479 (K : Set AuxNs119) (p : AuxNs119) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧
    ∀ q ∈ K, ρ * aux_sym_3581 θ q + η * dist q p ^ 2 ≤ ρ * aux_sym_3581 θ p

theorem aux_sym_6479.dist_lt_lem_3 (hp : aux_sym_6479 K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (aux_sym_8036 : (K \ Metric.ball p r).Nonempty) : aux_sym_8658 (K \ Metric.ball p r) < aux_sym_8658 K := by
  obtain ⟨h_step_48447, ρ, θ, η, hρ, hη, hq⟩ := hp
  obtain ⟨q₀, hq₀⟩ := aux_sym_8036
  have hd : ∀ q ∈ K \ Metric.ball p r, ρ * aux_sym_3581 θ q + η * r ^ 2 ≤ ρ * aux_sym_3581 θ p :=
    fun q h_step_26473 => by
      have h1 : r ≤ dist q p := not_lt.1 h_step_26473.2
      nlinarith [hq q h_step_26473.1, mul_le_mul_of_nonneg_left (mul_self_le_mul_self hr.le h1) hη.le]
  have h_step_39170 : 0 < ρ := hρ.lt_of_ne fun h0 => by
    subst h0; linarith [hd q₀ hq₀, mul_pos hη (pow_pos hr 2)]
  refine aux_lt_lem_896 Set.sdiff_subset ⟨q₀, hq₀⟩ hK (θ := θ) ?_
  calc aux_decl_429 (K \ Metric.ball p r) θ ≤ aux_sym_3581 θ p - η * r ^ 2 / ρ :=
        AuxNs5795.aux_le_lem_2254 ⟨q₀, hq₀⟩ fun q h_step_26473 => by
          refine le_of_mul_le_mul_left ?_ h_step_39170
          rw [mul_sub, mul_div_cancel₀ _ h_step_39170.ne']
          linarith [hd q h_step_26473]
    _ < aux_sym_3581 θ p := by linarith [div_pos (by positivity : 0 < η * r ^ 2) h_step_39170]
    _ ≤ aux_decl_429 K θ := AuxNs5795.aux_le_lem_192 hK h_step_48447 θ

private theorem of_norm_lem_22 (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, aux_sym_3581 θ q + η * ‖q‖ ^ 2 ≤ aux_sym_3581 θ p + η * ‖p‖ ^ 2) : aux_sym_6479 K p := by
  obtain ⟨ρ, φ, hρ, ha, hb⟩ : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ ρ * Real.cos φ = Real.cos θ + 2 * η * p 0 ∧
      ρ * Real.sin φ = Real.sin θ + 2 * η * p 1 :=
    ⟨_, _, norm_nonneg _, Complex.norm_mul_cos_arg ⟨_, _⟩, Complex.norm_mul_sin_arg ⟨_, _⟩⟩
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have h1 := h q hq
  simp only [aux_sym_3581, PiLp.sub_apply, dist_eq_norm, AuxNs5795.norm_eq_lem_9] at h1 ⊢
  linear_combination h1 + (q 0 - p 0) * ha + (q 1 - p 1) * hb

theorem finset_le_of_compact_lem (hK : IsCompact K) (aux_sym_8036 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset AuxNs119, P.Nonempty ∧ (∀ p ∈ P, aux_sym_6479 K p) ∧ aux_sym_8658 K - ε ≤ aux_sym_8658 P := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, h_step_4426⟩ : ∃ δ, 0 < δ ∧ Real.pi * δ = ε / 2 :=
    ⟨ε / 2 / Real.pi, by positivity, mul_div_cancel₀ _ Real.pi_ne_zero⟩
  have hη : 0 < δ / R ^ 2 := by positivity
  have h_step_35119 : IsBounded {p | aux_sym_6479 K p} := hK.isBounded.subset fun p hp => hp.1
  have key : ∀ θ, ∃ p ∈ {p | aux_sym_6479 K p}, aux_decl_429 K θ ≤ aux_sym_3581 θ p + δ := fun θ => by
    have hc : Continuous fun q : AuxNs119 => aux_sym_3581 θ q + δ / R ^ 2 * ‖q‖ ^ 2 := by
      unfold aux_sym_3581; fun_prop
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn aux_sym_8036 hc.continuousOn
    have hm := isMaxOn_iff.1 hmax
    refine ⟨p, of_norm_lem_22 hp hη hm, AuxNs5795.aux_le_lem_2254 aux_sym_8036 fun q hq => ?_⟩
    have h2 : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hRK p hp, norm_nonneg p]
    nlinarith [hm q hq, mul_nonneg hη.le (sq_nonneg ‖q‖), mul_le_mul_of_nonneg_left h2 hη.le,
      div_mul_cancel₀ δ (pow_pos hR 2).ne']
  have h_step_20369 := AuxNs5795.aux_le_lem_3811 hK.isBounded h_step_35119 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := key θ
    rw [AuxNs5795.aux_eq_zero_lem_1202, add_zero]
    linarith [AuxNs5795.aux_le_lem_192 h_step_35119 hp θ]
  obtain ⟨S, h_step_50788, h_step_15880, hS⟩ := finset_le_lem_37 h_step_35119 (let ⟨p, hp, _⟩ := key 0; ⟨p, hp⟩)
    (half_pos hε)
  exact ⟨S, h_step_50788, fun p hp => h_step_15880 hp, by linarith⟩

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

private theorem eventually_nhds_le_lem_2 (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have h : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝 (c * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  exact h.eventually (eventually_le_nhds (by rwa [mul_zero]))

theorem exists_of_compact_lem (K : B → Set AuxNs119) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P r γ₀, AuxNs6214 K ε P r γ₀ := by
  classical
  have hS : ∀ b, ∃ P : Finset AuxNs119, ((K b).Subsingleton → P = ∅) ∧
      (¬(K b).Subsingleton → P.Nonempty ∧ aux_sym_8658 (K b) - ε ≤ aux_sym_8658 P) ∧
      ∀ p ∈ P, aux_sym_6479 (K b) p ∧ (K b).Nontrivial := fun b => by
    by_cases h : (K b).Subsingleton
    · exact ⟨∅, fun _ => rfl, fun h' => (h' h).elim, by simp⟩
    · obtain ⟨P, aux_sym_8036, hs, hV⟩ := finset_le_of_compact_lem (hK b).2 (hK b).1 hε
      exact ⟨P, fun h' => (h h').elim, fun _ => ⟨aux_sym_8036, hV⟩,
        fun p hp => ⟨hs p hp, Set.not_subsingleton_iff.1 h⟩⟩
  choose P h_step_54824 h_step_51635 hPs using hS
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p _ =>
      (eventually_all_finset _).2 fun q _ =>
        eventually_imp_distrib_left.2 fun hpq => eventually_nhds_le_lem_2 2 (dist_pos.2 hpq)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => by
      obtain ⟨q, hq, hqp⟩ := (hPs b p hp).2.exists_ne p
      exact (eventually_nhds_le_lem_2 1 (dist_pos.2 hqp)).mono fun r h =>
        ⟨q, hq, fun hb => by linarith [Metric.mem_ball.1 hb]⟩
  obtain ⟨r, ⟨happ, hout, aux_sym_4595⟩, hr0⟩ := ((h1.and (h2.and
    (eventually_nhds_le_lem_2 ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have hg : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b,
      2 * γ ≤ aux_sym_8658 (K b) - aux_sym_8658 (K b \ Metric.ball p r) :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => eventually_nhds_le_lem_2 2
      (sub_pos.2 ((hPs b p hp).1.dist_lt_lem_3 (hK b).2.isBounded hr0 (hout b p hp)))
  obtain ⟨γ₀, aux_sym_3898, hγ⟩ := (hg.and self_mem_nhdsWithin).exists
  exact ⟨P, r, γ₀, ⟨hr0, hγ, fun b p hp => (hPs b p hp).1.1, h_step_54824, h_step_51635, happ, hout, aux_sym_3898,
    by rw [← mul_assoc]; exact aux_sym_4595⟩⟩

theorem AuxNs6214.dist_finset_le_of_compact_lem {K : B → Set AuxNs119} {ε r γ₀ : ℝ} {P : B → Finset AuxNs119}
    (h : AuxNs6214 K ε P r γ₀) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset AuxNs119)
    (hS : ∀ b, (S b : Set AuxNs119) ⊆ K b) (b : B) :
    ∃ V : Finset AuxNs119, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set AuxNs119) ⊆ K b ∧ aux_sym_8658 (K b) - γ₀ ≤ aux_sym_8658 V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  choose o ho using h.out b
  obtain ⟨N, h_step_2910, aux_sym_1206, h_step_44478⟩ := finset_le_lem_37 (hK b).2.isBounded (hK b).1 h.fld_329
  refine ⟨N ∪ S b ∪ P b ∪ (P b).attach.image fun p => o p.1 p.2, h_step_2910.mono fun x hx => by simp [hx],
    fun x hx => by simp [hx], fun x hx => by simp [hx], ?_,
    h_step_44478.trans (aux_le_lem_2406 (fun x hx => by simp [hx]) (Finset.finite_toSet _).isBounded),
    fun p hp => ⟨o p hp, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _
      ⟨p, hp⟩)), (ho p hp).2⟩⟩
  simp only [Finset.coe_union, Finset.coe_image]
  exact Set.union_subset (Set.union_subset (Set.union_subset aux_sym_1206 (hS b)) (h.mem b))
    (Set.image_subset_iff.2 fun p _ => (ho p.1 p.2).1)

end aux_sym_4249.AuxNs65.AuxNs754
