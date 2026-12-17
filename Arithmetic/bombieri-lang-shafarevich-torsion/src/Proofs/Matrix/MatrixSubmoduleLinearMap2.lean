import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix6
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_30624 : auxDef_2713 := by
  intro c1 aux_sym_8034 aux_sym_4656 aux_sym_9923 aux_sym_8407 aux_sym_6691 aux_sym_6995 aux_sym_8371 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, aux_sym_6395, aux_sym_3753, h_step_16265, h_step_20501⟩ := aux_sym_9923 g m d1 d2 U v1 C α ρ a X
  have aux_sym_10106 := aux_sym_4656 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨aux_sym_8753, hu2, hsum, h_step_8297, hmem⟩ := aux_sym_8407 (d1 ⊕ d2) (aux_sym_8611 g) X.c a X.Δ X.D X.aux_sym_8474 han aux_sym_6395 aux_sym_3753 h_step_16265
  have hw0 : a aux_sym_8753 ∈ X.D := X.aux_sym_8474.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a aux_sym_8753), w ∈ X.D := X.aux_sym_8474.fld_1737.mem_nhds hw0
  have h_step_42719 := aux_sym_6691 (d1 ⊕ d2) (aux_sym_8611 g) X.c X.D _ X.aux_sym_8474.fld_1737 X.aux_sym_8474.conv han aux_sym_6395 hmem ⟨a aux_sym_8753, hw0, aux_sym_3753 aux_sym_8753 hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → AuxNs473 g (aux_sym_8611 g × aux_sym_8611 g) := fun w => (X.s w, fun e => X.aux_sym_7426 w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.aux_sym_6307 w hw).prod (analyticAt_pi_iff.2 fun e => X.aux_sym_8735 e.1 e.2 w hw)
  have h_step_2799 : ∀ w ∈ X.D, aux_sym_9970 U X.Q w (σ w) := fun w hw =>
    ⟨(X.aux_sym_2835 w hw).1, C.sub (X.aux_sym_1312 w hw).1, fun j => by
      have := (X.aux_sym_2835 w hw).2 j
      rw [← (aux_sym_10106 w hw).1] at this
      exact this⟩
  have h_step_45126 : ∀ w ∈ X.D, (w, σ w) ∈ aux_sym_4316 U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.aux_sym_8474.fld_1737.mem_nhds hw) h_step_2799⟩
  obtain ⟨Γ, hΓ, hcov⟩ := aux_sym_8034 g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a aux_sym_8753, σ (a aux_sym_8753)) (h_step_45126 _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (aux_sym_4316 U X.Q) (a aux_sym_8753, σ (a aux_sym_8753)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.aux_sym_8474.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a aux_sym_8753, σ (a aux_sym_8753))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_step_45126 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have h_step_54887 : ∀ p ∈ connectedComponentIn (aux_sym_4316 U X.Q) (a aux_sym_8753, σ (a aux_sym_8753)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_step_45126 _ hw0)
  have hg0 : matrixDef_329 ℂ X.aux_sym_7426 {a aux_sym_8753} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.aux_sym_8735 i j _ hw0
  have aux_sym_6589 : ∀ i : d2, ev (sym (α aux_sym_8753)) (aux_sym_165 X.c (.inr i) (a aux_sym_8753)) = 0 := fun i => by
    have hz := (aux_sym_10106 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_step_20501 _ hw0 _ hz.2, ← (X.val aux_sym_8753 hu2).1]
    exact aux_sym_6995 g _ X.aux_sym_7426 X.σ _ _ hg0 (X.complex_fld_6 _ hw0) (hD.mono fun w hw => (aux_sym_10106 w hw).2.1) (X.aux_sym_1312 _ hw0).2.1 hz.1
  obtain ⟨E, hE, aux_sym_398⟩ := aux_sym_8371 g d1 d2 (sym (α aux_sym_8753)) (fun i => aux_sym_165 X.c i (a aux_sym_8753))
    (fun i => deriv (fun t => a t i) aux_sym_8753) aux_sym_6589 hsum (X.aux_sym_8472 aux_sym_8753 hu2)
  refine ⟨aux_sym_8753, hu2, _, Γ, _, E, hΓ, hcov, hconn, h_step_54887, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, h_step_8297, ?_, hE, aux_sym_398⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.aux_sym_7426 (a aux_sym_8753) hcov hconn.isPreconnected hΓ h_step_54887 (X.aux_sym_6307 _ hw0).continuousAt hg0
    (by rw [X.aux_sym_5600 aux_sym_8753 hu2]; exact (X.val aux_sym_8753 hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.aux_sym_1312 w hw).1, h_step_42719 w hw⟩)

def AuxStruct325.subgroupDef_24 {g : ℕ} {d e : Type} [Fintype d] [Fintype e] (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g))
    (h : ∀ p ∈ S, p.2.1 ∈ aux_sym_7103 g) : AuxStruct325 S Γ g where
  pr := id
  π := Γ.subtype
  aux_sym_5420 := fun p hp => ⟨analyticAt_id, h p hp⟩
  aux_sym_2144 := fun _ _ _ => rfl

theorem aux_lem_5063 : aux_decl_555 := by
  intro aux_sym_7167 core mon aux_sym_4147 aux_sym_9967 a3 aux_sym_9149 t2 g m d1 d2 _ _ _ U v1 C α ρ a hU hP X
  classical
  obtain ⟨aux_sym_8753, hu2, S, Γ, 𝔥, E, -, hcov, hconn, h_step_54887, hgr, -, h_step_8297, h_step_13865, hE, aux_sym_398⟩ :=
    core g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨𝔫, hn⟩ := mon g _ _ _ S Γ hcov hconn g (AuxStruct325.subgroupDef_24 S Γ fun p hp => hU (h_step_54887 p hp))
  have aux_sym_7472 : ∀ u ∈ X.Δ, α u ∈ (fun p : aux_sym_953 g (d1 ⊕ d2) (aux_sym_8611 g × aux_sym_8611 g) =>
      (AuxStruct325.subgroupDef_24 S Γ fun p hp => hU (h_step_54887 p hp)).pr p.2.1) '' S := fun u hu =>
    ⟨_, (hgr _ (X.aux_sym_8474.maps hu)).1, X.aux_sym_5600 u hu⟩
  have hH : sym (α aux_sym_8753) ∈ aux_sym_5808 g := hU (C.sub (hP.mem (X.sub hu2)))
  refine ⟨aux_sym_8753, X.sub hu2, 𝔫, hn.sp, hn.normal _ (aux_sym_7472 _ hu2), ?_, ?_⟩
  · exact Filter.mem_of_superset (X.aux_sym_8474.isOpen.mem_nhds hu2) fun u hu => hn.diff _ (aux_sym_7472 u hu) _ (aux_sym_7472 _ hu2)
  · have hr : (AuxStruct325.subgroupDef_24 S Γ fun p hp => hU (h_step_54887 p hp)).π.range = Γ := Subgroup.range_subtype Γ
    have h2 := t2 g Γ 𝔥 (𝔫 : Set (AuxNs196 g ℚ)) h_step_8297
      (fun γ hγ b hb => h_step_13865 γ hγ 𝔥 b h_step_8297 fun c hc => by
        have := 𝔥.neg_mem (hb c hc)
        rwa [neg_sub] at this)
      (fun c hc => ((aux_sym_4147 g Γ).2 c (hr ▸ hn.span c hc)).2)
    have h3 := a3 g (aux_sym_10930 (α aux_sym_8753)) _ (aux_sym_7167 g _ hH).2.1 ((aux_sym_9967 g 𝔫).2 hn.sp) (aux_sym_9967 g 𝔫).1 (hn.normal _ (aux_sym_7472 _ hu2))
    have h4 := aux_sym_9149 g _ hH (submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ)) ⊓ pp (aux_sym_10930 (α aux_sym_8753))) E inf_le_right
      (fun c hc => aux_sym_398 _ (h2 c (h3 hc)))
    omega

theorem aux_lem_30107 : auxDef_6694 := by
  intro aux_sym_9967 aux_sym_9878 aux_sym_4083 aux_sym_10570 aux_sym_9222 aux_sym_8421 g m _ U α C hU hα hnc
  obtain ⟨s, t, ρ, a, hP, hind⟩ := aux_sym_9878 g m U α C hα hnc
  obtain ⟨R⟩ := aux_sym_4083 g m s t U _ C α ρ a hP
  obtain ⟨X⟩ := aux_sym_10570 g m s t U _ C α ρ a hP R
  obtain ⟨aux_sym_8753, hu2, 𝔫, aux_sym_2720, h_step_28412, aux_sym_398, hdim⟩ := aux_sym_8421 g m s t U _ C α ρ a hU hP X
  have h := aux_sym_9222 g α (ball 0 ρ) _ (convex_ball 0 ρ).isPreconnected hP.complex_dist_fld_2 (fun u hu => hU (C.sub (hP.mem hu)))
    aux_sym_8753 hu2 h_step_28412 (aux_sym_9967 g 𝔫).1 aux_sym_398
  have h0 := h 0 (mem_ball_self hP.pos)
  refine ⟨𝔫, aux_sym_2720, h0.1, ?_, s, hind, ?_⟩
  · refine Filter.mem_of_superset (ball_mem_nhds 0 hP.pos) fun u hu => ?_
    have := Submodule.sub_mem _ (h u hu).2.1 h0.2.1
    rwa [sub_sub_sub_cancel_right] at this
  · rw [h0.2.2]
    simpa using hdim

theorem aux_lem_17839 : auxDef_3266 := by
  intro aux_sym_7167 aux_sym_725 aux_sym_4183 aux_sym_9344 aux_sym_5580 aux_sym_4147 g d e _ _ h S Γ hcov hconn g' X
  set T := (fun p : aux_sym_953 g d e => X.pr p.2.1) '' S with hT
  let A : Set (AuxNs196 g' ℚ) := {b | ∃ v ∈ T, ∃ v' ∈ T, ∃ l : ℝ →ₗ[ℚ] ℚ, b = (aux_sym_10930 v - aux_sym_10930 v').map l}
  obtain ⟨⟨L, hL⟩, aux_sym_9549⟩ := aux_sym_4147 g' X.π.range
  have hle : LieSubalgebra.lieSpan ℚ (AuxNs196 g' ℚ) A ≤ L := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, l, rfl⟩
    refine (hL _).2 ⟨(aux_sym_5580 g' X.π.range _ l).2 ?_, (aux_sym_5580 g' X.π.range _ l).1 (aux_sym_4183 g d e h S Γ hcov hconn g' X q hq q' hq')⟩
    have h1 : auxDef_7669 (aux_sym_10930 (X.pr q.2.1)) := (aux_sym_7167 g' _ (X.aux_sym_5420 q hq).2).2.1.2.1
    have h2 : auxDef_7669 (aux_sym_10930 (X.pr q'.2.1)) := (aux_sym_7167 g' _ (X.aux_sym_5420 q' hq').2).2.1.2.1
    unfold auxDef_7669 at h1 h2 ⊢
    rw [transpose_sub, sub_mul, mul_sub, sub_add_sub_comm, h1, h2, sub_zero]
  have hdiff : ∀ v ∈ T, ∀ v' ∈ T,
      aux_sym_10930 v - aux_sym_10930 v' ∈ submoduleDef_92 (LieSubalgebra.lieSpan ℚ (AuxNs196 g' ℚ) A : Set (AuxNs196 g' ℚ)) := fun v aux_sym_6589 v' hv' =>
    (aux_sym_9344 g' _ _).2 fun l => Submodule.subset_span (LieSubalgebra.subset_lieSpan ⟨v, aux_sym_6589, v', hv', l, rfl⟩)
  refine ⟨LieSubalgebra.lieSpan ℚ (AuxNs196 g' ℚ) A, fun b hb => ((hL b).1 (hle hb)).1, hdiff, fun 𝔪 hm => ?_, ?_,
    fun b hb => ((hL b).1 (hle hb)).2⟩
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨v, aux_sym_6589, v', hv', l, rfl⟩
    have := (aux_sym_9344 g' _ _).1 (hm v aux_sym_6589 v' hv') l
    exact (Submodule.span_le (p := 𝔪.toSubmodule)).2 (fun _ hx => hx) this
  · rintro _ ⟨q, hq, rfl⟩ b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨s, k, hs, hk⟩ := (aux_sym_9549 c ((hL c).1 (hle hc)).2).1
      have := hk (aux_sym_10930 (X.pr q.2.1))
      rw [← neg_sub, this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_)
      obtain ⟨δ, rfl⟩ := hs γ hγ
      rw [← ((aux_sym_725 g').2.2 _).2 _ (X.aux_sym_5420 q hq).2, ← X.aux_sym_2144 δ q hq]
      exact hdiff _ ⟨_, hcov.aux_sym_940 δ.1 δ.2 q hq, rfl⟩ _ ⟨q, hq, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ _ hx

end aux_sym_9078.aux_sym_5475
