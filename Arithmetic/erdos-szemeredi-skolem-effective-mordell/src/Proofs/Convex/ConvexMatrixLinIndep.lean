module
public import Proofs.Convex.ConvexMvpolyPoly7
import Mathlib

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex Set Filter Topology
open scoped Convex

private lemma eventually_nhds_of_matrix_lem_2 {X : Type*} [TopologicalSpace X] {n : Type*} [Fintype n]
    {f : X → Matrix n n ℝ} (hf : Continuous f) (hs : ∀ x, (f x).IsSymm) {x₀ : X}
    (h₀ : (f x₀).PosDef) : ∀ᶠ x in 𝓝 x₀, (f x).PosDef := by
  have hK : IsCompact (Metric.sphere (0 : n → ℝ) 1) := isCompact_sphere 0 1
  have hq : Continuous fun p : X × (n → ℝ) => p.2 ⬝ᵥ f p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct ((hf.comp continuous_fst).matrix_mulVec continuous_snd)
  have key : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ Metric.sphere (0 : n → ℝ) 1, 0 < v ⬝ᵥ f x *ᵥ v := by
    refine hK.eventually_forall_of_forall_eventually fun v aux_sym_6589 => ?_
    have aux_sym_10642 : v ≠ 0 := by
      rintro rfl
      simp at aux_sym_6589
    have hpos : 0 < v ⬝ᵥ f x₀ *ᵥ v := by simpa using h₀.dotProduct_mulVec_pos aux_sym_10642
    exact (hq.tendsto (x₀, v)).eventually (lt_mem_nhds hpos)
  filter_upwards [key] with x hx
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun v aux_sym_6589 => ?_⟩
  · change (f x)ᴴ = f x
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hs x
  have hn : 0 < ‖v‖ := norm_pos_iff.2 aux_sym_6589
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖v‖⁻¹ := inv_pos.2 hn
  have h' := (pos_iff_pos_of_mul_pos ((pos_iff_pos_of_mul_pos h).1 hi)).1 hi
  simpa using h'

private lemma mem_of_matrix_complex_lem_2 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs1421 τ) :
    τ ∈ matrixComplexDef_18 g := by
  unfold AuxNs1421 at h
  change ((τ + τᵀ).map Complex.im).PosDef
  rw [h.1.eq]
  have aux_sym_5060 : (τ + τ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    ext i j
    simp
  rw [aux_sym_5060]
  exact h.2.add h.2

private lemma convex_complex_lem (g : ℕ) :
    Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | AuxNs1421 τ} := by
  intro τ₁ h₁ τ₂ h₂ a b ha hb hab
  simp only [mem_ofPred_eq] at h₁ h₂ ⊢
  unfold AuxNs1421 at h₁ h₂ ⊢
  refine ⟨(h₁.1.smul a).add (h₂.1.smul b), ?_⟩
  have aux_sym_5060 : (a • τ₁ + b • τ₂).map Complex.im =
      a • τ₁.map Complex.im + b • τ₂.map Complex.im := by
    ext i j
    simp
  rw [aux_sym_5060]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using h₂.2
  · exact (h₁.2.smul ha').add_posSemidef (h₂.2.posSemidef.smul hb)

private lemma complex_mem_of_matrix_lem {g : ℕ} {x y : Matrix (Fin g) (Fin g) ℂ} (hx : x.IsSymm)
    (hy : y.IsSymm) {V : Set (Matrix (Fin g) (Fin g) ℂ)} (hV : IsOpen V) :
    IsOpen {t : ℂ | x + t • (y - x) ∈ V ∧ AuxNs1421 (x + t • (y - x))} := by
  have hL : Continuous fun t : ℂ => x + t • (y - x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsymm : ∀ t : ℂ, (x + t • (y - x)).IsSymm := fun t => hx.add ((hy.sub hx).smul t)
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨htV, htS⟩
  unfold AuxNs1421 at htS
  have h₁ : ∀ᶠ s in 𝓝 t, x + s • (y - x) ∈ V :=
    hL.continuousAt.preimage_mem_nhds (hV.mem_nhds htV)
  have h₂ : ∀ᶠ s in 𝓝 t, ((x + s • (y - x)).map Complex.im).PosDef :=
    eventually_nhds_of_matrix_lem_2 (hL.matrix_map continuous_im) (fun s => (hsymm s).map _) htS.2
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  exact ⟨hs₁, hsymm s, hs₂⟩

private lemma convex_complex_mem_of_matrix_lem {g : ℕ} (x y : Matrix (Fin g) (Fin g) ℂ)
    {V : Set (Matrix (Fin g) (Fin g) ℂ)} (hV : Convex ℝ V) :
    Convex ℝ {t : ℂ | x + t • (y - x) ∈ V ∧ AuxNs1421 (x + t • (y - x))} := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have key : x + (a • t₁ + (1 - a) • t₂) • (y - x) =
      a • (x + t₁ • (y - x)) + (1 - a) • (x + t₂ • (y - x)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Complex.real_smul]
    push_cast
    ring
  change x + (a • t₁ + (1 - a) • t₂) • (y - x) ∈ V ∧
    AuxNs1421 (x + (a • t₁ + (1 - a) • t₂) • (y - x))
  rw [key]
  exact ⟨hV ht₁.1 ht₂.1 ha hb hab, convex_complex_lem g ht₁.2 ht₂.2 ha hb hab⟩

private lemma eq_zero_of_complex_deriv_lem_18 {W : Set ℂ} (h_step_51250 : IsOpen W) (h_step_16388 : Convex ℝ W) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h W) {z₀ : ℂ} (hz₀ : z₀ ∈ W) (aux_sym_8036 : h z₀ ≠ 0) :
    {t | t ∈ W ∧ h t = 0}.Countable := by
  have ha : AnalyticOnNhd ℂ h W := hd.analyticOnNhd h_step_51250
  apply IsLindelof.countable (HereditarilyLindelofSpace.isLindelof _)
  rw [discreteTopology_subtype_iff]
  rintro z ⟨h_step_52143, -⟩
  rcases (ha z h_step_52143).eventually_eq_zero_or_eventually_ne_zero with h' | h'
  · exact (aux_sym_8036 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero h_step_16388.isPreconnected h_step_52143 h'
      hz₀)).elim
  · rw [inf_principal_eq_bot]
    filter_upwards [h'] with w hw h_step_22276
    exact hw h_step_22276.2

private lemma lin_indep_complex_lem_14 (c : ℝ) (hc : c ≠ 0) :
    LinearIndependent ℝ ![(c : ℂ), I] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h₁ := congrArg Complex.re hst
  have h₂ := congrArg Complex.im hst
  simp at h₁ h₂
  exact ⟨by simpa [hc] using h₁, h₂⟩

private lemma complex_subset_of_convex_lem {W Z : Set ℂ} (h_step_16388 : Convex ℝ W) (h_step_51250 : IsOpen W)
    (h₀ : (0 : ℂ) ∈ W) (h₁ : (1 : ℂ) ∈ W) (aux_sym_5944 : Z.Countable) (h_step_50784 : (0 : ℂ) ∉ Z)
    (h_step_36164 : (1 : ℂ) ∉ Z) : ∃ m : ℂ, segment ℝ 0 m ∪ segment ℝ m 1 ⊆ W \ Z := by
  have hdisj : ∀ (d : ℝ), d ≠ 0 → ((1 / 2 : ℂ) + (d : ℂ)) ∉ Z →
      Set.Countable {t : ℝ | ([(1 / 2 : ℂ) + (d : ℂ) -[ℝ] (1 / 2 : ℂ) + t • I] ∩ Z).Nonempty} := by
    intro d hd h_step_29461
    apply countable_ofPred_nonempty_of_disjoint _ (fun t => inter_subset_right) aux_sym_5944
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {(1 / 2 : ℂ) + (d : ℂ)} ∩ Z = ∅ := singleton_inter_eq_empty.2 h_step_29461
    rw [inter_assoc, inter_comm Z, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff,
      ← N]
    apply inter_subset_inter_left
    exact (segment_inter_eq_endpoint_of_linearIndependent_of_ne
      (lin_indep_complex_lem_14 d hd) htt'.symm _).subset
  have hA := hdisj (-(1 / 2)) (by norm_num) (by convert h_step_50784 using 1; norm_num)
  have hB := hdisj (1 / 2) (by norm_num) (by convert h_step_36164 using 1; norm_num)
  have hφ : Continuous fun s : ℝ => (1 / 2 : ℂ) + s • I :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc : (1 / 2 : ℂ) ∈ W := by
    have := h_step_16388 h₀ h₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    rw [Complex.ext_iff]
    norm_num
  have hU : IsOpen ((fun s : ℝ => (1 / 2 : ℂ) + s • I) ⁻¹' W) := h_step_51250.preimage hφ
  have aux_sym_8036 : ((fun s : ℝ => (1 / 2 : ℂ) + s • I) ⁻¹' W).Nonempty := ⟨0, by simpa using hc⟩
  obtain ⟨t, ht, h_step_26790⟩ := ((hA.union hB).dense_compl ℝ).exists_mem_open hU aux_sym_8036
  simp only [mem_compl_iff, mem_union, not_or, mem_ofPred_eq, not_nonempty_iff_eq_empty] at ht
  simp only [mem_preimage] at h_step_26790
  refine ⟨(1 / 2 : ℂ) + t • I, ?_⟩
  rintro z (hz | hz)
  · refine ⟨h_step_16388.segment_subset h₀ h_step_26790 hz, fun h_step_1294 => ?_⟩
    have hz' : z ∈ [(1 / 2 : ℂ) + ((-(1 / 2) : ℝ) : ℂ) -[ℝ] (1 / 2 : ℂ) + t • I] ∩ Z := by
      refine ⟨?_, h_step_1294⟩
      convert hz using 2
      norm_num
    rw [ht.1] at hz'
    exact hz'
  · refine ⟨h_step_16388.segment_subset h_step_26790 h₁ hz, fun h_step_1294 => ?_⟩
    have hz' : z ∈ [(1 / 2 : ℂ) + ((1 / 2 : ℝ) : ℂ) -[ℝ] (1 / 2 : ℂ) + t • I] ∩ Z := by
      refine ⟨?_, h_step_1294⟩
      rw [segment_symm]
      convert hz using 2
      norm_num
    rw [ht.2] at hz'
    exact hz'

theorem aux_lem_32824 : convexMatrixComplexDef := by
  intro g F hF V hVc hVo
  apply isPreconnected_of_forall_pair
  rintro x ⟨hxV, hxS, hxF⟩ y ⟨hyV, hyS, aux_sym_8175⟩
  have h_step_2869 := hxS
  have h_step_22319 := hyS
  unfold AuxNs1421 at h_step_2869 h_step_22319
  let W : Set ℂ := {t : ℂ | x + t • (y - x) ∈ V ∧ AuxNs1421 (x + t • (y - x))}
  have h_step_51250 : IsOpen W := complex_mem_of_matrix_lem h_step_2869.1 h_step_22319.1 hVo
  have h_step_16388 : Convex ℝ W := convex_complex_mem_of_matrix_lem x y hVc
  have h_step_44149 : (0 : ℂ) ∈ W := by
    change x + (0 : ℂ) • (y - x) ∈ V ∧ AuxNs1421 (x + (0 : ℂ) • (y - x))
    simpa using ⟨hxV, hxS⟩
  have hW₁ : (1 : ℂ) ∈ W := by
    change x + (1 : ℂ) • (y - x) ∈ V ∧ AuxNs1421 (x + (1 : ℂ) • (y - x))
    simpa using ⟨hyV, hyS⟩
  have hd : DifferentiableOn ℂ (fun t : ℂ => F (x + t • (y - x))) W := by
    intro t ht
    have hD := hF _ (mem_of_matrix_complex_lem_2 ht.2) (y - x)
    have hD' : DifferentiableAt ℂ (fun s : ℂ => F (x + t • (y - x) + s • (y - x)))
        ((fun u : ℂ => u - t) t) := by simpa using hD
    have hsub : DifferentiableAt ℂ (fun u : ℂ => u - t) t := differentiableAt_id.sub_const t
    have hcomp := hD'.comp (f := fun u : ℂ => u - t) t hsub
    have heq : (fun u : ℂ => F (x + u • (y - x))) =
        (fun s : ℂ => F (x + t • (y - x) + s • (y - x))) ∘ (fun u : ℂ => u - t) := by
      funext u
      simp only [Function.comp_apply]
      congr 1
      rw [sub_smul]
      abel
    rw [heq]
    exact hcomp.differentiableWithinAt
  have aux_sym_5944 := eq_zero_of_complex_deriv_lem_18 h_step_51250 h_step_16388 hd h_step_44149 (by simpa using hxF)
  obtain ⟨m, hm⟩ := complex_subset_of_convex_lem h_step_16388 h_step_51250 h_step_44149 hW₁ aux_sym_5944
    (fun h => hxF (by simpa using h.2)) (fun h => aux_sym_8175 (by simpa using h.2))
  refine ⟨(fun t : ℂ => x + t • (y - x)) '' (segment ℝ 0 m ∪ segment ℝ m 1), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨⟨htV, htS⟩, h_step_22590⟩ := hm ht
    exact ⟨htV, htS, fun h => h_step_22590 ⟨⟨htV, htS⟩, h⟩⟩
  · exact ⟨0, Or.inl (left_mem_segment ℝ 0 m), by simp⟩
  · exact ⟨1, Or.inr (right_mem_segment ℝ m 1), by simp⟩
  · exact (IsPreconnected.union m (right_mem_segment ℝ 0 m) (left_mem_segment ℝ m 1)
      (convex_segment 0 m).isPreconnected (convex_segment m 1).isPreconnected).image _
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn

end aux_sym_5167.aux_sym_6953
