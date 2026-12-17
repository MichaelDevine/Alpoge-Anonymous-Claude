import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixSubmodule69
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem prod_ne_zero_of_complex_finset_lem {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : aux_sym_5591 (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ aux_sym_8103 θ c₀ 𝒰 T' = aux_sym_8103 θ c₀ 𝒰 T := by
  obtain ⟨s, hs, h⟩ := h
  have h1 : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by
    simp only [h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  refine ⟨fun h0 => h1 ▸ mul_ne_zero (pow_ne_zero _ hs) h0, funext ?_⟩
  rintro (_ | k)
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [h1, h, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hs]

theorem aux_lem_9623 : auxDef_5327 := by
  intro aux_sym_1247 aux_sym_7937 h_step_42815 aux_sym_4137 h_step_37193 aux_sym_4079 aux_sym_9404 cl aux_sym_7554 aux_sym_2362 aux_sym_4537 g r M c 𝒯 hG
  classical
  have hB := aux_sym_9404 g r M c 𝒯 hG
  obtain ⟨aux_sym_9255, h_step_8070, 𝓗, hH, -, -, h_step_7003, -⟩ := aux_sym_4537 g r
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => co M (sym v) k) (aux_sym_7695 g r) := fun k => ((hH _).1 (h_step_7003 M k)).1
  have aux_sym_7565 : ∀ c₀, ∀ v ∈ aux_sym_7695 g r, co M (sym v) c₀ ≠ 0 → ∃ f : aux_sym_6959 (g + r) → aux_sym_3063 g r M,
      Function.Injective (fderiv ℂ (fun y p => F.aux_sym_138 (co M) c₀ (sym y) (f p)) v) := fun c₀ v aux_sym_6589 h0 => by
    have hR : ∀ k, DifferentiableAt ℂ (fun y => F.aux_sym_138 (co M) c₀ (sym y) k) v := fun k =>
      ((hA k v aux_sym_6589).div (hA c₀ v aux_sym_6589) h0).differentiableAt
    obtain ⟨f, hf⟩ := complex_eq_zero_lem_53
      (fun k => (fderiv ℂ (fun y => F.aux_sym_138 (co M) c₀ (sym y) k) v : complexDef_360 (g + r) →ₗ[ℂ] ℂ)) fun z hz => by
        refine aux_eq_lem_6860 ((hB.aux_sym_8220 (sym v) aux_sym_6589 (sym z) (fderiv ℂ (fun y => co M (sym y) c₀) v z / co M (sym v) c₀)
          (aux_eq_lem_10538 z) fun k => ?_).trans linearMapDef_78.map_zero.symm)
        have h1 := aux_eq_lem_1735 (hA k v aux_sym_6589).differentiableAt (sym z)
        have h2 : ∀ t : ℂ, sym (aux_sym_1184 (sym v + t • sym z)) = sym v + t • sym z := fun t =>
          aux_eq_lem_13595 (by rw [transpose_add, transpose_smul, aux_eq_lem_10538, aux_eq_lem_10538])
        have h3 : (fun y => co M (sym y) k) =ᶠ[𝓝 v] (fun y => F.aux_sym_138 (co M) c₀ (sym y) k) * fun y => co M (sym y) c₀ :=
          ((hA c₀ v aux_sym_6589).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        simp only [h2, aux_eq_lem_569] at h1
        rw [h1, h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v aux_sym_6589).differentiableAt]
        have h4 : fderiv ℂ (fun y => F.aux_sym_138 (co M) c₀ (sym y) k) v z = 0 := hz k
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4]
        unfold F.aux_sym_138
        ring
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => hR (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p
  refine ⟨aux_sym_7565, fun 𝒰 h_step_34892 c₀ hc₀ => ?_⟩
  set Ω : Set (complexDef_360 (g + r)) := sym ⁻¹' complexFinsetProdDef_5 (aux_sym_10858 g r) (co M) 𝒰 with h_step_54887
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, co M (sym v) k) (aux_sym_7695 g r) := ((hH _).1 (prod_mem_of_complex_finset_lem_11 _ fun k => h_step_7003 M k)).1
  have aux_sym_8036 : ∀ v ∈ Ω, co M (sym v) c₀ ≠ 0 := fun v aux_sym_6589 => Finset.prod_ne_zero_iff.1 aux_sym_6589.2 _ hc₀
  have hden : ∀ γ ∈ aux_sym_5353 g r M, ∀ v ∈ aux_sym_7695 g r, (den γ.1 (sym v)).det ≠ 0 := fun γ hγ v aux_sym_6589 => by
    obtain ⟨-, γ₀, -, -, h, -⟩ := (aux_sym_7937 g r).2.2.1 γ ((hB.mem γ).1 hγ).1
    rw [(h_step_42815 g r).2.2.1 γ ((hB.mem γ).1 hγ).1, ← h]
    exact (((aux_sym_1247 g).2.1 γ₀).2 _ aux_sym_6589.2).1
  have hst : ∀ γ ∈ aux_sym_5353 g r M, ∀ v ∈ Ω, auxDef_2809 γ v ∈ Ω ∧ aux_sym_8103 (co M) c₀ 𝒰 (sym (auxDef_2809 γ v)) = aux_sym_8103 (co M) c₀ 𝒰 (sym v) := by
    intro γ hγ v aux_sym_6589
    obtain ⟨h1, h2⟩ := (hB.mem γ).1 hγ
    obtain ⟨h3, h4⟩ := prod_ne_zero_of_complex_finset_lem c₀ 𝒰 (h2 _ aux_sym_6589.1)
    rw [h_step_54887, Set.mem_preimage, ((aux_sym_4079 _ v).2 γ (hden γ hγ v aux_sym_6589.1)).2.1]
    refine ⟨⟨?_, h3 aux_sym_6589.2⟩, h4⟩
    rw [(aux_sym_1247 _).1]
    exact ((aux_sym_4137 g r _ aux_sym_6589.1).2.2.2 _ ((aux_sym_7937 g r).2.2.1 γ h1).1).1
  have h_step_36781 : ∀ T ∈ aux_sym_10858 g r, aux_sym_1184 T ∈ aux_sym_7695 g r := fun T h => by show sym _ ∈ aux_sym_10858 g r; rwa [aux_eq_lem_13595 h.1]
  refine ⟨⟨aux_sym_5353 g r M, Ω, fun v => aux_sym_8103 (co M) c₀ 𝒰 (sym v),
    isOpen_iff_mem_nhds.2 fun v aux_sym_6589 => Filter.Eventually.and (aux_sym_9255.mem_nhds aux_sym_6589.1)
      ((hπ v aux_sym_6589.1).continuousAt.eventually_ne aux_sym_6589.2), fun γ hγ v aux_sym_6589 => hden γ hγ v aux_sym_6589.1, hst,
    fun v aux_sym_6589 => analyticAt_pi_iff.2 ?_, fun v aux_sym_6589 => (aux_sym_7565 c₀ v aux_sym_6589.1 (aux_sym_8036 v aux_sym_6589)).elim fun f hf => ⟨fun p => some (f p), hf⟩,
    fun K hK => ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨fun γ hγ => ⟨((hB.mem γ).1 hγ).1, ?_⟩, fun v aux_sym_6589 => aux_sym_6589.1, ?_,
      fun v aux_sym_6589 v' hv' h => ?_, aux_sym_7554 _ _ _ aux_sym_9255 h_step_8070 hπ⟩, fun h_step_16064 => ?_⟩
  · rintro (_ | k)
    exacts [((hA c₀ v aux_sym_6589.1).pow _).div (hπ v aux_sym_6589.1) aux_sym_6589.2, (hA k v aux_sym_6589.1).div (hA c₀ v aux_sym_6589.1) (aux_sym_8036 v aux_sym_6589)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨K', hK1, hK2, h_step_2971⟩ := hB.proper {y ∈ closedBall 0 R | 1 ≤ R * ‖∏ k ∈ 𝒰, y k‖}
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.isClosed_le (by fun_prop) (by fun_prop))
        fun _ h => h.1) fun y hy => of_complex_finset_lem h_step_34892 fun h0 => by
          have := hy.2
          rw [h0, norm_zero, mul_zero] at this
          exact absurd this (by norm_num)
    have hc : IsCompact (aux_sym_1184 '' K') := hK2.image (continuous_pi fun p => continuous_apply_apply p.1.1 p.1.2)
    have hsub : aux_sym_1184 '' K' ⊆ aux_sym_7695 g r := by
      rintro _ ⟨T, hT, rfl⟩
      exact h_step_36781 T (hK1 hT)
    refine ⟨{v ∈ aux_sym_1184 '' K' | ‖co M (sym v)‖ ^ 𝒰.card ≤
      ((2 + R) ^ (𝒰.card + 1)) ^ 𝒰.card * ‖∏ k ∈ 𝒰, co M (sym v) k‖}, fun v aux_sym_6589 => ⟨hsub aux_sym_6589.1, fun h0 => ?_⟩,
      hc.of_isClosed_subset (hc.isClosed.isClosed_le
        (((continuousOn_pi.2 fun k => (hA k).continuousOn.mono hsub).norm).pow _)
        (continuousOn_const.mul (hπ.continuousOn.mono hsub).norm)) fun _ h => h.1, fun v aux_sym_6589 hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hB.off _ (hsub aux_sym_6589.1)).2 none
      have := aux_sym_6589.2
      rw [h0, norm_zero, mul_zero] at this
      exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 fun h => hj (congrFun h _)) _))
    · have hle : ∀ j, ‖aux_sym_8103 (co M) c₀ 𝒰 (sym v) j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (hR _ hx)
      obtain ⟨γ, hγ, T, hT, h1⟩ := h_step_2971 _ aux_sym_6589.1 (co M (sym v) c₀)⁻¹ ⟨by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hR _ hx))]
        exact fun k => (congrArg norm (div_eq_inv_mul _ _)).symm.trans_le (hle (some k)), by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hle none) (norm_nonneg _))
        have h2 := aux_sym_8036 v aux_sym_6589
        have h3 := aux_sym_6589.2
        rw [← norm_mul, ← norm_one (α := ℂ)]
        congr 1
        simp only [aux_sym_8103, Option.elim, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]
        field_simp⟩
      have h2 : auxDef_2809 γ⁻¹ v = aux_sym_1184 T := by
        have h3 := (aux_sym_4079 _ (aux_sym_1184 T)).2 γ (hden γ hγ _ (h_step_36781 T (hK1 hT)))
        rw [aux_eq_lem_6860 (v := v) (h1.trans (by rw [h3.2.1, aux_eq_lem_13595 (hK1 hT).1])), ← (h3.2.2.2 γ⁻¹).2, inv_mul_cancel,
          (aux_sym_4079 _ _).1]
      obtain ⟨h4, h5⟩ := hst γ⁻¹ ((aux_sym_5353 g r M).inv_mem hγ) v aux_sym_6589
      refine ⟨γ⁻¹, (aux_sym_5353 g r M).inv_mem hγ, ⟨T, hT, h2.symm⟩, ?_⟩
      rw [norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => 
        ((norm_card_le_of_complex_lem_24 (X := aux_sym_10858 g r) (θ := co M) (T := sym (auxDef_2809 γ⁻¹ v)) hc₀ h4).2 k hk).trans ?_
      rw [h5]
      gcongr
      exact hR _ hx
  · have hd : ((4 : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (hG.aux_sym_5190.2.1.mul_left 2)
    exact (hB.aux_sym_6874 γ hγ).1.imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h.2 i j)
  · obtain ⟨C, hC⟩ := hB.aux_sym_6938
    refine ⟨C * (((𝒰.card + 1) * 4 ^ g : ℕ) : ℝ), fun v aux_sym_6589 i j => ?_⟩
    obtain ⟨-, h2⟩ := norm_card_le_of_complex_lem_24 (X := aux_sym_10858 g r) (θ := co M) (T := sym v) hc₀ aux_sym_6589
    obtain ⟨T, hT, hT'⟩ := h_step_34892.1
    rw [mul_assoc, ← Real.log_pow]
    have h_step_2433 : 2 ≤ 2 + ‖aux_sym_8103 (co M) c₀ 𝒰 (sym v)‖ := le_add_of_nonneg_right (norm_nonneg _)
    refine hC _ aux_sym_6589.1 T hT _ (h_step_2433.trans (le_self_pow₀ (by linarith) (by positivity))) ?_ (fun o => ?_) i j
    · rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)
    · obtain ⟨j, hj⟩ := h_step_34892.2 o
      exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
        (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity))
  · obtain ⟨γ, hγ, h1⟩ := hB.sep _ aux_sym_6589.1 _ hv'.1 ⟨co M (sym v') c₀ / co M (sym v) c₀,
      div_ne_zero (aux_sym_8036 _ hv') (aux_sym_8036 _ aux_sym_6589), funext fun k => by
        have h3 : co M (sym v) k / _ = co M (sym v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (aux_sym_8036 _ hv')]⟩
    exact ⟨γ, hγ, by rw [auxDef_2809, ← h1, aux_eq_lem_569]⟩
  · obtain ⟨v0, aux_sym_10642 : v0 ∈ Ω⟩ := h_step_16064
    obtain ⟨𝔭, -, h_step_13091⟩ := (h_step_37193 g r).2.1
    obtain ⟨P, hP, aux_sym_5944, hiff⟩ := (aux_sym_2362 _ _ (aux_sym_10858 g r) (co M) 𝒰 _ hc₀).2 (fun x hx0 hrel => by
      have := (cl g r M c 𝒯 hG 𝔭 _ (h_step_13091 _ aux_sym_10642.1).1).2.2.2 x (of_complex_finset_lem h_step_34892 hx0)
      rw [(h_step_13091 _ aux_sym_10642.1).2.1] at this
      exact this hrel) (aux_sym_10858 g r) ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, aux_sym_10642.1⟩, by
        rintro _ _ ⟨𝒴, h_step_6930, rfl⟩ ⟨𝒵, h_step_26978, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn T' hT' => ⟨hT', fun Φ' h_step_43071 => ?_⟩
        obtain ⟨T, hT, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ T ≠ 0 := by
          by_contra h
          exact hn ⟨hT, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ F.aux_sym_4243 (co (g := g) (r := r) M), AnalyticOnNhd ℂ (fun v => Ψ (sym v)) (aux_sym_7695 g r) := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v aux_sym_6589
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v aux_sym_6589) Q
        have := (han Φ' (h_step_26978 h_step_43071)).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_step_8070.isPreconnected (h_step_36781 T hT) (by
          filter_upwards [aux_sym_9255.mem_nhds (h_step_36781 T hT), (han Φ (h_step_6930 hΦ) _ (h_step_36781 T hT)).continuousAt.eventually_ne
            (by rwa [aux_eq_lem_13595 hT.1])] with y h1 h2
          exact ((hU h1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' h_step_43071) (h_step_36781 T' hT')
        rw [← aux_eq_lem_13595 hT'.1]
        exact this⟩ ⟨_, aux_sym_10642.1, aux_sym_10642⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨T, hT, rfl⟩ := aux_sym_5944 hz
      exact ⟨aux_sym_1184 T, by show sym _ ∈ complexFinsetProdDef_5 _ _ _; rwa [aux_eq_lem_13595 hT.1.1], by simp only [aux_eq_lem_13595 hT.1.1]⟩
    · rintro _ ⟨v, aux_sym_6589, rfl⟩
      exact (hiff _ aux_sym_6589).2 aux_sym_6589.1

end aux_sym_2832.aux_sym_5475
