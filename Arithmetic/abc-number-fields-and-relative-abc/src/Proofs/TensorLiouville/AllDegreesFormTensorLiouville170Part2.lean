import Proofs.TensorLiouville.AllDegreesFormWittSubspace1036

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def tensorLiouvilleDef_170 (z : mixedSpace F) : mixedSpace F :=
  (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)

private theorem tensor_liouville_eq_lem_336 (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) =
        infPlaceSumDef F (tensorLiouvilleDef_170 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [infPlaceSumDef, tensorLiouvilleDef_170, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring

private theorem tensor_liouville_eq_lem_280 (u u' v : mixedSpace F) :
    infPlaceSumDef F (u + u') v = infPlaceSumDef F u v + infPlaceSumDef F u' v := by
  simp only [infPlaceSumDef, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem tensor_liouville_eq_lem_610 (u v v' : mixedSpace F) :
    infPlaceSumDef F u (v + v') = infPlaceSumDef F u v + infPlaceSumDef F u v' := by
  simp only [infPlaceSumDef, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring

private theorem tensor_liouville_eq_lem_884 (c : ℝ) (u v : mixedSpace F) :
    infPlaceSumDef F (c • u) v = c * infPlaceSumDef F u v := by
  simp only [infPlaceSumDef, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

private theorem tensor_liouville_eq_lem_442 (u x v : mixedSpace F) :
    infPlaceSumDef F u (x * v) = infPlaceSumDef F (x * u) v := by
  simp only [infPlaceSumDef, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf

omit [NumberField F] in
private theorem inj_eq_lem_286 : Function.Injective (tensorLiouvilleDef_170 (F := F)) := by
  intro z z' h
  simp only [tensorLiouvilleDef_170, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this

private theorem tensor_liouville_eq_zero_lem (u v : mixedSpace F) : infPlaceSumDef F u v = infPlaceSumDef F v u := by
  simp only [infPlaceSumDef, mul_comm]

private theorem inf_place_norm_sum_eq_zero_lem (u : mixedSpace F) : infPlaceSumDef F u 0 = 0 := by
  simp [infPlaceSumDef]

private theorem inf_place_norm_prop_lem_2 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem norm_le_lem_512 (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (tensorLiouvilleDef_170 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [inf_place_norm_prop_lem_2, inf_place_norm_prop_lem_2 z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [tensorLiouvilleDef_170, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
private theorem tensor_liouville_eq_lem_428 (c : ℝ) (u v : mixedSpace F) :
    infPlaceSumDef F u (c • v) = c * infPlaceSumDef F u v := by
  rw [tensor_liouville_eq_zero_lem, tensor_liouville_eq_lem_884, tensor_liouville_eq_zero_lem]

theorem ideal_norm_exists_of_submodule_lem (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε)
    (y : wittSubspaceDef_1036 F) (hy : y ≠ 0)
    (h_sum_hyp_218 : IsSubmoduleExistsPred112 (Submodule.span ℤ
        (Set.range fun p : 𝓞 F × 𝓞 F => wittSubspaceDef_454 F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖wittSubspaceDef_454 F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := tensorLiouvilleDef_170 (e y₁)
  set q := tensorLiouvilleDef_170 (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (wittSubspaceDef_454 F x ε (a, b)) =
      infPlaceSumDef F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + infPlaceSumDef F (ε⁻¹ • q)
          (mixedEmbedding F b) := by
    intro a b
    have hs : wittSubspaceDef_454 F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a),
        e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, tensor_liouville_eq_lem_336, tensor_liouville_eq_lem_336]
    change infPlaceSumDef F p _ + infPlaceSumDef F q _ = _
    simp only [tensor_liouville_eq_lem_280, tensor_liouville_eq_lem_610, tensor_liouville_eq_lem_884, tensor_liouville_eq_lem_428]
    rw [tensor_liouville_eq_lem_442 q x]
    ring
  have hmem : ∀ a b : 𝓞 F, wittSubspaceDef_454 F x ε ((a : F), (b : F)) ∈
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => wittSubspaceDef_454 F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := ideal_exists_lem_100 (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := h_sum_hyp_218 _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [inf_place_norm_sum_eq_zero_lem] using hm
  obtain ⟨β, hβ, h_step_hyp_47598⟩ := ideal_exists_lem_100 (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := h_sum_hyp_218 _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [inf_place_norm_sum_eq_zero_lem] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [h_step_hyp_47598, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have h_eventually_hyp_76 : wittSubspaceDef_454 F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : wittSubspaceDef_454 F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coe.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coe.mpr hα)), β,
      hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have polynomial_rings_eq_lem_1442 : q = tensorLiouvilleDef_170 (e 0) := by simp [hq, hα0, tensorLiouvilleDef_170]; rfl
    have hp0 : p = tensorLiouvilleDef_170 (e 0) := by simp [hp, hα0, h2, tensorLiouvilleDef_170]; rfl
    have hy1 : y₁ = 0 := e.injective (inj_eq_lem_286 hp0)
    have hy2 : y₂ = 0 := e.injective (inj_eq_lem_286 polynomial_rings_eq_lem_1442)
    apply hy
    have h_step_hyp_19990 : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [h_step_hyp_19990, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [h_eventually_hyp_76, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := norm_le_lem_512 y₁
    have h2 := norm_le_lem_512 y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]

end Arithmetic2.AllDegreesForm
