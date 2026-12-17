import Proofs.NumberField.NumberFieldPlaceTrace8

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def complexDef_596 (z : mixedSpace F) : mixedSpace F :=
  (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)

private theorem aux_lem_11990 (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) =
        placeSumDef F (complexDef_596 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [placeSumDef, complexDef_596, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring

private theorem aux_eq_lem_5008 (u u' v : mixedSpace F) :
    placeSumDef F (u + u') v = placeSumDef F u v + placeSumDef F u' v := by
  simp only [placeSumDef, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem aux_eq_lem_10347 (u v v' : mixedSpace F) :
    placeSumDef F u (v + v') = placeSumDef F u v + placeSumDef F u v' := by
  simp only [placeSumDef, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring

private theorem aux_eq_lem_15337 (c : ℝ) (u v : mixedSpace F) :
    placeSumDef F (c • u) v = c * placeSumDef F u v := by
  simp only [placeSumDef, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

private theorem aux_eq_lem_7560 (u x v : mixedSpace F) :
    placeSumDef F u (x * v) = placeSumDef F (x * u) v := by
  simp only [placeSumDef, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf

omit [NumberField F] in
private theorem aux_injective_lem_204 : Function.Injective (complexDef_596 (F := F)) := by
  intro z z' h
  simp only [complexDef_596, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this

private theorem aux_eq_lem_21 (u v : mixedSpace F) : placeSumDef F u v = placeSumDef F v u := by
  simp only [placeSumDef, mul_comm]

private theorem aux_eq_zero_lem_1529 (u : mixedSpace F) : placeSumDef F u 0 = 0 := by
  simp [placeSumDef]

private theorem place_norm_eq_lem_8 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem norm_le_lem_122 (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (complexDef_596 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [place_norm_eq_lem_8, place_norm_eq_lem_8 z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [complexDef_596, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
private theorem aux_eq_lem_7262 (c : ℝ) (u v : mixedSpace F) :
    placeSumDef F u (c • v) = c * placeSumDef F u v := by
  rw [aux_eq_lem_21, aux_eq_lem_15337, aux_eq_lem_21]

theorem norm_ne_zero_of_submodule_lem (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε)
    (y : auxDef_14109 F) (hy : y ≠ 0)
    (h_step_35907 : submoduleInnerProdNormDef_2 (Submodule.span ℤ
        (Set.range fun p : 𝓞 F × 𝓞 F => aux_sym_4519 F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖aux_sym_4519 F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := complexDef_596 (e y₁)
  set q := complexDef_596 (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (aux_sym_4519 F x ε (a, b)) =
      placeSumDef F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + placeSumDef F (ε⁻¹ • q)
          (mixedEmbedding F b) := by
    intro a b
    have hs : aux_sym_4519 F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a),
        e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, aux_lem_11990, aux_lem_11990]
    change placeSumDef F p _ + placeSumDef F q _ = _
    simp only [aux_eq_lem_5008, aux_eq_lem_10347, aux_eq_lem_15337, aux_eq_lem_7262]
    rw [aux_eq_lem_7560 q x]
    ring
  have hmem : ∀ a b : 𝓞 F, aux_sym_4519 F x ε ((a : F), (b : F)) ∈
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => aux_sym_4519 F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := aux_eq_lem_15471 (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := h_step_35907 _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [aux_eq_zero_lem_1529] using hm
  obtain ⟨β, hβ, h_step_42089⟩ := aux_eq_lem_15471 (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := h_step_35907 _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [aux_eq_zero_lem_1529] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [h_step_42089, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have h_step_15321 : aux_sym_4519 F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : aux_sym_4519 F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coe.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coe.mpr hα)), β,
      hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have aux_sym_2439 : q = complexDef_596 (e 0) := by simp [hq, hα0, complexDef_596]; rfl
    have hp0 : p = complexDef_596 (e 0) := by simp [hp, hα0, h2, complexDef_596]; rfl
    have hy1 : y₁ = 0 := e.injective (aux_injective_lem_204 hp0)
    have hy2 : y₂ = 0 := e.injective (aux_injective_lem_204 aux_sym_2439)
    apply hy
    have h_step_17688 : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [h_step_17688, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [h_step_15321, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := norm_le_lem_122 y₁
    have h2 := norm_le_lem_122 y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]

end aux_sym_5167.aux_sym_10058
