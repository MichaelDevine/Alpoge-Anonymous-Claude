import Proofs.PolynomialRings.AllDegreesFormIdealFinrankSum
import Proofs.MatrixLinear.AllDegreesFormInfPlaceNormPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors ComplexConjugate

section Dual
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))

private def finrankDef_4 : Basis (Fin (finrank ℚ F)) ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω

private def finrankDef_24 : Basis (Fin (finrank ℚ F)) ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (finrankDef_4 ω)

private theorem finrank_eq_lem_98 (j : Fin (finrank ℚ F)) : finrankDef_4 ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j

private theorem witt_subspace_eq_of_finrank_lem_4 (k j : Fin (finrank ℚ F)) :
    Algebra.trace ℚ F (finrankDef_24 ω k * finrankDef_4 ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

private theorem witt_subspace_eq_of_finrank_lem_6 (k : Fin (finrank ℚ F)) (z : F) :
    Algebra.trace ℚ F (finrankDef_24 ω k * z) = (finrankDef_4 ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (finrankDef_24 ω k) = (finrankDef_4 ω).coord k := by
    refine (finrankDef_4 ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, witt_subspace_eq_of_finrank_lem_4, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'

private theorem witt_subspace_eq_of_finrank_lem_2 (k : Fin (finrank ℚ F)) (a : 𝓞 F) :
    Algebra.trace ℚ F (finrankDef_24 ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [witt_subspace_eq_of_finrank_lem_6]
  simp [finrankDef_4]

private theorem sum_eq_lem_1606 (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * finrankDef_4 ω j) • finrankDef_24 ω j := by
  conv_lhs => rw [← (finrankDef_24 ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finrankDef_24, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

private theorem matrix_sum_eq_lem_42 : ∑ j, ((ω j : 𝓞 F) : F) * finrankDef_24 ω j = 1 := by
  classical
  rw [(finrankDef_24 ω).ext_elem_iff]
  intro i
  rw [finrankDef_24, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (finrankDef_4 ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← witt_subspace_eq_of_finrank_lem_6]
  simp only [finrank_eq_lem_98, finrankDef_24]
  congr 1
  ring

private theorem sum_eq_of_finrank_lem_20 (x : 𝓞 F) (k : Fin (finrank ℚ F)) :
    (x : F) * finrankDef_24 ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * finrankDef_24 ω j := by
  conv_lhs => rw [sum_eq_lem_1606 ω ((x : F) * finrankDef_24 ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * finrankDef_24 ω k * finrankDef_4 ω j) =
      (ω.repr (x * ω j) k : ℚ) := by
    rw [← witt_subspace_eq_of_finrank_lem_2, finrank_eq_lem_98]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]

private theorem ideal_mem_of_finrank_lem (k : Fin (finrank ℚ F)) :
    finrankDef_24 ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := witt_subspace_eq_of_finrank_lem_2 ω k a
  simpa using h.symm

private theorem witt_subspace_eq_of_ideal_finrank_lem (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F))
    (k : Fin (finrank ℚ F)) : ∃ z : 𝓞 F, (z : F) = (δ : F) * finrankDef_24 ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (ideal_mem_of_finrank_lem ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2

end Dual

section House
variable {F : Type} [Field F] [NumberField F]

private theorem inf_place_prop_of_sum_lem_4 (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  classical
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x)
      fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]

private theorem witt_subspace_le_of_inf_place_lem_12 (y : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w y ≤ B) : house y ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private theorem witt_subspace_le_of_abs_lem_2 (y : F) (S : ℝ) (hS : 0 ≤ S)
    (h : ∀ a : 𝓞 F, |((Algebra.trace ℚ F (y * a) : ℚ) : ℝ)| ≤ S * house (a : F)) :
    house y ≤ 2 * S := by
  classical
  obtain ⟨w₀, -, hw₀⟩ :=
    Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w y) Finset.univ_nonempty
  set g := w₀ y with hg
  have hg0 : 0 ≤ g := apply_nonneg _ _
  have hy : house y ≤ g := witt_subspace_le_of_inf_place_lem_12 y g hg0 fun w => hw₀ w (Finset.mem_univ _)
  rcases hg0.eq_or_lt with h_ne_zero_hyp_436 | h_lt_hyp_1018
  · linarith
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  set μ := finrankExpDef_4 F with hμ
  have hμ0 : 0 < μ := by
    rw [hμ, finrankExpDef_4]; positivity
  set R : ℝ := 3 * d * μ with hR
  set e : ℂ := w₀.embedding y with he
  have coeff_ne_zero_of_val_lem : ‖e‖ = g := InfinitePlace.norm_embedding_eq w₀ y
  set t : InfinitePlace F → ℂ := fun w => if w = w₀ then ((R / g : ℝ) : ℂ) * conj e else 0
    with ht
  have h_norm_le_hyp_118 : ∀ w, ‖t w‖ ≤ R := by
    intro w
    simp only [ht]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Complex.norm_conj, coeff_ne_zero_of_val_lem, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_mul_cancel₀ _ h_lt_hyp_1018.ne']
    · rw [norm_zero]; positivity
  set x : mixedSpace F := (fun w => (t w.1).re, fun w => t w.1) with hx
  obtain ⟨u, hu, h_eq_hyp_3334⟩ := matrix_linear_eq_lem_11342 F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) x
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  have h_step_hyp_47996 : ∀ w : InfinitePlace F, ‖w.embedding (a : F) - t w‖ ≤ μ := by
    intro w
    have hc := h_eq_hyp_3334 w
    rw [mul_one] at hc
    by_cases hw : w.IsReal
    · rw [normAtPlace_apply_of_isReal hw] at hc
      have hr : ∀ z : F, w.embedding z = ((InfinitePlace.embedding_of_isReal hw z : ℝ) : ℂ) :=
        fun z => (InfinitePlace.embedding_of_isReal_apply hw z).symm
      have h_step_hyp_57022 : t w = (((t w).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [ht, Complex.ofReal_im]
          split_ifs with h0
          · subst h0
            rw [he, hr y, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
          · simp
      conv_lhs => rw [hr (a : F), h_step_hyp_57022]
      rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isReal] using hc
    · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [normAtPlace_apply_of_isComplex hw'] at hc
      rw [norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isComplex] using hc
  have ha : house ((a : 𝓞 F) : F) ≤ R + μ := by
    refine witt_subspace_le_of_inf_place_lem_12 _ _ (by positivity) fun w => ?_
    rw [← InfinitePlace.norm_embedding_eq]
    calc ‖w.embedding (a : F)‖ = ‖t w + (w.embedding (a : F) - t w)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖t w‖ + ‖w.embedding (a : F) - t w‖ := norm_add_le _ _
      _ ≤ R + μ := add_le_add (h_norm_le_hyp_118 w) (h_step_hyp_47996 w)
  have h_step_hyp_18170 : ∀ w, (w.embedding y * t w).re = if w = w₀ then R * g else 0 := by
    intro w
    simp only [ht]
    split_ifs with h0
    · rw [h0, ← he, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, coeff_ne_zero_of_val_lem, pow_two, ← mul_assoc,
        div_mul_cancel₀ _ h_lt_hyp_1018.ne']
    · simp
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ w : InfinitePlace F,
      (w.embedding y * t w).re - g * μ ≤ (w.embedding (y * a)).re := by
    intro w
    have h1 : w.embedding (y * a) =
        w.embedding y * t w + w.embedding y * (w.embedding (a : F) - t w) := by
      rw [map_mul]; ring
    have h2 : ‖w.embedding y * (w.embedding (a : F) - t w)‖ ≤ g * μ := by
      rw [norm_mul, InfinitePlace.norm_embedding_eq]
      exact mul_le_mul (hw₀ w (Finset.mem_univ _)) (h_step_hyp_47996 w) (norm_nonneg _) hg0
    have h3 := Complex.abs_re_le_norm (w.embedding y * (w.embedding (a : F) - t w))
    rw [h1, Complex.add_re]
    linarith [neg_abs_le (w.embedding y * (w.embedding (a : F) - t w)).re]
  have matrix_linear_mem_lem_1702 : R * g - d * (g * μ) ≤ ((Algebra.trace ℚ F (y * a) : ℚ) : ℝ) := by
    rw [inf_place_prop_of_sum_lem_4]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((w.embedding y * t w).re - g * μ) =
        (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, h_step_hyp_18170, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [← Finset.sum_mul, hd, ← InfinitePlace.sum_mult_eq]
      push_cast
      ring
    have hm : (1 : ℝ) ≤ w₀.mult := InfinitePlace.one_le_mult
    have h_le_hyp_1140 : 0 ≤ R * g := by positivity
    calc R * g - d * (g * μ) ≤ (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by nlinarith
      _ = _ := hsum.symm
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (polynomial_rings_le_of_mvpoly_poly_lem_152 w) (by positivity)
  have mvpoly_poly_ideal_exists_lem_42 := (le_abs_self _).trans (h a)
  have hS' : S * house ((a : 𝓞 F) : F) ≤ S * (R + μ) := mul_le_mul_of_nonneg_left ha hS
  have key : 2 * d * μ * g ≤ 2 * d * μ * (2 * S) := by
    rw [hR] at matrix_linear_mem_lem_1702 hS'
    have h1 : S * μ * 1 ≤ S * μ * d := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_3242 (mul_nonneg hS hμ0.le)
    linarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith

end House

theorem exp_eq_lem_126 : IdealFinrankSumStruct := by
  intro F _ _ ω hω
  refine ⟨fun k => finrankDef_24 ω k, fun j k => ?_, matrix_sum_eq_lem_42 ω, sum_eq_of_finrank_lem_20 ω, fun k => ?_,
    fun δ hδ k => witt_subspace_eq_of_ideal_finrank_lem ω δ hδ k⟩
  · rw [← finrank_eq_lem_98]
    exact witt_subspace_eq_of_finrank_lem_4 ω k j
  · refine witt_subspace_le_of_abs_lem_2 _ _ (Real.exp_pos _).le fun a => ?_
    rw [witt_subspace_eq_of_finrank_lem_2]
    have h := hω.abs_le_fld_16 a k
    push_cast
    exact h

end Arithmetic2.AllDegreesForm
