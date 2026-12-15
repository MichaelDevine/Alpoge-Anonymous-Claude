module
public import Proofs.ArtinGalois.CorollariesFieldCoeffSum4
public import Proofs.WittSubspace.CorollariesFinrankLt70
public import Proofs.WittSubspace.CorollariesInfPlaceProd

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

section Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]


private theorem ideal_norm_ideal_discr_eq_lem_4 : Real.log |(discr L : ℝ)| =
    Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) +
      finrank F L * Real.log |(discr F : ℝ)| := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hD : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) ≠ 0 := by
    intro h0
    have : (discr L).natAbs = 0 := by rw [h, h0, zero_mul]
    exact discr_ne_zero L (Int.natAbs_eq_zero.mp this)
  have hR : ((discr L).natAbs : ℝ) = (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
      ((discr F).natAbs : ℝ) ^ finrank F L := by exact_mod_cast h
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hR
  rw [hR, Real.log_mul (by exact_mod_cast hD) (pow_ne_zero _ (by simpa using discr_ne_zero F)),
    Real.log_pow]

private theorem log_height_log_abs_le_lem_6 {x : L} (hx : x ≠ 0) :
    Real.log |(Algebra.norm ℚ x : ℝ)| ≤ Height.logHeight₁ x := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, NumberField.logHeight₁_eq,
    Real.log_prod (fun w _ => pow_ne_zero _ ((_root_.map_ne_zero _).mpr hx))]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace L, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun w _ => ?_) hfin
  rw [Real.log_pow, Real.posLog_apply]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

private theorem fin_place_eq_zero_of_sum_lem {K : Type} [Field K] [NumberField K] {x : K}
    (hx : IsIntegral ℤ x) : ∑ᶠ v : FinitePlace K, Real.posLog (v x) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun v => (Real.posLog_eq_zero_iff _).mpr ?_
  let y : 𝓞 K := ⟨x, hx⟩
  rw [abs_of_nonneg (apply_nonneg v x), ← FinitePlace.norm_embedding_eq v x]
  exact FinitePlace.norm_le_one K v.maximalIdeal y

private theorem log_height_eq_lem_2 {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) {x : K}
    (hx : IsIntegral ℤ x) : Height.logHeight₁ (σ x) = Height.logHeight₁ x := by
  have h_step_hyp_32424 : IsIntegral ℤ (σ x) := hx.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)
  rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq, fin_place_eq_zero_of_sum_lem hx,
    fin_place_eq_zero_of_sum_lem h_step_hyp_32424]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm σ.symm)
    (fun w : InfinitePlace K => (w.mult : ℝ) * Real.posLog (w x)))
  refine Finset.sum_congr rfl fun w _ => ?_
  have hm : (σ.symm • w).mult = w.mult := by
    have h := InfinitePlace.isReal_smul_iff (σ := σ.symm) (w := w)
    simp only [InfinitePlace.mult]
    split_ifs <;> simp_all
  simp [MulAction.toPerm, hm]

private theorem artin_galois_le_lem_344 {K : Type} [Field K] [NumberField K] (s : Multiset K) :
    ht s.prod ≤ (s.map ht).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (log_height_le_lem_132 _ _).trans (by linarith)

private theorem deriv_log_nat_deg_le_lem {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] [Normal ℚ K] {p : L[X]} (hp : p.Monic) {θ : L} (hθ : IsIntegral ℤ θ)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : p.eval θ = 0) (hdvd : p ∣ (minpoly ℚ θ).map (algebraMap ℚ L)) :
    ht ((derivative p).eval θ) ≤ ((p.natDegree - 1 : ℕ) : ℝ) * (2 * ht θ + Real.log 2) := by
  classical
  set ι := algebraMap L K
  set q := p.map ι
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ι ((derivative p).eval θ) = (derivative q).eval (ι θ) := by
    rw [derivative_map, eval_map, eval₂_at_apply]
  have h_step_hyp_51126 : minpoly ℚ (ι θ) = minpoly ℚ θ := minpoly.algebraMap_eq ι.injective θ
  have h_step_hyp_9248 : IsIntegral ℤ (ι θ) := hθ.map (IsScalarTower.toAlgHom ℤ L K)
  have h_eq_hyp_6070 : ((minpoly ℚ (ι θ)).map (algebraMap ℚ K)).Splits := Normal.splits ‹_› (ι θ)
  have hqdvd : q ∣ (minpoly ℚ (ι θ)).map (algebraMap ℚ K) := by
    rw [h_step_hyp_51126, IsScalarTower.algebraMap_eq ℚ L K, ← Polynomial.map_map]
    exact Polynomial.map_dvd ι hdvd
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := (hp.map ι).ne_zero
  have hsplit : q.Splits :=
    Splits.of_dvd h_eq_hyp_6070 (Polynomial.map_ne_zero (minpoly.ne_zero (h_step_hyp_9248.tower_top (A := ℚ)))) hqdvd
  have hmem : ι θ ∈ q.roots := by
    rw [mem_roots polynomial_rings_eq_lem_1442, IsRoot, eval_map, eval₂_at_apply, witt_subspace_prop_of_mvpoly_poly_lem_138, map_zero]
  have hconj : ∀ a ∈ q.roots, ht a = ht θ := by
    intro a ha
    have ha0 : q.eval a = 0 := (mem_roots polynomial_rings_eq_lem_1442).mp ha
    have h_step_hyp_23690 : aeval a (minpoly ℚ (ι θ)) = 0 := by
      rw [← eval_map_algebraMap]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hqdvd ha0
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (ι θ)) h_step_hyp_23690
    have h_step_hyp_40506 : σ.symm (ι θ) = a := by rw [← hσ, AlgEquiv.symm_apply_apply]
    rw [← witt_subspace_eq_lem_1570 (L := K) θ, ← h_step_hyp_40506]
    simp only [ht]
    rw [log_height_eq_lem_2 σ.symm h_step_hyp_9248]
  rw [← witt_subspace_eq_lem_1570 (L := K), matrix_linear_eq_of_mvpoly_poly_lem_12, hsplit.eval_root_derivative (hp.map ι) hmem]
  refine (artin_galois_le_lem_344 _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ (2 * ht θ + Real.log 2) fun x hx => ?_).trans ?_
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    have ha' := Multiset.mem_of_mem_erase ha
    simp only [Function.comp_apply]
    refine (abelian_heights_le_lem_870 _ _).trans ?_
    rw [hconj a ha', witt_subspace_eq_lem_1570]
    linarith
  · rw [Multiset.card_map, Multiset.card_erase_of_mem hmem, ← hsplit.natDegree_eq_card_roots,
      natDegree_map, nsmul_eq_mul, Nat.pred_eq_sub_one]

private theorem log_height_finrank_eq_lem_2 {K : Type} [Field K] [NumberField K] (x : K) :
    Height.logHeight₁ x = finrank ℚ K * ht x := by
  have h : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

private theorem ideal_norm_ideal_finrank_le_lem_12 {θ : L} (hθ : IsIntegral ℤ θ)
    (hgen : IntermediateField.adjoin F {θ} = ⊤) :
    Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) ≤
      finrank ℚ L * (((finrank F L - 1 : ℕ) : ℝ) * (2 * ht θ + Real.log 2)) := by
  let val_fld_6330 : 𝓞 L := ⟨θ, hθ⟩
  have h_step_hyp_52620 : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have hA : Algebra.adjoin F {algebraMap (𝓞 L) L val_fld_6330} = ⊤ := by
    change Algebra.adjoin F {θ} = ⊤
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_hyp_52620.isAlgebraic, hgen,
      IntermediateField.top_toSubalgebra]
  have hmem := aeval_derivative_mem_differentIdeal (𝓞 F) F L val_fld_6330 hA
  set y₀ := aeval val_fld_6330 (derivative (minpoly (𝓞 F) val_fld_6330))
  have hθ₀ : IsIntegral (𝓞 F) val_fld_6330 := Algebra.IsIntegral.isIntegral val_fld_6330
  have artin_galois_exists_of_submodule_matrix_lem : minpoly F θ = (minpoly (𝓞 F) val_fld_6330).map (algebraMap (𝓞 F) F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions F L hθ₀
  set p := (minpoly F θ).map (algebraMap F L)
  have hy : algebraMap (𝓞 L) L y₀ = (derivative p).eval θ := by
    rw [derivative_map, eval_map_algebraMap, artin_galois_exists_of_submodule_matrix_lem, derivative_map, aeval_map_algebraMap,
      ← aeval_algebraMap_apply]
    rfl
  have hy0 : (derivative p).eval θ ≠ 0 := by
    rw [derivative_map, eval_map_algebraMap]
    exact Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable F θ)
      (minpoly.aeval F θ)
  have hy₀ : y₀ ≠ 0 := by
    intro h
    apply hy0
    rw [← hy, h, map_zero]
  have hN : Algebra.norm ℤ y₀ ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy₀
  have hle : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) ≤ (Algebra.norm ℤ y₀).natAbs := by
    rw [← Ideal.absNorm_span_singleton]
    exact Nat.le_of_dvd (by rw [Ideal.absNorm_span_singleton]; exact Int.natAbs_pos.mpr hN)
      (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem))
  have hD : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero fun h0 => by
      have := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
      rw [h0, zero_mul] at this
      exact discr_ne_zero L (Int.natAbs_eq_zero.mp this)
  have hcast : ((Algebra.norm ℤ y₀).natAbs : ℝ) = |(Algebra.norm ℚ ((derivative p).eval θ) : ℝ)| := by
    rw [← hy, ← Algebra.coe_norm_int, Nat.cast_natAbs, Rat.cast_intCast, Int.cast_abs]
  have IsPolyCoeffNatDegLePred6 : p.natDegree = finrank F L := by
    rw [natDegree_map, ← IntermediateField.adjoin.finrank h_step_hyp_52620, hgen, IntermediateField.finrank_top']
  have hdvd : p ∣ (minpoly ℚ θ).map (algebraMap ℚ L) := by
    rw [IsScalarTower.algebraMap_eq ℚ F L, ← Polynomial.map_map]
    refine Polynomial.map_dvd _ (minpoly.dvd F θ ?_)
    rw [aeval_map_algebraMap, minpoly.aeval]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : p.eval θ = 0 := by rw [eval_map_algebraMap, minpoly.aeval]
  have : IsAlgClosure ℚ (AlgebraicClosure L) :=
    ⟨AlgebraicClosure.isAlgClosed L, Algebra.IsAlgebraic.trans ℚ L (AlgebraicClosure L)⟩
  let K := IntermediateField.normalClosure ℚ L (AlgebraicClosure L)
  have : NumberField K := ⟨⟩
  have h_eq_hyp_7622 := deriv_log_nat_deg_le_lem (K := K) ((minpoly.monic h_step_hyp_52620).map (algebraMap F L)) hθ witt_subspace_prop_of_mvpoly_poly_lem_138 hdvd
  rw [IsPolyCoeffNatDegLePred6] at h_eq_hyp_7622
  calc Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ)
      ≤ Real.log |(Algebra.norm ℚ ((derivative p).eval θ) : ℝ)| := by
        rw [← hcast]
        exact Real.log_le_log (by exact_mod_cast hD) (by exact_mod_cast hle)
    _ ≤ Height.logHeight₁ ((derivative p).eval θ) := log_height_log_abs_le_lem_6 hy0
    _ = finrank ℚ L * ht ((derivative p).eval θ) := log_height_finrank_eq_lem_2 _
    _ ≤ _ := mul_le_mul_of_nonneg_left h_eq_hyp_7622 (Nat.cast_nonneg _)

end Helpers

theorem artin_galois_eq_lem_9402 : DiscrFinrankLogStruct48 := by
  intro F L _ _ _ _ _ ρ hρ
  obtain ⟨q, polynomial_rings_eq_lem_1442, h_step_hyp_56714, h_step_hyp_59610⟩ := NumberField.exists_nat_le_mulHeight₁ ρ
  have hgen : IntermediateField.adjoin F {(q : L) * ρ} = ⊤ := by
    rw [eq_top_iff, ← hρ, IntermediateField.adjoin_simple_le_iff]
    have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr polynomial_rings_eq_lem_1442
    have hmem : (q : L)⁻¹ * ((q : L) * ρ) ∈ IntermediateField.adjoin F {(q : L) * ρ} :=
      mul_mem (inv_mem (IntermediateField.natCast_mem _ q))
        (IntermediateField.mem_adjoin_simple_self F _)
    rwa [← mul_assoc, inv_mul_cancel₀ hq, one_mul] at hmem
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr polynomial_rings_eq_lem_1442
  have h_log_hyp_70 : Real.log q ≤ finrank ℚ L * ht ρ := by
    rw [← log_height_finrank_eq_lem_2, Height.logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (by linarith) h_step_hyp_56714
  have h_step_hyp_20782 : ht ((q : L)) = Real.log q := by
    have := log_abs_le_lem_132 (F := L) (q : ℤ)
    rw [Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
      max_eq_left polynomial_rings_eq_lem_774] at this
    exact this
  have hθ : ht ((q : L) * ρ) ≤ (finrank ℚ L + 1) * ht ρ := by
    have := log_height_le_lem_132 (q : L) ρ
    rw [h_step_hyp_20782] at this
    linarith
  rw [ideal_norm_ideal_discr_eq_lem_4 (F := F)]
  have hE := ideal_norm_ideal_finrank_le_lem_12 h_step_hyp_59610 hgen
  have hN : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    rw [← Module.finrank_mul_finrank ℚ F L, Nat.cast_mul]
  have hm1 : ((finrank F L - 1 : ℕ) : ℝ) ≤ finrank F L := by exact_mod_cast Nat.sub_le _ _
  have hh : 0 ≤ ht ρ := log_height_le_lem_88 ρ
  have h_le_hyp_4692 : 0 ≤ ht ((q : L) * ρ) := log_height_le_lem_88 _
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_log_eq_hyp_10 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ)
  set m : ℝ := ((finrank F L : ℕ) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  rw [hN] at hE hθ
  have hX : 2 * ht ((q : L) * ρ) + Real.log 2 ≤ 2 * (d * m + 1) * ht ρ + 1 := by linarith
  have key : d * m * (((finrank F L - 1 : ℕ) : ℝ) * (2 * ht ((q : L) * ρ) + Real.log 2)) ≤
      2 * d * m ^ 2 * ((d * m + 1) * ht ρ + 1) := by
    calc d * m * (((finrank F L - 1 : ℕ) : ℝ) * (2 * ht ((q : L) * ρ) + Real.log 2))
        ≤ d * m * (m * (2 * (d * m + 1) * ht ρ + 1)) := by gcongr
      _ ≤ 2 * d * m ^ 2 * ((d * m + 1) * ht ρ + 1) := by
        have : 0 ≤ d * m * m * ((d * m + 1) * ht ρ) := by positivity
        nlinarith
  linarith

end Corollaries
