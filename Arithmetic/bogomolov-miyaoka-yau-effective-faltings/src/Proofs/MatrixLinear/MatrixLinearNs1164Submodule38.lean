import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.WittSubspace.AllDegreesFormInfPlaceSum
import Proofs.WittSubspace.AllDegreesFormInfPlaceIdeal
import Proofs.CoreArithmetic.AllDegreesFormIdealMem160
import Proofs.WittSubspace.WittSubspaceNs1022InfPlaceLe

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2.MatrixLinearNs1164
open NumberField NumberField.mixedEmbedding Module Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs1022
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

def submoduleDef_38 (hR : AbelianHeightsStruct108) (m : ℕ) : Submodule ℤ (𝓞 F) where
  carrier := {x | SumStruct134 m x}
  add_mem' hx hy := ((hR _ m).2.1 _ _ hx hy).1
  zero_mem' := by simpa using (hR (𝓞 F) m).1 0
  smul_mem' c x hx := by
    change SumStruct134 m (c • x)
    rw [zsmul_eq_mul]
    exact ((hR _ m).2.1 _ _ ((hR _ m).1 c) hx).2.2

def matrixLinearDef_26 : 𝓞 F →+ euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp
    ((mixedEmbedding F).toAddMonoidHom.comp (algebraMap (𝓞 F) F).toAddMonoidHom)

theorem matrix_linear_eq_lem_1032 (a : 𝓞 F) :
    matrixLinearDef_26 a = (euclidean.toMixed F).symm (mixedEmbedding F (a : F)) := rfl

private def tensorLiouvilleDef_170 (z : mixedSpace F) : mixedSpace F := (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)

private theorem tensor_liouville_eq_lem_336 (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) = infPlaceSumDef F (tensorLiouvilleDef_170 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [infPlaceSumDef, tensorLiouvilleDef_170, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring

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

private theorem inf_place_norm_prop_lem (m : mixedSpace F) :
    ‖(euclidean.toMixed F).symm m‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, ‖m.1 w‖ ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖m.2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem norm_le_lem_512 (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (tensorLiouvilleDef_170 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  have hz : z = (euclidean.toMixed F).symm (euclidean.toMixed F z) := by simp
  conv_rhs => rw [hz]
  rw [inf_place_norm_prop_lem, inf_place_norm_prop_lem]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [tensorLiouvilleDef_170, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]

private theorem norm_le_of_inf_place_lem_2 (m : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w m ≤ ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (normAtPlace_nonneg w m) (norm_nonneg _) two_ne_zero).1 ?_
  rw [inf_place_norm_prop_lem]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsReal} => ‖m.1 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw⟩)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hw']
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsComplex} => ‖m.2 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw'⟩)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem norm_le_lem_1000 (y m : mixedSpace F) {h : ℝ} (hh : 0 ≤ h)
    (hy : ∀ w, normAtPlace w y ≤ h) :
    ‖(euclidean.toMixed F).symm (y * m)‖ ≤ h * ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, inf_place_norm_prop_lem, inf_place_norm_prop_lem, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [Prod.fst_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isReal w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
  · rw [Prod.snd_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isComplex w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)

theorem finrank_norm_le_lem_12 (a : 𝓞 F) : house (a : F) ≤ ‖matrixLinearDef_26 a‖ :=
  inf_place_log_le_lem fun w => by
    rw [← normAtPlace_apply w (a : F)]
    exact norm_le_of_inf_place_lem_2 _ w

theorem finrank_norm_le_lem_10 (a : 𝓞 F) : ‖matrixLinearDef_26 a‖ ≤ finrank ℚ F * house (a : F) := by
  have h1 : ‖(euclidean.toMixed F).symm (1 : mixedSpace F)‖ ≤ finrank ℚ F := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 ?_
    rw [inf_place_norm_prop_lem]
    simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, norm_one, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc := InfinitePlace.card_add_two_mul_card_eq_rank F
    have hd : 1 ≤ finrank ℚ F := finrank_pos
    have : Fintype.card {w : InfinitePlace F // w.IsReal} + Fintype.card {w : InfinitePlace F // w.IsComplex}
        ≤ finrank ℚ F ^ 2 := by
      unfold InfinitePlace.nrRealPlaces InfinitePlace.nrComplexPlaces at hc
      nlinarith
    exact_mod_cast this
  rw [matrix_linear_eq_lem_1032, mul_comm]
  have h := norm_le_lem_1000 (mixedEmbedding F (a : F)) 1 (house_nonneg _) fun w => by
    rw [normAtPlace_apply]
    exact inf_place_le_lem_24 w _
  rw [mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left h1 (house_nonneg _))

theorem norm_ne_zero_lem_52 {a : 𝓞 F} (ha : a ≠ 0) : 1 ≤ ‖matrixLinearDef_26 a‖ := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  obtain ⟨w, hw⟩ := inf_place_ideal_norm_ideal_le_lem (I := (1 : FractionalIdeal (𝓞 F)⁰ F))
    ((FractionalIdeal.mem_one_iff _).2 ⟨a, rfl⟩) ha'
  rw [FractionalIdeal.absNorm_one] at hw
  have hw1 : 1 ≤ w (a : F) := by
    by_contra h
    push_neg at h
    have : w (a : F) ^ finrank ℚ F < 1 := pow_lt_one₀ (by positivity) h finrank_pos.ne'
    norm_num at hw
    linarith
  rw [matrix_linear_eq_lem_1032]
  exact hw1.trans ((normAtPlace_apply w (a : F)).symm.le.trans (norm_le_of_inf_place_lem_2 _ w))

private theorem matrix_linear_mem_lem_1358 {L : Submodule ℤ (𝓞 F)} {Δ : 𝓞 F} (h_le_hyp_10234 : Δ ≠ 0)
    (hΔ : ∀ t : 𝓞 F, Δ * t ∈ L) : ∃ M : ℕ, 0 < M ∧ ∀ t : 𝓞 F, (M : 𝓞 F) * t ∈ L := by
  refine ⟨Ideal.absNorm (Ideal.span {Δ}), ?_, fun t => ?_⟩
  · exact Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact h_le_hyp_10234)
  · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {Δ}))
    rw [← hs, mul_comm s, mul_assoc]
    exact hΔ _

theorem log_exp_le_of_finrank_lem (hR : AbelianHeightsStruct108) (reduced : WittSubspaceNs172) (m : ℕ) {Δ : 𝓞 F} (h_le_hyp_10234 : Δ ≠ 0)
    (hΔ : ∀ t : 𝓞 F, SumStruct134 m (Δ * t)) :
    ∃ (k : ℕ) (β : Fin k → 𝓞 F), k ≤ finrank ℚ F ∧ (∀ j, SumStruct134 m (β j)) ∧
      (∀ j, house ((β j : 𝓞 F) : F) ≤
        (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp (discrFinrankLogDef_4 F))) ∧
      ∀ y : 𝓞 F, SumStruct134 m y → ∃ c : Fin k → ℤ, y = ∑ j, (c j : 𝓞 F) * β j ∧
        ∀ j, |(c j : ℝ)| ≤ (k : ℝ) ^ (Nat.clog 2 k + 1) *
          Real.exp (Real.log k * (1 + Real.log k / 2)) * (finrank ℚ F * house (y : F)) := by
  set L := submoduleDef_38 (F := F) hR m
  obtain ⟨k, v⟩ := Submodule.basisOfPid (RingOfIntegers.basis F) L
  have hk : k ≤ finrank ℚ F := by
    have h := Submodule.finrank_le L
    rwa [Module.finrank_eq_card_basis v, Fintype.card_fin, RingOfIntegers.rank] at h
  set ψ : 𝓞 F →+ euclidean.mixedSpace F := matrixLinearDef_26 with h_step_hyp_45494
  have h_inj_hyp_228 : Function.Injective ψ := by
    intro a a' h
    rw [h_step_hyp_45494, matrix_linear_eq_lem_1032, matrix_linear_eq_lem_1032] at h
    have h2 := (euclidean.toMixed F).symm.injective h
    exact RingOfIntegers.coe_injective ((mixedEmbedding_injective F) h2)
  set b : Fin k → euclidean.mixedSpace F := fun i => ψ (v i : 𝓞 F) with h_step_hyp_54758
  have hmem : ∀ z, z ∈ Submodule.span ℤ (Set.range b) ↔ ∃ p : L, ψ p = z := by
    intro z
    have h : (Set.range b) = (ψ.comp L.subtype.toAddMonoidHom).toIntLinearMap '' Set.range v := by
      rw [← Set.range_comp]
      rfl
    rw [h, ← Submodule.map_span, v.span_eq, Submodule.map_top, LinearMap.mem_range]
    rfl
  set mvpoly_poly_le_lem_86 : Fin k → mixedSpace F := fun i => mixedEmbedding F ((v i : 𝓞 F) : F) with h_step_hyp_58828
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range mvpoly_poly_le_lem_86) := by
    obtain ⟨M, hM, hML⟩ := matrix_linear_mem_lem_1358 h_le_hyp_10234 (L := L) hΔ
    have IsConvexMeasureExistsPred82 : ∀ p : L, mixedEmbedding F ((p : 𝓞 F) : F) ∈ Submodule.span ℝ (Set.range mvpoly_poly_le_lem_86) := by
      intro p
      let Φ : L →+ mixedSpace F := (mixedEmbedding F).toAddMonoidHom.comp
        ((algebraMap (𝓞 F) F).toAddMonoidHom.comp L.subtype.toAddMonoidHom)
      have hΦ : Φ p = ∑ i, v.repr p i • Φ (v i) := by
        conv_lhs => rw [← v.sum_repr p]
        rw [map_sum]
        simp only [map_zsmul]
      have hp : mixedEmbedding F ((p : 𝓞 F) : F) = ∑ i, (v.repr p i : ℝ) • mvpoly_poly_le_lem_86 i := by
        change Φ p = _
        rw [hΦ]
        exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
      rw [hp]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← (latticeBasis F).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj := IsConvexMeasureExistsPred82 ⟨(M : 𝓞 F) * RingOfIntegers.basis F j, hML _⟩
    have he : mixedEmbedding F (((M : 𝓞 F) * RingOfIntegers.basis F j : 𝓞 F) : F) =
        (M : ℝ) • latticeBasis F j := by
      rw [latticeBasis_apply, integralBasis_apply, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      simp
    simp only at hj
    rw [he] at hj
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have := Submodule.smul_mem _ (M : ℝ)⁻¹ hj
    rwa [smul_smul, inv_mul_cancel₀ hM', one_smul] at this
  have abs_exists_lem_270 : finrank ℚ F ≤ k := by
    have h1 := finrank_range_le_card (R := ℝ) mvpoly_poly_le_lem_86
    rw [Fintype.card_fin] at h1
    unfold Set.finrank at h1
    have h2 : finrank ℝ (⊤ : Submodule ℝ (mixedSpace F)) ≤ finrank ℝ (Submodule.span ℝ (Set.range mvpoly_poly_le_lem_86)) :=
      Submodule.finrank_mono htop
    rw [finrank_top, mixedEmbedding.finrank] at h2
    omega
  have artin_galois_exists_lem_376 : LinearIndependent ℝ mvpoly_poly_le_lem_86 :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop
      (by rw [Fintype.card_fin, mixedEmbedding.finrank]; omega)
  have hb : LinearIndependent ℝ b :=
    artin_galois_exists_lem_376.map' (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap
      (LinearMap.ker_eq_bot.mpr (euclidean.toMixed F).symm.injective)
  have h_step_hyp_7594 : ∀ z ∈ Submodule.span ℤ (Set.range b), z ≠ 0 → 1 ≤ 1 * ‖z‖ := by
    intro z hz h_step_hyp_21172
    obtain ⟨p, rfl⟩ := (hmem z).1 hz
    rw [one_mul]
    refine norm_ne_zero_lem_52 fun h => h_step_hyp_21172 ?_
    rw [h, map_zero]
  set ρ' := house (Δ : F) * Real.exp (discrFinrankLogDef_4 F) with h_le_hyp_10960
  have h_sum_hyp_218 : ∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      IsSubmoduleExistsPred112 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖ := by
    intro y _ hy0 hy
    set p := tensorLiouvilleDef_170 (euclidean.toMixed F y)
    obtain ⟨α, hα, h_step_hyp_4492⟩ := ideal_exists_lem_100 (mixedEmbedding F (Δ : F) * p) fun t => by
      obtain ⟨q, hq⟩ := hy (ψ (Δ * t)) ((hmem _).2 ⟨⟨Δ * t, hΔ t⟩, rfl⟩)
      refine ⟨q, ?_⟩
      rw [← hq, h_step_hyp_45494, matrix_linear_eq_lem_1032, tensor_liouville_eq_lem_336, ← tensor_liouville_eq_lem_442]
      push_cast
      rw [map_mul]
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [map_zero] at h_step_hyp_4492
      have h_eq_hyp_674 : (Δ : F) ≠ 0 := by exact_mod_cast h_le_hyp_10234
      have hp0 : p = 0 := by
        have h1 : mixedEmbedding F ((Δ : F)⁻¹) * (mixedEmbedding F (Δ : F) * p) = p := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h_eq_hyp_674, map_one, one_mul]
        rw [← h1, ← h_step_hyp_4492, mul_zero]
      apply hy0
      have h2 : tensorLiouvilleDef_170 (euclidean.toMixed F y) = tensorLiouvilleDef_170 (euclidean.toMixed F 0) := by
        rw [map_zero]
        exact hp0.trans (by simp [tensorLiouvilleDef_170]; rfl)
      exact (euclidean.toMixed F).injective (inj_eq_lem_286 h2)
    have core_arithmetic_prop_lem_2620 : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) α := by
      intro i
      obtain ⟨q, hq⟩ := (FractionalIdeal.mem_dual one_ne_zero).1 hα (i : F)
        ((FractionalIdeal.mem_one_iff _).2 ⟨i, rfl⟩)
      exact ⟨q, by simpa [Algebra.traceForm_apply] using hq.symm⟩
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := finrank_lt_lem_58 F α core_arithmetic_prop_lem_2620 hα0
    have mvpoly_poly_ideal_exists_lem_42 : house α ≤ house (Δ : F) * ‖y‖ := by
      refine inf_place_log_le_lem fun w => ?_
      rw [← normAtPlace_apply w α, h_step_hyp_4492]
      refine (norm_le_of_inf_place_lem_2 _ w).trans ?_
      refine (norm_le_lem_1000 _ p (house_nonneg (Δ : F)) fun w' => ?_).trans ?_
      · rw [normAtPlace_apply]
        exact inf_place_le_lem_24 w' _
      · exact mul_le_mul_of_nonneg_left (norm_le_lem_512 y) (house_nonneg (Δ : F))
    have he : Real.exp (discrFinrankLogDef_4 F) * Real.exp (-discrFinrankLogDef_4 F) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 : ℝ) = Real.exp (discrFinrankLogDef_4 F) * Real.exp (-discrFinrankLogDef_4 F) := he.symm
      _ ≤ Real.exp (discrFinrankLogDef_4 F) * (house (Δ : F) * ‖y‖) :=
          mul_le_mul_of_nonneg_left (polynomial_rings_le_of_mvpoly_poly_lem_152.trans mvpoly_poly_ideal_exists_lem_42) (Real.exp_pos _).le
      _ = ρ' * ‖y‖ := by rw [h_le_hyp_10960]; ring
  obtain ⟨b', h_eq_hyp_4730, hlen, h_step_hyp_46074⟩ := reduced (euclidean.mixedSpace F) k b 1 ρ' hb h_step_hyp_7594 h_sum_hyp_218
  have h_exists_hyp_68 : ∀ j, ∃ p : L, ψ p = b' j := fun j =>
    (hmem _).1 (h_eq_hyp_4730 ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose β hβ using h_exists_hyp_68
  refine ⟨k, fun j => (β j : 𝓞 F), hk, fun j => (β j).2, fun j => ?_, fun y hy => ?_⟩
  · exact (finrank_norm_le_lem_12 _).trans ((hβ j).symm ▸ hlen j)
  · have hyL : ψ y ∈ Submodule.span ℤ (Set.range b') := h_eq_hyp_4730 ▸ (hmem _).2 ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1 hyL
    refine ⟨c, h_inj_hyp_228 ?_, fun j => ?_⟩
    · rw [← hc, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← zsmul_eq_mul, map_zsmul, hβ j]
    · have h := h_step_hyp_46074 (fun j => (c j : ℝ)) j
      have hs : ∑ j, (c j : ℝ) • b' j = ψ y := by
        rw [← hc]
        exact Finset.sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℝ _ _
      rw [hs, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (finrank_norm_le_lem_10 y) (by positivity))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2.MatrixLinearNs1164
