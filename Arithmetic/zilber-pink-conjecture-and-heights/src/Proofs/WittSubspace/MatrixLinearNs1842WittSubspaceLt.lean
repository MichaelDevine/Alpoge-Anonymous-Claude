import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGalois2656
import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680
import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open NumberField Height

section
variable {K L κ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype κ]
omit [NumberField K] in
lemma witt_subspace_lt_of_matrix_det_lem (v : AbsoluteValue K ℝ) {x : κ → K} (h : x ≠ 0) : 0 < ⨆ i, v (x i) :=
  let ⟨j, hj⟩ := Function.ne_iff.1 h
  (v.pos hj).trans_le (Finite.le_ciSup (fun i => v (x i)) j)
lemma inf_place_fin_place_finite_of_log_height_sum_lem {x : κ → K} (h : x ≠ 0) : logHeight x =
    ∑ v : InfinitePlace K, v.mult * Real.log (⨆ i, v (x i)) + Real.log (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) := by
  have p := (mulHeight_pos x).ne'
  rw [logHeight_eq_log_mulHeight]
  rw [NumberField.mulHeight_eq h] at p ⊢
  rw [Real.log_mul (left_ne_zero_of_mul p) (right_ne_zero_of_mul p), Real.log_prod fun v _ => pow_ne_zero _ (witt_subspace_lt_of_matrix_det_lem v.1 h).ne']
  simp only [Real.log_pow]
lemma polynomial_rings_le_of_abs_lem_10 {x : κ → 𝓞 K} (h : x ≠ 0) : logHeight (fun i => (x i : K)) =
    ∑ φ : K →+* ℂ, Real.log (⨆ i, ‖φ (x i)‖) - Real.log (Ideal.absNorm (Ideal.span (Set.range x))) := by
  classical
  rw [inf_place_fin_place_finite_of_log_height_sum_lem (x := fun i => (x i : K)) fun c => h (funext fun i => Subtype.ext (congrFun c i)),
    eq_inv_of_mul_eq_one_right (absNorm_mul_finprod_finitePlace_eq_one h), Real.log_inv, ← sub_eq_add_neg,
    ← Finset.sum_fiberwise Finset.univ fun φ : K →+* ℂ => InfinitePlace.mk φ]
  refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (⨆ i, v (x i))) fun φ hφ => by
    simp only [← (Finset.mem_filter.1 hφ).2, InfinitePlace.apply], Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
lemma sum_eq_lem_1180 [Algebra K L] (G : (K →+* ℂ) → ℝ) :
    ∑ ψ : L →+* ℂ, G (ψ.comp (algebraMap K L)) = Module.finrank K L * ∑ φ, G φ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ fun ψ : L →+* ℂ => ψ.comp (algebraMap K L), Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G φ) fun ψ h => by rw [(Finset.mem_filter.1 h).2], Finset.sum_const, nsmul_eq_mul]
  letI := φ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Fintype.card_subtype]
  exact congrArg (fun n : ℕ => (n : ℝ) * G φ) (Fintype.card_congr ⟨fun ψ => ⟨ψ.1, fun a => DFunLike.congr_fun ψ.2 a⟩,
    fun ψ => ⟨ψ.toRingHom, RingHom.ext ψ.commutes⟩, fun _ => rfl, fun _ => rfl⟩)
lemma log_height_finrank_eq_lem_60 (f : K →+* L) {x : κ → K} (h : x ≠ 0) :
    logHeight (fun i => f (x i)) * Module.finrank ℚ K = logHeight x * Module.finrank ℚ L := by
  letI := f.toAlgebra
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y hy using hb
  have matrix_linear_eq_lem_4104 : ((b : 𝓞 K) : K) ≠ 0 := fun c => nonZeroDivisors.coe_ne_zero b (Subtype.ext c)
  have e : ((b : 𝓞 K) : K) • x = fun i => (y i : K) := funext fun i => (hy i).symm
  have e' : f (b : 𝓞 K) • (fun i => f (x i)) = fun i => ((algebraMap (𝓞 K) (𝓞 L) (y i) : 𝓞 L) : L) :=
    funext fun i => (map_mul f _ _).symm.trans (congrArg f (congrFun e i))
  have sumDef_200 : y ≠ 0 := fun c => smul_ne_zero matrix_linear_eq_lem_4104 h (by rw [e, c]; rfl)
  have core_arithmetic_exists_lem_504 : (fun i => algebraMap (𝓞 K) (𝓞 L) (y i)) ≠ 0 := fun c => sumDef_200 (funext fun i =>
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L) ((congrFun c i).trans (map_zero _).symm))
  have n := ArtinGaloisNs88.ideal_norm_ideal_finrank_eq_lem_2 K L (Ideal.span (Set.range y))
  rw [Ideal.map_span, ← Set.range_comp] at n
  have s := sum_eq_lem_1180 (L := L) fun φ : K →+* ℂ => Real.log (⨆ i, ‖φ (y i)‖)
  rw [← logHeight_smul_eq_logHeight x matrix_linear_eq_lem_4104, ← logHeight_smul_eq_logHeight _ ((map_ne_zero f).2 matrix_linear_eq_lem_4104), e, e', polynomial_rings_le_of_abs_lem_10 sumDef_200, polynomial_rings_le_of_abs_lem_10 core_arithmetic_exists_lem_504,
    sub_mul, sub_mul]
  refine congrArg₂ _ ((congrArg (· * _) s).trans ?_) n
  rw [← Module.finrank_mul_finrank ℚ K L]; push_cast; ring
end

section
variable {κ : Type} [Fintype κ] {v : κ → ℂ}
lemma log_height_finrank_ne_zero_lem_4 (K : Type) [Field K] [NumberField K] : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
lemma log_height_finrank_eq_lem_30 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L) {x : κ → K} (h : x ≠ 0) {t : ℝ}
    (e : logHeight x = t * Module.finrank ℚ K) : logHeight (fun i => f (x i)) = t * Module.finrank ℚ L :=
  mul_right_cancel₀ (log_height_finrank_ne_zero_lem_4 K).ne' (by rw [log_height_finrank_eq_lem_60 f h, e]; ring)
lemma WittSubspaceNs680.matrix_linear_eq_of_mvpoly_poly_lem_8 {t t' : ℝ} (h : WittSubspaceNs680 v t) (h' : WittSubspaceNs680 v t') : t' = t := by
  obtain ⟨K, _, x, s, s0, x0, e, h⟩ := h
  obtain ⟨K', _, x', s', h_step_hyp_57694, h_eq_hyp_3304, e', h'⟩ := h'
  have : NumberField (K ⊔ K' : AlgClosureLoc10) := NumberField.of_module_finite ℚ _
  let f := (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ K')).toRingHom
  let f' := (IntermediateField.inclusion (le_sup_right : K' ≤ K ⊔ K')).toRingHom
  obtain ⟨j, hj⟩ := Function.ne_iff.1 x0
  have xj : (x j : ℂ) ≠ 0 := fun c => hj (Subtype.ext c)
  have hj' : x' j ≠ 0 := fun c => mul_ne_zero s0 xj (by rw [← e, e', c]; simp)
  have : f' (x' j) • (fun i => f (x i)) = f (x j) • fun i => f' (x' i) := funext fun i => Subtype.ext (by
    show (x' j : ℂ) * x i = x j * x' i
    refine mul_left_cancel₀ (mul_ne_zero s0 h_step_hyp_57694) ?_
    linear_combination (s' * x' i) * (e j - e' j) - (s' * x' j) * (e i - e' i))
  have := congrArg logHeight this
  rw [logHeight_smul_eq_logHeight _ ((map_ne_zero f').2 hj'), logHeight_smul_eq_logHeight _ ((map_ne_zero f).2 hj),
    log_height_finrank_eq_lem_30 f x0 h, log_height_finrank_eq_lem_30 f' h_eq_hyp_3304 h'] at this
  exact (mul_right_cancel₀ (log_height_finrank_ne_zero_lem_4 _).ne' this).symm
lemma WittSubspaceNs680.eq {t : ℝ} (h : WittSubspaceNs680 v t) : absDef_560 v = t := by
  rw [absDef_560, show {t | WittSubspaceNs680 v t} = {t} from Set.ext fun _ => ⟨h.matrix_linear_eq_of_mvpoly_poly_lem_8, fun e => e ▸ h⟩, csInf_singleton]
lemma WittSubspaceNs680.map {t : ℝ} (h : WittSubspaceNs680 v t) (σ : ℂ ≃+* ℂ) : WittSubspaceNs680 (fun i => σ (v i)) t := by
  obtain ⟨K, _, x, s, s0, x0, e, h⟩ := h
  let f := K.equivMap (σ : ℂ →+* ℂ).toRatAlgHom
  have := f.toLinearEquiv.finiteDimensional
  have : NumberField (K.map (σ : ℂ →+* ℂ).toRatAlgHom) := NumberField.of_module_finite ℚ _
  exact ⟨_, this, fun i => f (x i), σ s, (map_ne_zero σ).2 s0, fun c => x0 (funext fun i => f.injective
    ((congrFun c i).trans (map_zero f).symm)), fun i => (congrArg σ (e i)).trans (map_mul σ _ _), log_height_finrank_eq_lem_30 f.toRingEquiv.toRingHom x0 h⟩
lemma surj_iff_of_mvpoly_poly_lem {K : AlgClosureLoc10} [NumberField K] {x : κ → K} {s : ℂ} (h : v ≠ 0) (e : ∀ i, v i = s * x i) :
    WittSubspaceNs680 v (logHeight x / Module.finrank ℚ K) :=
  ⟨K, inferInstance, x, s, fun c => h (funext fun i => by simp [e, c]), fun c => h (funext fun i => by simp [e, c]), e,
    (div_mul_cancel₀ _ (log_height_finrank_ne_zero_lem_4 K).ne').symm⟩
end

theorem tensorLiouvilleDef_12 (hg : MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct) : CardStruct := by
  classical
  refine ⟨fun κ _ v => ⟨fun t h => ⟨h.eq, ?_⟩, ⟨?_, fun ⟨v0, h⟩ => ?_⟩, fun σ => ?_, fun k _ y v0 hy => ?_⟩,
    fun K _ ι _ κ _ x a c x0 h1 h2 => ?_⟩
  · obtain ⟨K, _, x, -, -, -, -, h⟩ := h
    exact nonneg_of_mul_nonneg_left (h ▸ logHeight_nonneg x) (log_height_finrank_ne_zero_lem_4 K)
  · rintro ⟨t, K, _, x, s, s0, x0, e, -⟩
    refine ⟨fun c => x0 (funext fun i => Subtype.ext ((mul_eq_zero.1 ((e i).symm.trans (congrFun c i))).resolve_left s0)),
      fun i j => ?_⟩
    rw [e, e, mul_div_mul_left _ _ s0]
    exact MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 K (div_mem (x i).2 (x j).2)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
    have : NumberField (⊥ : AlgClosureLoc10) := NumberField.of_module_finite ℚ _
    have := artin_galois_prop_lem_2656 ⊥ fun i => h i j
    exact ⟨_, surj_iff_of_mvpoly_poly_lem (x := fun i => ⟨_, artin_galois_le_lem_1782 ⊥ (fun i => v i / v j) i⟩) v0 fun i => (mul_div_cancel₀ _ hj).symm⟩
  · exact congrArg sInf (Set.ext fun t => ⟨fun h => by simpa using WittSubspaceNs680.map h σ.symm, fun h => WittSubspaceNs680.map h σ⟩)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
    have hj : v j ≠ 0 := hj
    obtain ⟨-, g1, g2⟩ := hg k k κ fun i => y (i, j)
    rw [(surj_iff_of_mvpoly_poly_lem (x := fun i => y (i, j)) (s := v j) v0 fun i => by rw [hy, IsMvpolyPolyCoeffNeZeroPred, mul_div_cancel₀ _ hj]).eq, ht, ← mul_div_assoc]
    refine ⟨div_le_div_of_nonneg_right (((logHeight_comp_le some _).trans g2).trans ?_) (log_height_finrank_ne_zero_lem_4 k).le,
      div_le_div_of_nonneg_right ?_ (log_height_finrank_ne_zero_lem_4 k).le⟩
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => logHeight₁ (y (i, j)))
        (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ j)
    · refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => le_of_eq_of_le (congrArg _ (Subtype.ext ?_)) (g1 p.1 p.2)).trans_eq ?_
      · show (y p : ℂ) = y (p.1, j) / y (p.2, j)
        rw [hy, hy, hy]; exact (div_div_div_cancel_right₀ hj _ _).symm
      · rw [Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  have fin : ∀ z : K, {w : FinitePlace K | z ≠ 0 ∧ w z ≠ 1}.Finite := fun z => by
    by_cases h : z = 0
    · simp [h]
    have : (Function.mulSupport fun w : FinitePlace K => w z).Finite := by
      first | exact FinitePlace.hasFiniteMulSupport h | exact FinitePlace.mulSupport_finite h
    exact this.subset fun _ a => a.2
  let S := (Set.finite_iUnion fun i => Set.finite_iUnion fun j => fin (x i j)).toFinset
  have e : ∀ i, absDef_560 (fun j => (x i j : ℂ)) = (∑ v : InfinitePlace K, v.mult * Real.log (⨆ j, v.1 (x i j)) +
      ∑ v ∈ S, Real.log (⨆ j, v.1 (x i j))) / Module.finrank ℚ K := fun i => by
    rw [(surj_iff_of_mvpoly_poly_lem (x := x i) (s := 1) (fun c => x0 i (funext fun j => Subtype.ext (congrFun c j))) fun _ => (one_mul _).symm).eq,
      inf_place_fin_place_finite_of_log_height_sum_lem (x0 i), finprod_eq_prod_of_mulSupport_subset (s := S), Real.log_prod fun v _ => (witt_subspace_lt_of_matrix_det_lem v.1 (x0 i)).ne']
    · rfl
    intro w hw
    obtain ⟨j₀, -⟩ := Function.ne_iff.1 (x0 i)
    have : Nonempty (κ i) := ⟨j₀⟩
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => w (x i j))
    have p : 0 < w (x i j) := (witt_subspace_lt_of_matrix_det_lem w.1 (x0 i)).trans_eq hj.symm
    exact (Set.Finite.mem_toFinset _).2 (Set.mem_iUnion₂.2 ⟨i, j, w.1.pos_iff.1 p, fun c => hw (hj.symm.trans c)⟩)
  simp only [e, ← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [div_le_iff₀ (log_height_finrank_ne_zero_lem_4 K), Finset.sum_comm, Finset.sum_comm (t := S), ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum]
  refine add_le_of_le_of_nonpos (Finset.sum_le_sum fun v _ => ?_) (Finset.sum_nonpos fun v _ => h2 v.1 (FinitePlace.add_le v))
  simp only [mul_left_comm _ (v.mult : ℝ), ← Finset.mul_sum]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (h1 v.1) (Nat.cast_nonneg _)
end OptimalSubvarieties.MatrixLinearNs1842
