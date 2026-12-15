import Mathlib
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights.P.MatrixLinearNs2826
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev z : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix

theorem proj (U : Submodule ℝ (ι → ℝ))
    (hU : ∀ v ∈ U, v ∈ Submodule.span ℝ {w | w ∈ U ∧ ∃ m : ι → ℤ, w = fun i => (m i : ℝ)}) :
    ∃ q : Matrix ι ι ℤ, (∀ v, z q *ᵥ v ∈ U) ∧ ∀ v ∈ U, z q *ᵥ v = v := by
  let c : (ι → ℤ) →+ (ι → ℝ) := .mk' (fun m i => (m i : ℝ)) fun a b => by ext; simp
  let f : (ι → ℤ) →ₗ[ℤ] ((ι → ℝ) ⧸ U) := (U.mkQ.toAddMonoidHom.comp c).toIntLinearMap
  have hf : ∀ m, f m = 0 ↔ c m ∈ U := fun m => Submodule.Quotient.mk_eq_zero U
  have : Module.IsTorsionFree ℤ ((ι → ℝ) ⧸ U) := .trans_faithfulSMul ℤ ℝ _
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have hq : ∀ m, z (LinearMap.toMatrix' (LinearMap.id - s ∘ₗ f.rangeRestrict)) *ᵥ c m = c (m - s (f.rangeRestrict m)) := fun m => by
    have := LinearMap.toMatrix'_mulVec (LinearMap.id - s ∘ₗ f.rangeRestrict) m
    generalize LinearMap.toMatrix' (LinearMap.id - s ∘ₗ f.rangeRestrict) = q at this
    refine Eq.trans ?_ (congrArg c this)
    ext i
    simp [c, mulVec, dotProduct]
  generalize LinearMap.toMatrix' (LinearMap.id - s ∘ₗ f.rangeRestrict) = q at hq
  refine ⟨q, fun v => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · have : v = ∑ i, v i • c (Pi.single i 1) := by
      ext k
      simp [c, Pi.single_apply]
    rw [this, mulVec_sum]
    refine U.sum_mem fun i _ => ?_
    rw [mulVec_smul, hq]
    refine U.smul_mem _ ((hf _).1 ?_)
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict (Pi.single i 1)))).symm
  · refine LinearMap.eqOn_span' (f := (z q).mulVecLin) (g := .id) ?_ (hU v core_arithmetic_eq_lem_15176)
    rintro _ ⟨m1, m, rfl⟩
    have : f.rangeRestrict m = 0 := Subtype.ext ((hf m).2 m1)
    refine (hq m).trans ?_
    rw [this, map_zero, sub_zero]
    rfl

theorem matrix_linear_eq_zero_lem_1342 {E q j G : Matrix ι ι ℝ} (hG : G = qᵀ * E * q + (1 - q)ᵀ * (1 - q)) (qq : q * q = q) (sk : Eᵀ = -E)
    (pd : (jᵀ * E).PosDef) (st : q * j * q = j * q) :
    G.det ≠ 0 ∧ ∀ (m : ℝ) p, G * p = m • (qᵀ * E) → q * p = p ∧ p * q = m • q ∧ p * j = j * p := by
  have submoduleDef_184 : ∀ (A : Matrix ι ι ℝ) a b, a ⬝ᵥ Aᵀ *ᵥ b = (A *ᵥ a) ⬝ᵥ b := fun A a b => by
    rw [dotProduct_mulVec, vecMul_transpose]
  have qx : q * (1 - q) = 0 := by rw [mul_sub, mul_one, qq, sub_self]
  have tot_deg_exists_of_mvpoly_poly_lem_8 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, qq, sub_self]
  have matrixDef_400 : (1 - q) * (1 - q) = 1 - q := by rw [sub_mul, one_mul, qx, sub_zero]
  have IsSubmoduleCardProdLePred : G * q = qᵀ * E * q := by rw [hG, add_mul, mul_assoc _ q, qq, mul_assoc _ (1 - q) q, tot_deg_exists_of_mvpoly_poly_lem_8, mul_zero, add_zero]
  have linear_recurrence_eq_lem_486 : ∀ v w, G *ᵥ v = qᵀ *ᵥ w → q *ᵥ v = v := fun v w e => by
    have := congrArg (((1 - q) *ᵥ v) ⬝ᵥ ·) e
    simp only [hG, add_mulVec, dotProduct_add, mul_assoc] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec v (1 - q)ᵀ, submoduleDef_184, submoduleDef_184, submoduleDef_184, mulVec_mulVec, mulVec_mulVec v (1 - q), qx, matrixDef_400, zero_mulVec,
      zero_dotProduct, zero_dotProduct, zero_add, dotProduct_self_eq_zero, sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact this.symm
  have d : G.det ≠ 0 := fun d => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 d
    have e1 := linear_recurrence_eq_lem_486 v 0 (e.trans (mulVec_zero _).symm)
    have e2 : q *ᵥ j *ᵥ v = j *ᵥ v := by rw [← e1, mulVec_mulVec, mulVec_mulVec, st, mulVec_mulVec]
    rw [← e1, mulVec_mulVec, IsSubmoduleCardProdLePred, ← mulVec_mulVec, e1, ← mulVec_mulVec] at e
    have := pd.dotProduct_mulVec_pos v0
    rw [star_trivial, ← mulVec_mulVec, submoduleDef_184, ← e2, ← submoduleDef_184, e, dotProduct_zero] at this
    exact this.false
  have u := (isUnit_iff_isUnit_det G).2 d.isUnit
  refine ⟨d, fun m p e => ?_⟩
  have qp : q * p = p := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec]
    exact linear_recurrence_eq_lem_486 _ (m • E *ᵥ v) (by rw [mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, smul_mulVec])
  refine ⟨qp, u.mul_left_cancel (by rw [← mul_assoc, e, mul_smul_comm, IsSubmoduleCardProdLePred, smul_mul_assoc]), u.mul_left_cancel ?_⟩
  have e1 : qᵀ * E * p = m • (qᵀ * E) := by rw [← e, ← qp, ← mul_assoc, ← IsSubmoduleCardProdLePred, mul_assoc]
  have e2 : E * j = -(jᵀ * E) := by
    have := pd.1.eq
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, sk, neg_mul] at this
    rw [← this, neg_neg]
  have matrix_linear_eq_lem_9940 : qᵀ * E * j = -(qᵀ * jᵀ) * (qᵀ * E) := by
    have := congrArg transpose st
    simp only [transpose_mul] at this
    rw [mul_assoc, e2, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, mul_assoc qᵀ jᵀ qᵀ, this]
  have matrix_linear_eq_lem_662 : q * (j * p) = j * p := by rw [← qp, ← mul_assoc, ← mul_assoc, st, mul_assoc]
  rw [← matrix_linear_eq_lem_662, ← mul_assoc G q, IsSubmoduleCardProdLePred, mul_assoc _ q, matrix_linear_eq_lem_662, ← mul_assoc, ← mul_assoc, e, smul_mul_assoc, matrix_linear_eq_lem_9940, mul_assoc _ _ p, e1,
    mul_smul_comm]

variable {j : Matrix ι ι ℝ} {E : Matrix ι ι ℤ} {O : AddSubgroup (Matrix ι ι ℤ)} {N : ℕ}
theorem ideal_exists_of_prime_lem (hO : ∀ a, a ∈ O ↔ z a * j = j * z a) (sk : Eᵀ = -E) (pd : (jᵀ * z E).PosDef)
    (pr : ∀ x, ∃ y ∈ O, ∀ w ∈ O, ((N • x - y) * w).trace = 0) (nd : ∀ y ∈ O, (∀ w ∈ O, (y * w).trace = 0) → y = 0)
    (U : Submodule ℝ (ι → ℝ)) (hU : ∀ v ∈ U, v ∈ Submodule.span ℝ {w | w ∈ U ∧ ∃ m : ι → ℤ, w = fun i => (m i : ℝ)})
    (hj : ∀ v ∈ U, j *ᵥ v ∈ U) : ∃ y ∈ O, (∀ v ∈ U, z y *ᵥ v = 0) ∧ ∀ v, z y *ᵥ v - N • v ∈ U := by
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := proj U hU
  have hasDerivDef_8 : ∀ a : Matrix ι ι ℤ, z aᵀ = (z a)ᵀ := fun _ => rfl
  have inj : Function.Injective (z (ι := ι)) := Matrix.map_injective Int.cast_injective
  obtain ⟨d, H⟩ := matrix_linear_eq_zero_lem_1342 (G := z (qᵀ * E * q + (1 - q)ᵀ * (1 - q))) (q := z q) (E := z E) (j := j)
    (by simp only [map_add, map_mul, hasDerivDef_8, map_sub, map_one])
    (ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, core_arithmetic_exists_lem_182 _ (witt_subspace_eq_lem_336 v)]) (by rw [← hasDerivDef_8, sk, map_neg]) pd
    (ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, core_arithmetic_exists_lem_182 _ (hj _ (witt_subspace_eq_lem_336 v)), mulVec_mulVec])
  generalize qᵀ * E * q + (1 - q)ᵀ * (1 - q) = G at d H
  rw [← RingHom.map_det, eq_intCast] at d
  obtain ⟨a1, a2, a3⟩ := H G.det (z (G.adjugate * (qᵀ * E))) (by
    rw [← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul, map_mul, hasDerivDef_8, Int.cast_smul_eq_zsmul])
  generalize G.adjugate * (qᵀ * E) = p at a1 a2 a3
  generalize G.det = m at d a2
  have qp : q * p = p := inj ((map_mul _ _ _).trans a1)
  have polynomialRingsDef_1072 : (m • 1 - p) * q = 0 := by
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero]
    exact inj (by rw [map_mul, a2, map_zsmul, Int.cast_smul_eq_zsmul])
  have mu : ∀ {a b}, a ∈ O → b ∈ O → a * b ∈ O := fun {a b} ha hb => (hO _).2 (by
    rw [map_mul, mul_assoc, (hO _).1 hb, ← mul_assoc, (hO _).1 ha, mul_assoc])
  have o : 1 ∈ O := (hO _).2 (by rw [map_one, one_mul, mul_one])
  have valDef_28 := (hO _).2 a3
  have h_eq_hyp_3834 := O.sub_mem (O.zsmul_mem o m) valDef_28
  obtain ⟨y, polynomial_rings_eq_lem_7340, hy⟩ := pr (1 - q)
  have e1 : y * p = 0 := nd _ (mu polynomial_rings_eq_lem_7340 valDef_28) fun w h_mem_hyp_434 => by
    have := hy _ (mu valDef_28 h_mem_hyp_434)
    rwa [← mul_assoc, sub_mul _ y, smul_mul_assoc, sub_mul 1, one_mul, qp, sub_self, smul_zero, zero_sub, neg_mul, trace_neg,
      neg_eq_zero] at this
  have e2 : (m • 1 - p) * (N • 1 - y) = 0 := nd _ (mu h_eq_hyp_3834 (O.sub_mem (O.nsmul_mem o N) polynomial_rings_eq_lem_7340)) fun w h_mem_hyp_434 => by
    have := hy _ (mu h_mem_hyp_434 h_eq_hyp_3834)
    rwa [← mul_assoc, trace_mul_cycle, mul_sub _ _ y, mul_smul_comm, mul_sub _ 1, polynomialRingsDef_1072, sub_zero, ← mul_smul_comm, ← mul_sub] at this
  refine ⟨y, polynomial_rings_eq_lem_7340, fun v core_arithmetic_eq_lem_15176 => (smul_eq_zero_iff_right d).1 ?_, fun v => ?_⟩
  · rw [← core_arithmetic_exists_lem_182 v core_arithmetic_eq_lem_15176, ← mulVec_smul, ← smul_mulVec, ← a2, mulVec_mulVec, ← mul_assoc, ← map_mul, e1, map_zero, zero_mul, zero_mulVec]
  · rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero, ← qp, mul_assoc] at e2
    have := witt_subspace_eq_lem_336 (z (p * (N • 1 - y)) *ᵥ v)
    rw [mulVec_mulVec, ← map_mul, ← e2, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_mulVec, U.smul_mem_iff d, map_sub, map_nsmul,
      map_one, sub_mulVec, smul_mulVec, one_mulVec] at this
    exact neg_sub _ (z y *ᵥ v) ▸ U.neg_mem this

theorem matrix_linear_prop_of_submodule_bij_lem {n : Type} (hO : ∀ a, a ∈ O ↔ z a * j = j * z a) (sk : Eᵀ = -E) (pd : (jᵀ * z E).PosDef)
    (pr : ∀ x, ∃ y ∈ O, ∀ w ∈ O, ((N • x - y) * w).trace = 0) (nd : ∀ y ∈ O, (∀ w ∈ O, (y * w).trace = 0) → y = 0)
    (om : (ι → ℝ) →ₗ[ℝ] (n → ℂ)) (bij : Function.Bijective om) (matrixLinearDef_776 : ∀ v, om (j *ᵥ v) = Complex.I • om v)
    (U : Submodule ℂ (n → ℂ)) {T : Set (n → ℂ)} (hT : ∀ w ∈ T, ∃ m : ι → ℤ, (om fun i => m i) = w)
    (hU : ∀ w ∈ U, w ∈ Submodule.span ℝ (U ∩ T : Set _)) : ∃ y ∈ O, ∀ f : (n → ℂ) → n → ℂ,
      (∀ v, om (z y *ᵥ v) = f (om v)) → (∀ w ∈ U, f w = 0) ∧ ∀ w, f w - N • w ∈ U := by
  obtain ⟨y, polynomial_rings_eq_lem_7340, h1, h2⟩ := ideal_exists_of_prime_lem hO sk pd pr nd ((U.restrictScalars ℝ).comap om) (fun v core_arithmetic_eq_lem_15176 => by
    refine (Submodule.apply_mem_span_image_iff_mem_span bij.1).1 (Submodule.span_mono ?_ (hU _ core_arithmetic_eq_lem_15176))
    rintro w ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩
    obtain ⟨m, rfl⟩ := hT w complexAnalyticDef_38
    exact ⟨_, ⟨abelianHeightsDef_260, m, rfl⟩, rfl⟩) fun v core_arithmetic_eq_lem_15176 => show om _ ∈ U from matrixLinearDef_776 v ▸ U.smul_mem _ core_arithmetic_eq_lem_15176
  refine ⟨y, polynomial_rings_eq_lem_7340, fun f hf => ⟨bij.2.forall.2 fun v core_arithmetic_eq_lem_15176 => ?_, bij.2.forall.2 fun v => ?_⟩⟩
  · rw [← hf, h1 v core_arithmetic_eq_lem_15176, map_zero]
  · rw [← hf, ← map_nsmul, ← map_sub]
    exact h2 v

end CanonicalHeights.P.MatrixLinearNs2826
