import Proofs.SchemesCurves.SchemesCurvesNs588Measurable2
import Proofs.SchemesCurves.SchemesCurvesNs588MvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs588
open Matrix Filter PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}

theorem coeffSumDef_2 : IsMatrixEventuallyPred2 := fun p _ _ _ _ _ _ _ _ _ V _ hp pa P polynomial_rings_eq_lem_934 artin_galois_mem_lem_526 _ measurableDef_2 n d u =>
  have := pa.2
  deriv_norm_le_lem_2 hp pa.1 P (fun c => polynomial_rings_eq_lem_934.ne (by simpa using (V.valuation_eq_one_iff _).1 c)) artin_galois_mem_lem_526 measurableDef_2 n d u
theorem matrix_det_eq_of_inj_lem (G : ArtinGaloisNs636 H μ S) (i : Function.Injective η) {g : CoreArithmeticNs1920 n R} (a : IsArtinGaloisNeZeroPred6 H Λ (g.map η)) : IsArtinGaloisNeZeroPred6 H Λ g := by
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (.of_mul_eq_one g.det (i ?_)), fun x => Matrix.map_injective i ?_⟩,
    fun r c e => a.2 r c ((map_ne_zero_iff _ i).2 e)⟩
  · have := congrArg (fun M => (M * g.map η).det) (matrix_linear_eq_lem_11010 a)
    simp only [nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 a), det_mul, det_transpose] at this
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply]
    exact G.k.mul_left_cancel (by linear_combination this)
  · simpa only [Matrix.map_mul, ← matrix_sum_eq_lem_132, ← linear_recurrence_eq_lem_50] using a.1.2 (η ∘ x)
theorem core_arithmetic_prop_of_inj_lem_38 (G : ArtinGaloisNs636 H μ S) (r : IsRegular (p : S)) (sat : ∀ z, (p : S) ∣ η z → (p : R) ∣ z) (i : Function.Injective η)
    {M : CoreArithmeticNs1920 n R} (a : coreArithmeticDef_382 p H μ Λ (M.map η)) : coreArithmeticDef_382 p H μ Λ M := by
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := a
  choose g hg using fun i j => abs_dvd_lem r sat _ (M i j) ⟨k i j, (congrFun₂ linear_recurrence_eq_lem_500 i j).trans (diagonal_mul _ k i j)⟩
  have e : M = coeffDef_30 p H μ R * of g := Matrix.ext fun i j => by rw [coeffDef_30, diagonal_mul]; exact hg i j
  rw [e, Matrix.map_mul, linear_recurrence_eq_lem_474] at linear_recurrence_eq_lem_500
  exact ⟨_, matrix_det_eq_of_inj_lem G i (matrix_eq_lem_2368 r linear_recurrence_eq_lem_500 ▸ linear_recurrence_eq_lem_486), e⟩
theorem schemes_curves_eq_lem_1782 : IsMatrixExistsPred210 := fun _ _ H s => by
  obtain ⟨c, c0, g⟩ := IsMatrixLinearPropPred s
  obtain ⟨c', -, g'⟩ := matrix_norm_sum_eq_lem _ _ H s
  refine ⟨c + c', by omega, fun Λ p μ hp l w m R S _ _ a b η o sumDef_80 r h IsNormAbsLtPred lc e => ?_⟩
  have o' := matrix_linear_eq_lem_3778 IsNormAbsLtPred
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨core_arithmetic_ne_zero_lem_70, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := ideal_ne_lem_2 hp p2 o.pad.1
  have T' := ideal_ne_lem_2 hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, norm_sum_eq_lem_28⟩ := schemes_curves_eq_lem_2856 p m R a.t hp r
  obtain ⟨r', inj, -⟩ := norm_sum_eq_lem_28 S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.log_card_sum_le_lem pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (matrix_sum_eq_lem_132 η _)
  have hj : ∀ u, o'.combinatoricsGraphDef_36.mvpoly_poly_ideal_eq_zero_lem_10 u = (o.combinatoricsGraphDef_36.mvpoly_poly_ideal_eq_zero_lem_10 u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [ArtinGaloisNs2926.mvpoly_poly_ideal_eq_zero_lem_10, ArtinGaloisNs2926.mvpoly_poly_ideal_eq_zero_lem_10, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := IsNormAbsLtPred.wn
  have matrix_linear_exists_lem_470 : ∀ E, 0 < E → ∀ j, o.combinatoricsGraphDef_36.ArtinGaloisNs2372 p j (8 * E + j / E) := fun E PolynomialRingsNs1206 j I y u v =>
    (sum_mem_of_ideal_lem_10 T' o'.combinatoricsGraphDef_36 o'.measurableDef_2 o'.dt (fun f => Ideal.mem_span_singleton.1 (IsNormAbsLtPred.pad.2 f)) (fun i => o'.log_card_sum_le_lem pS (b.d i))
      (fun i => (IsNormAbsLtPred.flat i).trans (congrArg (· * b.G) (ideal_sum_le_lem_4 _))) (G' := k⁻¹ * coeffDef_30 p H (-μ) S) (by
        have := G.mvpoly_poly_eq_lem_14.matrix_linear_eq_lem_506 (p := p)
        rw [neg_neg] at this
        rw [linear_recurrence_eq_lem_500, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E PolynomialRingsNs1206 j I y u v).elim fun Q q => finrank_exists_of_card_abs_lem hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E PolynomialRingsNs1206 => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ mvpoly_poly_le_of_submodule_lem => ?_⟩
  · choose Q q using matrix_linear_exists_lem_470 E PolynomialRingsNs1206 _ I rfl
    exact ⟨of Q, o.exp_norm_sum_eq_lem _ ▸ Matrix.ext q⟩
  obtain ⟨φ', h_step_hyp_60564, cm⟩ := artin_galois_eq_lem_24 hp r' o.measurableDef_2 r'.measurableDef_2 mvpoly_poly_le_of_submodule_lem
  have val_le_lem_230 : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', h_step_hyp_35278, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b IsNormAbsLtPred S φ' (.id S) o'.pad h_step_hyp_60564
  obtain ⟨wn, fl, -⟩ := f2 G' h_step_hyp_35278
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [IsSumEqPred30, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← val_le_lem_230, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.matrix_linear_eq_zero_of_norm_lem_2 k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have core_arithmetic_eq_lem_3926 : ∀ y, WittSubspaceNs1056 η y → CoreArithmeticNs2670 p η y := fun y ⟨_, q0, q⟩ =>
    artin_galois_prop_of_inj_lem_44 P o'.pad.1 lc.2.2.1 inj schemes_curves_exists_of_ideal_lem_36.1 (lc.matrix_linear_ne_zero_of_matrix_lem_2 P) lc.2.1 lc.2.2.2 q0 q
  have pd := core_arithmetic_eq_of_prime_lem_26 hp p2 o'.pad
  obtain ⟨-, _, f, matrix_det_deriv_eq_lem_18, scheme_eq_lem_284⟩ := id r
  obtain ⟨_, _, -, al⟩ := mvpoly_poly_ideal_ne_zero_lem_14 matrix_det_deriv_eq_lem_18 scheme_eq_lem_284
  have matrix_linear_mem_lem_2394 : ∀ i j, CoreArithmeticNs2670 p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := h_step_hyp_35278
    obtain ⟨v, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := o.artin_galois_eq_lem_4406 hp pd (x := η.comp φ) (x' := b.φ.comp η) (ideal_le_lem_62 IsNormAbsLtPred.pad.2 mvpoly_poly_le_of_submodule_lem)
    simp only [RingHom.comp_apply, (e _).1] at mvpoly_poly_eq_lem_1986
    rw [((o'.sum_eq_lem_20 hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [mvpoly_poly_eq_lem_1986, ← (e i).1, val_le_lem_230]; ring).2 _).1 y, ← (tensor_liouville_le_lem_2 o.combinatoricsGraphDef_36 o'.combinatoricsGraphDef_36 o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from polynomial_rings_eq_lem_4406.symm]
    exact schemes_curves_prop_of_matrix_prime_lem hp p2 P (IsPolynomialRingsExistsPred10 hp pd) rfl (fun _ _ => ideal_prime_iff_lem.1) o.combinatoricsGraphDef_36 φ (fun i => CoreArithmeticNs2670.core_arithmetic_eq_lem_300 P o'.pad.1 lc.2.2.1 (mvpoly_poly_eq_lem_1986 i ▸ core_arithmetic_eq_lem_3926 _ (a1 i)))
      fun i j => core_arithmetic_eq_lem_3926 _ (a2 i j)
  choose G₀ hG using matrix_exists_lem_184 hp o'.pad.1 lc.2.2.1 P TensorLiouvilleNs16.T.core_arithmetic_eq_lem_1284 al (lc.matrix_linear_ne_zero_of_matrix_lem_2 P) lc.2.1 lc.2.2.2 matrix_linear_mem_lem_2394 (artin_galois_exists_of_poly_lem T T' o.combinatoricsGraphDef_36 o'.combinatoricsGraphDef_36 o.measurableDef_2 r'.measurableDef_2 o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (mvpoly_poly_le_of_submodule_lem f)) (fun i => o.log_card_sum_le_lem (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (ideal_sum_le_lem_4 _))) matrix_linear_exists_lem_470)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, mvpoly_poly_le_of_submodule_lem⟩, o.measurableDef_2, o.dt, o.sub, o.polynomial_rings_eq_of_inj_lem_26, sumDef_80, fun i => Matrix.map_injective inj ?_,
    core_arithmetic_prop_of_inj_lem_38 G o'.pad.1 lc.2.2.1 inj wn⟩, h_step_hyp_60564, cm, h_step_hyp_35278⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← matrix_sum_eq_lem_132]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]

end PureShimura.SchemesCurvesNs588
