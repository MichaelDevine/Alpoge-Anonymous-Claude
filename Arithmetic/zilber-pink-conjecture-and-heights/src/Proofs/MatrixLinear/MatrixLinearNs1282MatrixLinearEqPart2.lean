import Proofs.WittSubspace.MatrixLinearNs1282DiscrFinrankMatrix
import Proofs.MatrixLinear.MatrixLinearNs1048MatrixEq1014

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix Module PureShimura.L PureShimura.Top.U NumberField PureShimura.E.MatrixLinearNs1048

theorem matrix_linear_eq_zero_lem_1312 : DiscrFinrankMatrixStruct := by
  intro F _ _ _ D₀ ε s c id ε0 e2
  replace c := mvpoly_poly_eq_lem_914.2 c
  obtain ⟨m, P, hm, h⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem c id
  obtain ⟨L', l⟩ := h.sum_eq_lem_6
  obtain ⟨ω, hω⟩ := h.artinGaloisDef_26
  obtain ⟨ι, hι⟩ := h.matrix_eq_lem_218 (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ matrix_linear_nonempty_lem_12 D₀.L) => h.IsConvexMeasureExistsPred2 l hι p
  have gen : ∀ f x, P *ᵥ Top.U.polynomialRingsDef_1212 F (ω f *ᵥ matrixMatrixDef_106 ι *ᵥ x) = ε *ᵥ (f • Top.U.polynomialRingsDef_1212 F x) := fun f x => by
    rw [← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have supp_coeff_eq_lem_16 : ∀ x w, P *ᵥ Top.U.polynomialRingsDef_1212 F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ matrixMatrixDef_106 ι *ᵥ Pi.single i 1 := fun x w q => h.matrix_eq_lem_410 (by
    rw [show Top.U.polynomialRingsDef_1212 F (∑ i, ω (w i) *ᵥ matrixMatrixDef_106 ι *ᵥ Pi.single i 1) = ∑ i, Top.U.polynomialRingsDef_1212 F (ω (w i) *ᵥ matrixMatrixDef_106 ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [Top.U.polynomialRingsDef_1212, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, matrix_linear_lt_lem_236])
  have dq := fun x => supp_coeff_eq_lem_16 x (P *ᵥ Top.U.polynomialRingsDef_1212 F x) (by rw [mulVec_mulVec, h.polynomial_rings_exists_lem])
  have core_arithmetic_le_lem_4580 : ∀ x, P * mvpolyPolyMvpolyDef_106 F (ad L' ℚ (matrixMatrixDef_106 ι *ᵥ x)) = mvpolyPolyMvpolyDef_106 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← matrix_eq_lem_2538, l, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, hι, h.matrix_exists_lem_132, matrix_eq_lem_2538]
  have logHeightFinrankDef_2 : ∀ x, matrixMatrixDef_106 ι * ad D₀.L ℚ x = ad L' ℚ (matrixMatrixDef_106 ι *ᵥ x) * matrixMatrixDef_106 ι := fun x => h.matrix_exists_lem_128 (by
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, core_arithmetic_le_lem_4580, Matrix.mul_assoc _ P, hι, ← matrix_eq_lem_2538, mvpoly_poly_eq_lem_914.1 c])
  have ker := (s.2 (LinearMap.ker (matrixMatrixDef_106 ι).mulVecLin) fun x y (e : matrixMatrixDef_106 ι *ᵥ y = 0) => show matrixMatrixDef_106 ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, logHeightFinrankDef_2, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show matrixMatrixDef_106 ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_sum_eq_zero_lem_10, Matrix.mul_zero])
  have h_step_hyp_57278 : ∀ (f : F) (A : CoreArithmeticNs1920 m ℚ), P * mvpolyPolyMvpolyDef_106 F A = f • P → A ∈ coeff_eq_lem_6 L' ℚ := fun f A e => mvpoly_poly_eq_lem_914.2 fun z => h.matrix_exists_lem_128 (by
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, ← matrix_eq_lem_2538, Matrix.smul_mul, l, Matrix.mul_assoc, e, Matrix.mul_smul])
  have core_arithmetic_eq_lem_3926 := fun f => h_step_hyp_57278 f _ (hω f)
  have cn : ∀ ψ ∈ coeff_eq_lem_6 L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * mvpolyPolyMvpolyDef_106 F (ψ * matrixMatrixDef_106 ι) ∈ coeff_eq_lem_6 D₀.L F := matrix_linear_mem_lem_206 fun x => by
      rw [Matrix.mul_assoc, ← matrix_eq_lem_2100, Matrix.mul_assoc, logHeightFinrankDef_2, ← Matrix.mul_assoc ψ, mvpoly_poly_eq_lem_914.1 a, Matrix.mul_assoc, matrix_eq_lem_2100,
        ← Matrix.mul_assoc, core_arithmetic_le_lem_4580, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ (mvpoly_poly_eq_lem_914.1 b)
    rw [← Matrix.mul_assoc, h.polynomial_rings_exists_lem, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← matrix_eq_lem_2100] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, matrix_linear_eq_lem_2360 (pt _ D₀.mem) (core_arithmetic_eq_lem_3926 t) (core_arithmetic_eq_lem_3926 _), matrix_linear_eq_lem_2360 (pt _ D₀.mem) a (core_arithmetic_eq_lem_3926 _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.matrix_exists_lem_128 q, ← mulVec_mulVec]
  obtain ⟨P₀, q⟩ := h.int
  choose O hO using fun f : 𝓞 F => h.matrix_eq_lem_218 (f • P₀)
  replace hO (f : 𝓞 F) : P * mvpolyPolyMvpolyDef_106 F (matrixMatrixDef_106 (O f)) = (f : F) • P := by
    rw [hO, q, ← Matrix.mul_smul]; exact congrArg _ (Matrix.ext fun _ _ => map_mul (matrixLinearDef_1582 F) _ _)
  have core_arithmetic_eq_of_matrix_lem_184 {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℤ} (e : A.map (Int.castRingHom ℚ) = B.map (Int.castRingHom ℚ)) : A = B :=
    Matrix.map_injective Int.cast_injective e
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, P, ι, D₀.n * m, fun i => O (P₀ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2),
    fun i => single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 1, ⟨matrix_linear_eq_lem_11428 (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, logHeightFinrankDef_2, fun y a => artin_galois_mem_of_cont_lem pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, fun a u => ?_⟩, ⟨core_arithmetic_eq_of_matrix_lem_184 (h.matrix_exists_lem_128 ?_), fun i a _ => ⟨trivial, fun b _ => ?_⟩⟩, h.polynomial_rings_exists_lem,
    (congrArg _ (matrix_eq_lem_758 ι).symm).trans hι, l, fun f => ⟨ω f, mvpoly_poly_eq_lem_914.1 (core_arithmetic_eq_lem_3926 f), hω f⟩, Matrix.ext fun i k => ?_, fun i k => ?_⟩
  · have : D₀.y₀ ∈ matrixLinearDef_666 ((⊥ : MatrixLinearNs1520 m).comap (matrixMatrixDef_106 ι).mulVecLin) := submodule_matrix_iff_lem_6.2 ((show submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (submodule_iff_lem_198 (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cn a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mvpoly_poly_eq_lem_914.1 (core_arithmetic_eq_lem_3926 _), rfl⟩
  · obtain ⟨t, e⟩ := e2 _ (mvpoly_poly_eq_lem_914.1 (matrix_linear_mem_lem_1180 (R := F) (mvpoly_poly_eq_lem_914.2 u)))
    refine ⟨ω t, mvpoly_poly_eq_lem_914.1 (core_arithmetic_eq_lem_3926 t), h.matrix_exists_lem_128 (A := matrixMatrixDef_106 ι * a) (B := ω t * matrixMatrixDef_106 ι) ?_⟩
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, e]
  · have e (p : Fin D₀.n × Fin m) : P * mvpolyPolyMvpolyDef_106 F ((Int.castRingHom ℚ).mapMatrix (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ))) =
        ε * single p.1 p.2 (P₀.map (matrixLinearDef_1582 F) p.1 p.2) := by
      rw [RingHom.mapMatrix_apply, complexAnalyticDef_6, complexAnalyticDef_6, matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      erw [hO, Matrix.smul_mul, hι]
      rw [Matrix.smul_mul, ← Matrix.mul_smul]
      refine congrArg _ (Matrix.ext fun a b => ?_)
      simp only [Matrix.smul_apply, mvpolyPolyMvpolyDef_106, map_apply, single, of_apply]
      split_ifs <;> simp
    rw [prod_eq_lem_6, matrix_eq_lem_1778, Matrix.mul_one, ← RingHom.mapMatrix_apply, map_sum, matrix_sum_eq_lem_100, Matrix.mul_sum]
    refine ((finProdFinEquiv.symm.sum_comp fun p => P * mvpolyPolyMvpolyDef_106 F ((Int.castRingHom ℚ).mapMatrix
      (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ)))).trans (Finset.sum_congr rfl fun p _ => e p)).trans ?_
    rw [← Matrix.mul_sum, Fintype.sum_prod_type]
    exact (congrArg _ (matrix_eq_sum_single _).symm).trans q.symm
  · rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ b) (core_arithmetic_eq_of_matrix_lem_184 (by rw [complexAnalyticDef_6, complexAnalyticDef_6, val_eq_lem_8]; exact mvpoly_poly_eq_lem_914.1 (h_step_hyp_57278 _ _ (hO _)) _))
  · have := h.coreArithmeticDef_26 l (Pi.single i 1) (Pi.single k 1)
    rw [matrix_linear_lt_lem_236, matrix_linear_lt_lem_236, ← vecMul_transpose P (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      single_one_dotProduct, single_one_dotProduct, mulVec_single_one, mulVec_single_one] at this
    rw [← matrix_eq_lem_1062 (algebraMap ℚ ℂ), Matrix.sum_apply]
    exact ((congrArg (algebraMap ℚ ℂ) this).trans (trace_eq_sum_embeddings ℂ)).trans
      (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ).symm _ _ fun _ => rfl)
  · obtain ⟨b, e⟩ := finrank_prop_of_irred_lem (t := (matrix_linear_mem_lem_2370 D₀.L F *ᵥ P *ᵥ Top.U.polynomialRingsDef_1212 F (Pi.single k 1)) i) fun b => by
      obtain ⟨u, hu⟩ := h.combinatorics_graph_eq_lem_462 (Pi.single i b)
      rw [show matrixLinearDef_1582 F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
        by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
      exact ⟨u ⬝ᵥ (matrix_linear_mem_lem_2370 L' ℤ).col k, by rw [← h.det_sum_exists_lem l hu, mulVec_single_one]; simp [dotProduct, submoduleDef_248, matrix_linear_mem_lem_2370]⟩
    rw [matrix_linear_lt_lem_236, mulVec_mulVec, mulVec_single_one] at e
    exact (show _ = (b : F) from e) ▸ b.isIntegral_coe

theorem matrix_linear_eq_lem_10632 (hA : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) : IsDiscrFinrankExistsPred2 := det_eq_lem_12 hA matrix_linear_eq_zero_lem_1312
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
