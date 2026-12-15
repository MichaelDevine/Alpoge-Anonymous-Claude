import Proofs.MatrixLinear.SMatrixEq2202
import Proofs.MatrixLinear.LMatrixLinearEqPart2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MatrixLinearNs1342.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 CoreArithmeticNs4008)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6)
open LT.A (LinearRecurrenceNs94 CoreArithmeticNs226)
open Top.U (polynomialRingsDef_1212 mvpolyPolyMvpolyDef_106)
variable {D : PolynomialRingsNs280} {J : IsPolynomialRingsEqPred490 D.n ℝ} {E : CoreArithmeticNs2402} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : LinearRecurrenceNs94 → ι → ℤ}
  {𝔪 : Submodule ℂ (CombinatoricsGraphNs978 ι)} {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ}
  {z : CoreArithmeticNs1920 m ℝ} {n : LinearRecurrenceNs94 → ℤ} {K : ArtinGaloisNs206 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : LinearRecurrenceNs94 → CombinatoricsGraphNs978 ι} {c : CoreArithmeticNs1920 m ℂ}

open NormedSpace in
theorem matrix_linear_exists_lem_310 {k : ℕ} {L : MatrixMatrixSumStruct k} {J y : IsPolynomialRingsEqPred490 k ℝ} {t : CoreArithmeticNs1920 k ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (hy : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (b : MatrixLinearNs2814 L t) (s : t * t = 1)
    (u : t *ᵥ J = J) (v : t *ᵥ y = y) : ∃ Y, t *ᵥ Y = Y ∧ y = exp (ad L ℝ Y) *ᵥ J := by
  obtain ⟨Y, p, -, rfl⟩ := (matrix_linear_eq_lem_10916 _ L J matrix_eq_zero_lem_168).2.2.2.2.2.1 y hy
  replace p : PureShimura.L.MatrixLinearNs2128 L J Y := by
    replace p : (1 + ad L ℝ J ^ 2) *ᵥ Y = 0 := p
    rw [PureShimura.L.MatrixLinearNs2128, matrixDef_210, add_mulVec, smul_mulVec, eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans p), one_mulVec]
    module
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 matrix_eq_zero_lem_168) (p.sym matrix_eq_zero_lem_168)
  have k : ∀ x, t *ᵥ x = x → Commute t (matrixDef_210 L x) := fun x e => by
    have := b.matrixDef_210 s (y := x)
    rw [e] at this
    exact ((congrArg (· * t) this).trans (by rw [mul_assoc, s, mul_one])).symm
  have q := (k _ u).mul_right (k _ v)
  rw [p.cont_measurable_norm_eq_lem matrix_eq_zero_lem_168 rfl, (complex_analytic_eq_lem_660 c).2, ← map_mul] at q
  have i : Set.InjOn (Real.exp ∘ Neg.neg * Real.exp ∘ Neg.neg) c.s := fun x _ y _ e =>
    neg_injective (Real.exp_injective ((mul_self_inj (Real.exp_pos _).le (Real.exp_pos _).le).1 e))
  have w : Commute t (ad L ℝ Y) := by
    rw [← c.id, c.ext id (Polynomial.aeval _ (Lagrange.interpolate c.s _ id)) fun x m => by
      rw [Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval, Lagrange.eval_interpolate_at_node _ i m],
      ← Polynomial.aeval_algHom_apply]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton ℝ _) q
  exact ⟨Y, matrix_inj_exists_lem matrix_eq_zero_lem_168 (by rw [b.matrix_linear_eq_lem_11628 s, w.eq, mul_assoc, s, mul_one]), rfl⟩
theorem matrix_linear_eq_lem_5638 (R : ArtinGaloisNs912 D J E h ν 𝔪 ρ) {U t} (A : MatrixLinearNs2008 ρ (absMeasurableDef U) t) : t * t = 1 := ext_iff_mulVec.2 fun x => matrix_linear_eq_lem_13594 R (by
  rw [← mulVec_mulVec, ← matrix_eq_lem_782, ← matrix_eq_lem_782, one_mulVec, ← mul_one (ρ _), ← matrix_linear_iff_lem_1228 U, ← mul_assoc, A, mul_assoc, A, ← mul_assoc, matrix_linear_iff_lem_1228,
    one_mul])
theorem matrix_linear_eq_lem_2628 {U t x} (A : MatrixLinearNs2008 ρ (absMeasurableDef U) t) (e : polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x = x) (σ : LinearRecurrenceNs94) : ρ (σ ∘ x) * idealSumDef U = idealSumDef U * ρ (σ ∘ x) :=
  artin_galois_iff_lem_782.1 (by rw [← A, ← matrix_eq_lem_1194, e])
open NormedSpace in
theorem core_arithmetic_prop_lem_290 : IsSumIffPred16 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M h_submodule_hyp_14 U t e N N' lv A iso matrix_linear_eq_of_matrix_lem_1076 r cp absDef_436 tr => by
  obtain ⟨K, γ, α, δ, k⟩ := mvpolyPolyDef_32 M
  have R := M.separable_eq_lem_16.1
  have q := matrix_linear_eq_lem_6776 r
  have s := matrix_linear_eq_lem_5638 R A
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := k.matrix_linear_eq_lem_12274 r
  have fx : ∀ x, polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x = x → matrix_linear_eq_lem_5424 ϱ x * polynomial_rings_eq_of_matrix_lem_166 e = polynomial_rings_eq_of_matrix_lem_166 e * matrix_linear_eq_lem_5424 ϱ x := fun x u => k.f.ext ((k.submoduleMatrixMatrixDef_2 x).mul q) (q.mul (k.submoduleMatrixMatrixDef_2 x)) fun σ => by
    simpa only [map_mul, matrix_linear_eq_lem_11794] using! congrArg (mvpoly_poly_eq_lem_12 σ) (matrix_linear_eq_lem_2628 A u σ.symm)
  refine ⟨⟨e1, e2, matrix_linear_eq_lem_9940, fun x => ⟨fun u => matrix_eq_lem_1524 ?_, fun u => matrix_linear_eq_lem_13594 R ?_⟩⟩, fun c u v => matrix_eq_lem_1524 ?_, fun y hy ty => ?_⟩
  · rw [matrix_eq_lem_2202, matrix_eq_lem_2202, matrix_sum_eq_lem_20, fx _ (by rw [matrix_eq_lem_782, u])]
  · have : ρ (polynomialRingsDef_1212 ℂ x) * idealSumDef U = idealSumDef U * ρ (polynomialRingsDef_1212 ℂ x) :=
      k.f.inj ((k.submoduleMatrixMatrixDef_2 (polynomialRingsDef_1212 ℂ x)).mul q) (q.mul (k.submoduleMatrixMatrixDef_2 (polynomialRingsDef_1212 ℂ x))) (by rw [← matrix_sum_eq_lem_20, ← matrix_eq_lem_2202, u, matrix_eq_lem_2202]) (.refl ℂ)
    rw [← matrix_eq_lem_782, ← mul_one (ρ _), ← matrix_linear_iff_lem_1228 U, ← mul_assoc, A, ← artin_galois_iff_lem_782.2 this, mul_assoc, matrix_linear_iff_lem_1228, mul_one]
  · obtain ⟨X, w⟩ := k.matrix_linear_prop_of_prime_lem_26 (c := polynomial_rings_eq_of_matrix_lem_166 c) (by rw [← matrix_eq_lem_2202, u, matrix_eq_lem_2202])
    have w' := Q.linear_recurrence_le_lem (w (.refl ℂ))
    rw [matrix_eq_lem_2202, matrix_eq_lem_2202]
    refine k.f.ext (w'.mul q) (q.mul w') fun σ => ?_
    rw [← matrix_linear_eq_lem_11794 σ U, matrix_linear_eq_lem_1956, ← map_mul, ← map_mul]
    refine congrArg _ (cp _ fun Y y b => smul_right_injective _ (two_ne_zero' ℂ) ?_)
    obtain ⟨x, rfl, -⟩ := R.lift Y y
    have g : (2 : ℂ) • ρ x = ∑ l, x l • ρ (polynomialRingsDef_1212 ℂ ((1 + t) *ᵥ Pi.single l 1)) := by
      simp only [← matrix_eq_lem_782, linear_recurrence_eq_zero_lem_18]
      refine Eq.trans ?_ (sum_eq_lem_570 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 (1 + t)).mulVecLin) x)
      rw [LinearMap.comp_apply, mulVecLin_apply, matrix_eq_lem_1718, show polynomial_rings_eq_of_matrix_lem_166 (1 : CoreArithmeticNs1920 D.n ℚ) = 1 from Top.U.matrix_eq_lem_1778, add_mulVec, one_mulVec,
        map_add, ← mul_one (ρ (_ *ᵥ x)), ← matrix_linear_iff_lem_1228 U, ← mul_assoc, A, ← artin_galois_iff_lem_782.2 b, mul_assoc, matrix_linear_iff_lem_1228, mul_one, two_smul]
    simp only [← mul_smul_comm _ (X _), ← smul_mul_assoc _ (ρ x), g, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    have y := k.submoduleMatrixMatrixDef_2 (polynomialRingsDef_1212 ℂ ((1 + t) *ᵥ Pi.single l 1))
    exact congrArg _ (k.f.inj (w.mul y) (y.mul w) (by
      rw [← matrix_sum_eq_lem_20, ← matrix_eq_lem_2202, v _ (by rw [mulVec_mulVec, mul_add, s, mul_one, add_comm]), matrix_eq_lem_2202]) (.refl ℂ) :)
  have matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ R.mem.1
  have ht : MatrixLinearNs2814 D.L (artin_galois_iff_lem_86 t) := Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℝ iso.2.2.1
  obtain ⟨Y, artinGaloisDef_682, rfl⟩ := matrix_linear_exists_lem_310 matrix_eq_zero_lem_168 ((connectedComponentIn_eq R.mem.1).le hy) ht
    ((Top.U.matrix_eq_lem_2100 t t).symm.trans (s ▸ Top.U.matrix_eq_lem_1778)) matrix_linear_eq_of_matrix_lem_1076 ty
  obtain ⟨φ, hφ⟩ : ∃ φ : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] CoreArithmeticNs1920 m ℝ, ∀ x, ∑ l, x l • artin_galois_iff_lem_86 (ϱ l) = φ x :=
    ⟨Fintype.linearCombination ℝ fun l => artin_galois_iff_lem_86 (ϱ l), fun _ => rfl⟩
  have p : ∀ x, matrixMatrixDef_14 (φ x) = matrix_linear_eq_lem_5424 ϱ (mvpoly_poly_eq_lem_10 x) := fun x => by rw [← hφ, tensor_liouville_eq_of_sum_lem_2]
  have matrix_det_deriv_eq_lem_18 : ∀ x, coreArithmeticDef_224 t x = x → φ x * artin_galois_iff_lem_86 e = artin_galois_iff_lem_86 e * φ x := fun x u => matrix_lt_lem_48 (by
    rw [map_mul, map_mul, p, matrix_eq_lem_2388, fx _ (by rw [← artin_galois_eq_lem_4794, u])])
  have g1 := polynomial_rings_eq_of_matrix_lem_172 φ (A := ad D.L ℝ Y) (δ := φ Y) fun x => matrix_lt_lem_48 (by
    rw [map_sub, map_mul, map_mul, p, p, p, matrix_linear_eq_of_matrix_lem_1158, ← matrix_eq_lem_400, k.sum_eq_lem_6])
  have g2 := artin_galois_eq_of_matrix_lem_90 (matrix_det_deriv_eq_lem_18 Y artinGaloisDef_682).symm
  obtain ⟨w, matrixLinearDef_906⟩ := k.matrixLinearDef_906
  have coreArithmeticDef_2204 := artin_galois_eq_of_matrix_lem_90 (matrix_lt_lem_48 (by rw [map_mul, map_mul, p, k.matrix_linear_eq_of_mvpoly_poly_lem_4 matrixLinearDef_906 (k.submoduleMatrixMatrixDef_2 _)]) : z * φ Y = φ Y * z)
  have artin_galois_eq_lem_10278 := artin_galois_eq_of_matrix_lem_90 (matrix_lt_lem_48 (by rw [map_mul, map_mul, matrix_linear_prop_lem_642, map_neg, p, matrix_eq_lem_2388, transpose_neg, neg_mul,
                                                        eq_neg_of_add_eq_zero_right (k.mvpolyPolySumDef_28 _)]) : artin_galois_iff_lem_86 ψ * φ Y = (-φ Y)ᵀ * artin_galois_iff_lem_86 ψ)
  have artin_galois_eq_lem_1364 := core_arithmetic_eq_lem_19690 (φ Y)
  have artin_galois_eq_lem_4184 := artin_galois_eq_of_matrix_lem_90 ((ht Y).trans (by rw [artinGaloisDef_682]))
  have matrix_linear_eq_lem_266 := core_arithmetic_eq_lem_19690 (ad D.L ℝ Y)
  have matrix_linear_eq_lem_11610 := core_arithmetic_mem_lem_320 (L := D.L) Y
  rw [exp_transpose] at artin_galois_eq_lem_10278
  generalize exp (φ Y) = g, exp (-φ Y) = g', exp (ad D.L ℝ Y) = G, exp (-ad D.L ℝ Y) = G' at g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 artin_galois_eq_lem_4184 matrix_linear_eq_lem_266 matrix_linear_eq_lem_11610
  have finrank_eq_lem_10 := mul_eq_one_comm.1 artin_galois_eq_lem_1364
  replace g1 : ∀ x, φ (G *ᵥ x) = g * φ x * g' := fun x => by
    linear_combination (norm := noncomm_ring) g * g1 x * g' - artin_galois_eq_lem_1364 * φ (G *ᵥ x) * g * g' - φ (G *ᵥ x) * artin_galois_eq_lem_1364
  have ge : artin_galois_iff_lem_86 e * g' = g' * artin_galois_iff_lem_86 e := by linear_combination (norm := noncomm_ring) g' * artin_galois_iff_lem_86 e * artin_galois_eq_lem_1364 - finrank_eq_lem_10 * artin_galois_iff_lem_86 e * g' - g' * g2 * g'
  have j : matrixDetDef_42 ϱ z (G *ᵥ J) = g * matrixDetDef_42 ϱ z J * g' := by
    rw [matrixDetDef_42, matrixDetDef_42, hφ, hφ, g1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← coreArithmeticDef_2204, mul_assoc z, artin_galois_eq_lem_1364, mul_one]
  have sq : ∀ Z, (g * Z * g') ^ 2 * artin_galois_iff_lem_86 e = g * (Z ^ 2 * artin_galois_iff_lem_86 e) * g' := fun Z => by
    linear_combination (norm := noncomm_ring) g * Z * finrank_eq_lem_10 * Z * g' * artin_galois_iff_lem_86 e - g * Z * Z * ge
  refine ⟨⟨?_, fun v u v0 => ?_⟩, fun v ⟨x, hx⟩ u => ?_⟩
  · rw [j, sq, show matrixDetDef_42 ϱ z J ^ 2 * artin_galois_iff_lem_86 e = -artin_galois_iff_lem_86 e from matrix_lt_lem_48 (by
      rw [map_mul, map_neg, pow_two, map_mul, matrix_eq_lem_2388]
      refine k.f.ext ((k.matrix_linear_exists_lem_1350.mul k.matrix_linear_exists_lem_1350).mul q) q.mvpoly_poly_eq_lem_14 fun σ => ?_
      simp only [matrix_linear_le_lem_12, idealSumDef, ← diagonal_smul, diagonal_mul_diagonal, diagonal_neg]
      congr; funext l
      split_ifs with d
      · rcases absDef_436 σ l d with b | b <;> simp [b] <;> linear_combination I_mul_I
      · simp), mul_neg, neg_mul, ← g2, mul_assoc, artin_galois_eq_lem_1364, mul_one]
  · rw [j, ← mul_assoc, ← mul_assoc, artin_galois_eq_lem_10278, mul_assoc, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mul_assoc,
      ← mulVec_mulVec]
    have b := matrix_eq_lem_1290 (K := K) (Y := fun σ => diagonal fun p => σ (δ * h p)) k.matrix_linear_exists_lem_1350 .mvpoly_poly_eq_lem
    simp only [transpose_one, one_mul, matrix_linear_le_lem_12, ← diagonal_smul, diagonal_mul_diagonal, ← k.mvpolyPolyIdealDef_138, ← matrix_eq_lem_2388, ← map_mul matrixMatrixDef_14] at b
    refine k.f.artin_galois_lt_of_matrix_lem b (fun d => v0 (by rw [← one_mulVec v, ← artin_galois_eq_lem_1364, ← mulVec_mulVec, d, mulVec_zero])) fun σ l d => ?_
    rw [← u, mulVec_mulVec, ← ge, ← mulVec_mulVec, show ofReal ∘ (artin_galois_iff_lem_86 e *ᵥ g' *ᵥ v) = _ from matrix_linear_eq_of_matrix_lem_1158 _ _, mulVec_mulVec,
      show (artin_galois_iff_lem_86 e).map ofReal = _ from matrix_eq_lem_2388 e, q, ← mulVec_mulVec, idealSumDef, mulVec_diagonal] at d
    have := k.sg σ l
    generalize σ (δ * h l) = x at this ⊢
    rcases absDef_436 σ l (by_contra fun o => d (by simp [o])) with b | b
    · rw [b, Even.neg_one_zpow ⟨_, rfl⟩] at this
      simpa [b] using this
    · rw [b, Odd.neg_one_zpow ⟨n σ, by ring⟩] at this
      simpa [b, mul_add, show (1 - 2 : ℝ) = -1 by norm_num] using this
  obtain ⟨v, rfl, v1, v2⟩ : ∃ v₀, G *ᵥ v₀ = v ∧ coreArithmeticDef_224 t v₀ = v₀ ∧ ad D.L ℝ J *ᵥ ad D.L ℝ J *ᵥ v₀ = -v₀ := by
    have i := mul_eq_one_comm.1 matrix_linear_eq_lem_266
    have b : G *ᵥ ad D.L ℝ J *ᵥ G' *ᵥ x = v := by rw [matrix_linear_eq_lem_11610.matrix_linear_le_of_matrix_lem_2, mulVec_mulVec x G, matrix_linear_eq_lem_266, one_mulVec]; exact hx
    refine ⟨_, b, ?_, by rw [mulVec_mulVec (G' *ᵥ x), mulVec_mulVec (G' *ᵥ x), ← pow_three, matrix_eq_zero_lem_168.1, neg_mulVec]⟩
    generalize ad D.L ℝ J *ᵥ G' *ᵥ x = v₀ at b
    have := congrArg (G' *ᵥ ·) (show artin_galois_iff_lem_86 t *ᵥ v = v from u)
    rwa [← b, mulVec_mulVec v₀ (artin_galois_iff_lem_86 t), artin_galois_eq_lem_4184, ← mulVec_mulVec, mulVec_mulVec _ G', mulVec_mulVec _ G', i, one_mulVec,
      one_mulVec] at this
  rw [hφ, g1, sq, trace_mul_cycle, finrank_eq_lem_10, one_mul, show (g * φ v * g') ^ 2 = g * φ v ^ 2 * g' by
    linear_combination (norm := noncomm_ring) g * φ v * finrank_eq_lem_10 * φ v * g', trace_mul_cycle, finrank_eq_lem_10, one_mul]
  refine ofReal_injective ?_
  rw [ofReal_mul, ofReal_mul, ← sum_eq_lem_1222, ← sum_eq_lem_1222, pow_two, map_mul, map_mul, p, matrix_eq_lem_2388, k.f.trace (((k.submoduleMatrixMatrixDef_2 _).mul (k.submoduleMatrixMatrixDef_2 _)).mul q),
    k.f.trace ((k.submoduleMatrixMatrixDef_2 _).mul (k.submoduleMatrixMatrixDef_2 _)), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  generalize K.s l = σ
  have := congrArg σ (tr _ (lv.core_arithmetic_eq_of_matrix_lem_476 σ _ (R.ran (σ.symm ∘ mvpoly_poly_eq_lem_10 v)) (fun p q d => ?_) (matrix_linear_eq_lem_2628 A (by rw [← artin_galois_eq_lem_4794, v1]) _).symm))
  · simpa only [map_mul, map_natCast, ← matrix_linear_eq_lem_13362, matrix_linear_eq_lem_11794] using! this
  have b := congrArg (fun x => ρ (σ.symm ∘ mvpoly_poly_eq_lem_10 x) p q) v2
  rw [show σ.symm ∘ mvpoly_poly_eq_lem_10 (-v) = -(σ.symm ∘ mvpoly_poly_eq_lem_10 v) from funext fun _ => by simp [mvpoly_poly_eq_lem_10]] at b
  simp only [matrix_linear_eq_of_matrix_lem_1158, ← matrix_eq_lem_400, matrix_eq_lem_270, R.matrix_linear_eq_lem_5466, matrix_linear_le_lem_12, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul, map_neg,
    Matrix.neg_apply] at b
  have i : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ d (by
    push_cast; linear_combination ρ (σ.symm ∘ mvpoly_poly_eq_lem_10 v) p q * (ν σ q - ν σ p) ^ 2 * i - b))
end PureShimura.MatrixLinearNs1342.S
