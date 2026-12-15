import Proofs.MatrixLinear.SMatrixEq2202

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

theorem matrix_linear_prop_lem_158 (M : MatrixLinearNs1644 J E h ν 𝔪 ρ β ϱ ψ a z n) {G G' : CombinatoricsGraphNs978 ι} (o : IsPolynomialRingsEqZeroPred E h ν 𝔪 G G') (R : ArtinGaloisNs912 D J E h ν 𝔪 (val_lt_lem_128 ρ G G')) :
    MatrixLinearNs1644 J E h ν 𝔪 (val_lt_lem_128 ρ G G') (G' * β) ϱ ψ a z n := by
  obtain ⟨K, γ, α, δ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352⟩ := M.fr
  obtain ⟨i, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  refine ⟨⟨R, M.separable_eq_lem_16.2⟩, ⟨K, γ * G, α, δ, artin_galois_mem_of_matrix_lem_12 polynomial_rings_le_lem_1078 mvpoly_poly_eq_lem_1986, artin_galois_mem_of_matrix_lem_12 polynomial_rings_eq_lem_4406 matrix_linear_le_lem_2040, fun t u => ?_, ?_, ?_, ?_, val_fld_2352⟩, fun j => ?_, fun σ =>
    ⟨(M.ideal_prime_exists_lem_20 σ).1.imp fun c e => ?_, ?_⟩, M.matrix_linear_mem_lem_2370⟩
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), polynomial_rings_eq_lem_3516]
    split_ifs with d
    · rw [d, one_mul, matrix_linear_eq_lem_1956, matrix_linear_eq_lem_1956, ← map_mul, i', map_one]
    · simp
  · rwa [Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · have : G'ᴴ * diagonal (δ • h) * G' = diagonal (δ • h) := by
      rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
      conv_lhs => rw [← core_arithmetic_le_lem_1400, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul, mul_assoc _ G, i, conjTranspose_one, one_mul, mul_one]
    rwa [conjTranspose_mul, Matrix.mul_assoc βᴴ, ← Matrix.mul_assoc _ G', Matrix.mul_assoc βᴴ, this]
  · rw [ArtinGaloisNs3170, Matrix.mul_assoc, val_fld_2500]; simp
  · rw [ArtinGaloisNs3170, Matrix.mul_assoc, M.rho j, show val_lt_lem_128 ρ G G' _ = G' * (ρ (Pi.single j 1) * G) from rfl, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · rw [Matrix.map_mul, Matrix.mul_assoc, e, Matrix.mul_smul]
  · have u : G' * matrix_linear_le_lem_12 (ν σ) = matrix_linear_le_lem_12 (ν σ) * G' := by
      linear_combination (norm := noncomm_ring) i' * matrix_linear_le_lem_12 (ν σ) * G' - G' * matrix_linear_le_lem_12 (ν σ) * i - G' * o.polynomialRingsDef_124 σ * G'
    rw [Matrix.map_mul, Matrix.mul_assoc, (M.ideal_prime_exists_lem_20 σ).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext p q
    have := congrArg σ (congrFun₂ u p q)
    simp only [matrix_linear_le_lem_12, ← diagonal_smul, mul_diagonal, diagonal_mul, map_mul, map_intCast, map_apply, Pi.smul_apply,
      smul_eq_mul] at this ⊢
    push_cast
    linear_combination -2 * I * this
theorem matrix_linear_mem_lem_1274 (R : ArtinGaloisNs912 D J E h ν 𝔪 ρ) (K : ArtinGaloisNs206 E) {ω ω' : CoreArithmeticNs1920 D.n ℚ} {f f' : ℂ} (b : ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ x) = f • ρ x)
    (b' : ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 ω' *ᵥ x) = f' • ρ x) (u : f ∈ E) (u' : f' ∈ E) (e : ∀ σ τ : LinearRecurrenceNs94, σ f = τ f → σ f' = τ f') :
    ω' ∈ Algebra.adjoin ℚ {ω} := by
  obtain ⟨p, k⟩ := artin_galois_eq_lem_6386 fun t u => e (K.s t) (K.s u)
  refine finrank_exists_of_card_abs_lem (p := p) (ext_iff_mulVec.2 fun x => matrix_linear_eq_lem_13036 R fun σ => show mvpoly_poly_coeff_ne_zero_lem ρ σ (polynomial_rings_eq_of_matrix_lem_166 ω' *ᵥ x) = mvpoly_poly_coeff_ne_zero_lem ρ σ (p.aeval (polynomial_rings_eq_of_matrix_lem_166 ω) *ᵥ x) from ?_)
  obtain ⟨t, d⟩ := K.polynomial_rings_iff_lem_290 σ
  rw [mvpoly_poly_coeff_ne_zero_lem, matrix_eq_lem_1194, b', matrix_linear_eq_zero_lem_1204, d _ u', ← k, ← d _ u, ← mvpoly_poly_coeff_ne_zero_lem]
  clear k
  induction p using Polynomial.induction_on generalizing x with
  | C w => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, mvpoly_poly_coeff_ne_zero_lem, mvpoly_poly_coeff_ne_zero_lem, matrix_linear_eq_lem_4240, map_smul, matrix_linear_eq_zero_lem_1204,
      σ.apply_symm_apply, Polynomial.eval_C]
  | add p q v w => rw [Polynomial.eval_add, add_smul, v, w, map_add, add_mulVec]; simp only [sum_eq_lem_2266, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  | monomial j w v => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, ← v, mvpoly_poly_coeff_ne_zero_lem, mvpoly_poly_coeff_ne_zero_lem, matrix_eq_lem_1194, b, matrix_linear_eq_zero_lem_1204,
      smul_smul, Polynomial.eval_mul_X]
theorem matrix_linear_eq_lem_11710 (cen : IsFinrankNcardValLePred) (cut : PolynomialRingsNs1500) : IsLinearRecurrenceMemPred6 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M => by
  obtain ⟨K, γ, α, δ, k⟩ := mvpolyPolyDef_32 M
  have R := M.separable_eq_lem_16.1
  have s := R.mem.2.1.2.2
  have := R.mem.2.1.1
  have := matrix_linear_eq_lem_13222 R
  obtain ⟨w, matrixLinearDef_906⟩ := k.matrixLinearDef_906
  obtain ⟨-, c1, c2⟩ := cen D J E ι h ν 𝔪 ρ R
  obtain ⟨ω, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := c2 _ (mul_mem k.al.1 k.al.1) (by rw [star_mul', k.al.2, neg_mul_neg])
  have polynomialRingsDef_692 : ∀ σ, IsPolynomialRingsExistsPred102 σ α = -σ α := fun σ => (s σ α k.al.1).2.symm.trans (by rw [k.al.2, map_neg])
  refine ⟨fun G G' o => matrix_linear_prop_lem_158 M o ((cut D J E ι h ν 𝔪 ρ R).1 G G' o), fun _ => k.f.matrix_eq_lem_686, fun i j => ⟨matrix_eq_lem_1524 ?_, matrix_eq_lem_1524 ?_, matrix_eq_lem_1524 ?_⟩,
    ⟨matrix_eq_lem_1524 ?_, fun d => ?_, matrix_eq_lem_1524 ?_, (k.f.nat_deg_val_ne_zero_lem k.al.1 k.pr k.matrix_linear_prop_lem_860).1, matrix_lt_lem_48 ?_, ?_, ω, matrix_linear_le_lem_2040, fun i => matrix_eq_lem_1524 ?_, fun ω' o => ?_⟩,
    fun d => ?_, fun c u v => ?_, k.f.polynomial_rings_prop_of_matrix_lem_38 ((matrix_eq_lem_2388 ψ).trans k.mvpolyPolyIdealDef_138) k.sd k.matrix_linear_exists_lem_1350 k.sg⟩
  · rw [matrix_eq_zero_lem_162, matrix_eq_lem_2202, matrix_eq_lem_2202, matrix_sum_eq_lem_20, ← matrix_linear_eq_lem_13078, ← matrix_linear_eq_lem_13078, ← k.sum_eq_lem_6]
    exact congrArg _ (funext fun l => (matrix_eq_zero_lem_158 i j l).trans (Rat.cast_intCast _).symm)
  · rw [matrix_eq_lem_1718, matrix_eq_lem_2202, matrix_eq_lem_2202, inj_eq_lem_114, matrix_eq_zero_lem_206, ← matrix_linear_eq_lem_13078, k.mvpolyPolySumDef_28]
  · rw [matrix_eq_lem_2202, matrix_eq_lem_2202, ← matrix_linear_eq_lem_13078, k.matrix_linear_eq_of_mvpoly_poly_lem_4 k.matrix_linear_prop_lem_860 (k.submoduleMatrixMatrixDef_2 _)]
  · rw [show polynomial_rings_eq_of_matrix_lem_166 ψᵀ = (polynomial_rings_eq_of_matrix_lem_166 ψ)ᴴ from Matrix.ext fun _ _ => (star_ratCast _).symm, show polynomial_rings_eq_of_matrix_lem_166 (-ψ) = -polynomial_rings_eq_of_matrix_lem_166 ψ from
      Matrix.map_neg _ Rat.cast_neg _, k.mvpolyPolyIdealDef_138, matrix_eq_zero_lem_166, ← add_eq_zero_iff_eq_neg, matrix_eq_lem_478]
    simp only [MatrixLinearNs1734, diagonal_conjTranspose, diagonal_add, Pi.star_apply, k.sd, neg_add_cancel, diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul, Finset.sum_const_zero]
  · have := congrArg det (k.f.matrix_sum_eq_lem_4 (X := fun σ => diagonal fun p => (σ (δ * h p))⁻¹) (Y := fun σ => diagonal fun p => σ (δ * h p))
      fun σ => by simp only [diagonal_mul_diagonal, inv_mul_cancel₀ (k.convex_measure_eq_zero_lem_18 σ _), diagonal_one])
    rw [← k.mvpolyPolyIdealDef_138, det_mul, show (polynomial_rings_eq_of_matrix_lem_166 ψ).det = _ from ((Rat.castHom ℂ).map_det ψ).symm, d] at this
    simp at this
  · rw [matrix_eq_lem_1718, matrix_eq_lem_2202, matrix_eq_lem_2202, inj_eq_lem_114, matrix_eq_zero_lem_206, k.mvpolyPolyIdealDef_138]
    exact artin_galois_eq_zero_lem_628 k.matrix_linear_prop_lem_860 fun σ => by simp [polynomialRingsDef_692]
  · rw [map_add, map_mul, map_mul, matrix_linear_prop_lem_642, matrix_eq_lem_2388, map_zero, k.mvpolyPolyIdealDef_138]
    exact artin_galois_eq_zero_lem_628 matrixLinearDef_906 fun σ => by
      rw [k.f.log_le_lem matrixLinearDef_906 σ, show (((I * w σ) • (1 : CombinatoricsGraphNs978 ι)).map star)ᵀ = _ from conjTranspose_smul (I * w σ) (1 : CombinatoricsGraphNs978 ι)]; simp
  · obtain ⟨p, e⟩ := k.f.witt_subspace_eq_of_mvpoly_poly_lem k.pr k.matrix_linear_prop_lem_860 matrixLinearDef_906 fun t => ⟨_, rfl⟩
    exact finrank_exists_of_card_abs_lem (p := p) (e.trans (congrArg (p.aeval ·) (matrix_eq_lem_2388 a).symm))
  · rw [matrix_sum_eq_lem_20, matrix_eq_lem_2202, matrix_eq_lem_2202, ← matrix_linear_eq_lem_13078]
    refine k.f.ext (k.submoduleMatrixMatrixDef_2 _) ((k.matrix_linear_prop_lem_860.mul k.matrix_linear_prop_lem_860).mul (k.submoduleMatrixMatrixDef_2 _)) fun σ => ?_
    rw [show (polynomialRingsDef_1212 ℂ fun l => ω l i) = polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ Pi.single i 1 from (mulVec_single_one (polynomial_rings_eq_of_matrix_lem_166 ω) i).symm, mvpoly_poly_coeff_ne_zero_lem, mvpoly_poly_coeff_ne_zero_lem, matrix_eq_lem_1194, polynomial_rings_le_lem_1078, matrix_linear_eq_zero_lem_1204]
    simp [smul_smul]
  · obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := c1 ω' o
    refine matrix_linear_mem_lem_1274 R K polynomial_rings_le_lem_1078 linear_recurrence_eq_lem_228 (mul_mem k.al.1 k.al.1) f1 fun σ τ e => ?_
    rw [map_mul, map_mul, mul_self_eq_mul_self_iff, ← polynomialRingsDef_692] at e
    exact e.elim (k.pr _ _ · f f1) fun e => (k.pr _ _ e f f1).trans ((s τ f f1).2.symm.trans (congrArg τ f2))
  · obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := R.mem.2.1.2.1
    have : α = 0 := (smul_eq_zero.1 (k.f.inj k.matrix_linear_prop_lem_860 .mvpoly_poly_eq_lem_20 ((congrArg polynomial_rings_eq_of_matrix_lem_166 d).trans matrix_eq_zero_lem_206) (.refl ℂ))).resolve_right one_ne_zero
    exact polynomial_rings_eq_lem_4406 (conj_eq_iff_im.1 (k.pr starRingAut (.refl ℂ) (by simp [this]) b mvpoly_poly_eq_lem_1986))
  · obtain ⟨X, q⟩ := k.matrix_linear_prop_of_prime_lem_26 (c := polynomial_rings_eq_of_matrix_lem_166 c) (by rw [← matrix_eq_lem_2202, u, matrix_eq_lem_2202])
    obtain ⟨p, e⟩ := k.f.witt_subspace_eq_of_mvpoly_poly_lem k.pr k.matrix_linear_prop_lem_860 q fun t => k.matrix_linear_eq_lem_7046 q (fun x => by
      simp only [matrix_linear_eq_lem_5424, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← matrix_eq_lem_2202, v]) _
    exact finrank_exists_of_card_abs_lem e
end PureShimura.MatrixLinearNs1342.S
