import Proofs.MatrixLinear.MatrixLinearNs642CoeffAbsEq
import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs672CoeffAbsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2082Eq8
import Proofs.MatrixLinear.MatrixLinearNs986MatrixInjEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs588
open Matrix Complex CoreArithmeticNs192 CoreArithmeticNs192.ConvexMeasureNs1588 CoreArithmeticNs192.MatrixLinearNs1270 CoreArithmeticNs192.CoreArithmeticNs2082
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 finrankDef_12 matrixLinearDef_666 norm_sum_le_lem PolynomialRingsNs660 coefficientNorm ArtinGaloisNs94 ArtinGaloisNs1838 ConvexMeasureNs386 matrixMatrixDef_250 ArtinGaloisNs1668 submoduleAbsDef)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

variable {𝔥 : Lie g}

theorem matrix_eq_lem_2694 (δ δ' : IsMultiplicativeSpectrumPoint g) : matrixMatrixDef_34 (δ * δ') = matrixMatrixDef_34 δ * matrixMatrixDef_34 δ' := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem matrix_mem_lem_192 : matrixMatrixDef_34 (1 : IsMultiplicativeSpectrumPoint g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem polynomial_rings_eq_lem_4800 {δ : IsMultiplicativeSpectrumPoint g} (h : δ ∈ PolynomialRingsNs300 𝔥) : MatrixLinearNs1586 𝔥 (matrixMatrixDef_34 δ) := by
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact fun A a => ⟨A, a, by rw [matrix_mem_lem_192, one_mul, mul_one]⟩
  | mul x y _ _ hx hy =>
    intro A a
    obtain ⟨B, b, e⟩ := hy A a
    obtain ⟨C, c, e'⟩ := hx B b
    exact ⟨C, c, by rw [matrix_eq_lem_2694, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
  | inv x _ hx =>
    have core_arithmetic_le_lem_4728 : matrixMatrixDef_34 x * matrixMatrixDef_34 x⁻¹ = 1 := by rw [← matrix_eq_lem_2694, mul_inv_cancel, matrix_mem_lem_192]
    have core_arithmetic_le_lem_2850 : matrixMatrixDef_34 x⁻¹ * matrixMatrixDef_34 x = 1 := by rw [← matrix_eq_lem_2694, inv_mul_cancel, matrix_mem_lem_192]
    have inj : Function.Injective (toR (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
    let f := (LinearMap.mulLeft ℚ (combinatoricsGraphDef_32 x.1)).comp (LinearMap.mulRight ℚ (combinatoricsGraphDef_32 (x⁻¹).1))
    have z : ∀ y : IsMultiplicativeSpectrumPoint g, toR (combinatoricsGraphDef_32 y.1) = matrixMatrixDef_34 y := fun y => Matrix.ext fun _ _ => Rat.cast_intCast _
    have artin_galois_le_lem_818 : ∀ A B : AbelianHeightsNs14 g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
    have e : ∀ A, toR (f A) = matrixMatrixDef_34 x * (toR A * matrixMatrixDef_34 x⁻¹) := fun A => by rw [← z, ← z, ← artin_galois_le_lem_818, ← artin_galois_le_lem_818]; rfl
    have e' : ∀ A, matrixMatrixDef_34 x⁻¹ * toR (f A) = toR A * matrixMatrixDef_34 x⁻¹ := fun A => by rw [e, ← mul_assoc, core_arithmetic_le_lem_2850, one_mul]
    have mp : ∀ A ∈ 𝔥.toSubmodule, f A ∈ 𝔥.toSubmodule := fun A a => by
      obtain ⟨B, b, u⟩ := hx A a
      rwa [inj ((e A).trans (((mul_assoc _ _ _).symm.trans (congrArg (· * matrixMatrixDef_34 x⁻¹) u)).trans
        ((mul_assoc _ _ _).trans (by rw [core_arithmetic_le_lem_4728]; exact mul_one (toR B)))))]
    intro A a
    obtain ⟨B, u⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (f.restrict mp) from fun B B' u =>
      Subtype.ext (inj (by
        rw [← mul_one (toR B.1), ← core_arithmetic_le_lem_2850, ← mul_assoc, ← e', show f B.1 = f B'.1 from congrArg Subtype.val u, e', mul_assoc,
          core_arithmetic_le_lem_2850, mul_one]))) ⟨A, a⟩
    exact ⟨B.1, B.2, (show f B.1 = A from congrArg Subtype.val u) ▸ e' B.1⟩

theorem schemesCurvesDef_320 (ac : IsPolynomialRingsExistsPred286) (matrix_linear_exists_lem_470 : IsCoreArithmeticExistsPred230) {τ₀ : ArtinGaloisNs1088 g} (h : ConvexMeasureNs1540 𝔥 τ₀) (h0 : τ₀ ∈ IsAbsExistsPred6 𝔥) :
    SchemesCurvesNs262 𝔥 (fun δ : PolynomialRingsNs300 𝔥 => arithmeticAction δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 := by
  obtain ⟨a1, a2, -⟩ := ac g
  let ι : PolynomialRingsNs300 𝔥 →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨matrixMatrixDef_34 δ.1, a2 _⟩) fun _ _ => Subtype.ext (matrix_eq_lem_2694 _ _)
  have d := matrix_linear_exists_lem_470 g 𝔥 ι.range h.2.1 ⟨_, h0⟩ (by rintro _ ⟨δ, rfl⟩; exact polynomial_rings_eq_lem_4800 δ.2)
    ⟨{1}, fun ⟨_, δ, e⟩ => ⟨1, Finset.mem_singleton_self _, δ.1, by rw [inv_one, mul_one]; exact congrArg Subtype.val e.symm⟩⟩
    ⟨1, one_pos, fun δ _ u => ⟨ι.rangeRestrict ⟨δ, Subgroup.subset_closure u⟩, rfl⟩⟩
  have e1 : (fun δ : PolynomialRingsNs300 𝔥 => arithmeticAction δ.1.1) = fun δ => convexMeasureDef_382 (ι.rangeRestrict δ).1.1 := funext₂ fun δ τ => (a1 δ.1 τ).1.symm
  have e2 : (fun (δ : PolynomialRingsNs300 𝔥) τ => (den δ.1.1 τ).det) = fun δ τ => (coreArithmeticDef_2830 (ι.rangeRestrict δ).1.1 τ).det :=
    funext₂ fun δ τ => congrArg det (a1 δ.1 τ).2.symm
  rw [e1, e2]
  refine ⟨d.sp, d.ne, one_pos, fun τ u => ⟨?_, fun γ => ⟨((d.mul τ u).2 _).1, fun δ => ?_⟩⟩, fun γ => d.artin_galois_prop_lem_1672 _,
    fun γ => d.rat _, fun γ => d.threeSiteGhzOrWittVar _, ⊤, 1, inferInstance, inferInstance, one_pos, fun γ _ => ⟨γ.1, fun τ _ =>
      ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩, fun δ _ u => ⟨⟨δ, Subgroup.subset_closure u⟩,
        trivial, fun τ _ => ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩⟩
  · simp only [map_one]
    exact (d.mul τ u).1
  · simp only [map_mul]
    exact ((d.mul τ u).2 _).2 _

theorem det_norm_mem_lem_2 (τ : ArtinGaloisNs1088 g) : coeff_abs_eq_zero_lem τ = 1 + ((matrixMatrixDef_250 τ)ᵀ * matrixMatrixDef_250 τ).trace := by
  rw [matrixMatrixDef_250, transpose_neg, neg_mul_neg, transpose_mul, J_transpose, mul_assoc, ← mul_assoc (-_), neg_mul, J_squared, neg_neg,
    one_mul, coeff_abs_eq_zero_lem]

theorem nu_2 {τ₀ : ArtinGaloisNs1088 g} (h : τ₀ ∈ absDef_314 g) : ArtinGaloisStruct252 𝔥 fun τ => (τ.map im).det / ‖core_arithmetic_eq_lem_134 τ τ₀‖ ^ 2 := by
  obtain ⟨κ, linear_recurrence_eq_lem_476, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ τ ∈ absDef_314 g, (τ.map im).det / ‖core_arithmetic_eq_lem_134 τ τ₀‖ ^ 2 = (κ * polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 τ₀))⁻¹ :=
    ⟨2 ^ g * polynomial_rings_eq_lem_2 τ₀ ^ 2, mul_pos (by positivity) (pow_pos (core_arithmetic_ne_zero_lem_14 h).1 2), fun τ u => by
      have a := (core_arithmetic_ne_zero_lem_14 h).1.ne'
      have b := u.2.det_pos.ne'
      rw [← (det_norm_le_lem_2 ⟨τ, u⟩ ⟨τ₀, h⟩).1, matrixLinearDef_284, rho, div_pow, mul_pow, sq (polynomial_rings_eq_lem_2 τ), (core_arithmetic_ne_zero_lem_14 u).2, ← inv_div]
      congr 1
      field_simp⟩
  have en : ∀ τ : ArtinGaloisNs1088 g, 1 ≤ coeff_abs_eq_zero_lem τ ∧ ∀ i j, |matrixMatrixDef_250 τ i j| ≤ coeff_abs_eq_zero_lem τ := fun τ => det_norm_mem_lem_2 τ ▸ MatrixLinearNs672.abs_le_lem_1718 (matrixMatrixDef_250 τ)
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (artinGaloisDef_1040 g) := ⟨_, rfl⟩
  have t0 := (en τ₀).1
  refine ⟨κ * (N.factorial * coeff_abs_eq_zero_lem τ₀ ^ N) + κ⁻¹ ^ (N + 4) * (1 + N * (N * (8 * coeff_abs_eq_zero_lem τ₀) ^ 2)), N + 4, by omega, fun τ u => ?_⟩
  obtain ⟨d1, -, d2, -⟩ := card_le_lem_1048 h u.1
  rw [det_card_le_of_matrix_lem_6] at d1 d2
  have t1 := (en τ).1
  have d3 : polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 τ₀) ≤ N.factorial * coeff_abs_eq_zero_lem τ₀ ^ N * coeff_abs_eq_zero_lem τ ^ (N + 4) := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := (2 : ℝ)⁻¹ • (matrixMatrixDef_250 τ + matrixMatrixDef_250 τ₀)) (x := coeff_abs_eq_zero_lem τ₀ * coeff_abs_eq_zero_lem τ) fun i j => by
      have a := abs_le.1 ((en τ).2 i j)
      have b := abs_le.1 ((en τ₀).2 i j)
      have c := mul_nonneg (sub_nonneg.2 t0) (sub_nonneg.2 t1)
      exact abs_le.2 (show -(coeff_abs_eq_zero_lem τ₀ * coeff_abs_eq_zero_lem τ) ≤ 2⁻¹ * (matrixMatrixDef_250 τ i j + matrixMatrixDef_250 τ₀ i j) ∧ 2⁻¹ * (matrixMatrixDef_250 τ i j + matrixMatrixDef_250 τ₀ i j) ≤ coeff_abs_eq_zero_lem τ₀ * coeff_abs_eq_zero_lem τ from
        ⟨by nlinarith, by nlinarith⟩)
    rw [← hN, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact ((le_abs_self _).trans this).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by omega)) (by positivity))
  have core_arithmetic_le_lem_3474 : coeff_abs_eq_zero_lem τ ≤ (1 + N * (N * (8 * coeff_abs_eq_zero_lem τ₀) ^ 2)) * polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 τ₀) ^ 4 := by
    have p := ((MatrixLinearNs2372.matrix_linear_eq_lem_7998 g).1 τ u.1).2.2.1
    have dg : ∀ i, matrixMatrixDef_250 τ i i ≤ 4 * polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 τ₀) ^ 2 * coeff_abs_eq_zero_lem τ₀ := fun i => le_trans (by simpa using d2 (Pi.single i 1))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((en τ₀).2 i i)) (by positivity))
    have of : ∀ i j, matrixMatrixDef_250 τ i j * matrixMatrixDef_250 τ i j ≤ (8 * coeff_abs_eq_zero_lem τ₀) ^ 2 * polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 τ₀) ^ 4 := fun i j => by
      have s : matrixMatrixDef_250 τ j i = matrixMatrixDef_250 τ i j := p.1.apply i j
      have a := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
      have b := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
        mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, s] at a b
      have c : 0 ≤ polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 τ₀) ^ 2 * coeff_abs_eq_zero_lem τ₀ := by positivity
      exact (sq _).ge.trans ((sq_le_sq' (b := 8 * coeff_abs_eq_zero_lem τ₀ * polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 τ₀) ^ 2) (by linarith [dg i, dg j])
        (by linarith [dg i, dg j])).trans_eq (by ring))
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => of i j
    rw [Finset.card_univ, ← hN, nsmul_eq_mul, nsmul_eq_mul] at this
    rw [det_norm_mem_lem_2, add_mul, one_mul]
    exact add_le_add (one_le_pow₀ d1) (le_trans this (le_of_eq (by ring)))
  beta_reduce
  rw [hκ τ u.1]
  generalize polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 τ₀) = D at *
  refine ⟨by positivity, ?_, le_trans ?_ (le_add_of_nonneg_left (by positivity))⟩
  · rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity), add_mul, mul_assoc κ]
    exact (mul_le_mul_of_nonneg_left d3 linear_recurrence_eq_lem_476.le).trans (le_add_of_nonneg_right (by positivity))
  · rw [mul_inv, mul_pow, mul_assoc, inv_pow D]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀' (by positivity)).2 (core_arithmetic_le_lem_3474.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by omega)) (by positivity)))) (by positivity)

theorem matrix_linear_eq_lem_7418 (matrix_linear_exists_lem_470 : IsCoreArithmeticExistsPred230) : matrix_linear_eq_lem_11002 := by
  intro ac matrix_linear_eq_lem_5780 g 𝔥 τ₀ h
  have l1 := MatrixLinearNs2372.matrix_linear_eq_lem_7998
  have h_mem_hyp_3248 : ∀ τ ∈ IsAbsExistsPred6 𝔥, IsSubmoduleEqPred8 τ (artinGaloisDef_132 τ) := fun τ u => (((l1 g).1 τ u.1).2.2.2.2 _).2 rfl
  have h0 : τ₀ ∈ IsAbsExistsPred6 𝔥 := ⟨h.1, _, h.2.2, (((l1 g).1 τ₀ h.1).2.2.2.2 _).2 rfl⟩
  have d := schemesCurvesDef_320 ac matrix_linear_exists_lem_470 h h0
  have K := card_eq_lem_12 (fun γ τ u => by
    rw [← ((ac g).1 γ τ).1, ← ((ac g).1 γ τ).2]; exact ((((ac g).2.2.2 _ ((ac g).2.1 γ)).2.2 τ u).2.2.1)) (PolynomialRingsNs300 𝔥)
  have hn : ∀ τ ∈ IsAbsExistsPred6 𝔥, core_arithmetic_eq_lem_134 τ τ₀ ≠ 0 := fun τ u => K.coeff_ne_zero_of_val_lem ⟨τ, u.1⟩ ⟨τ₀, h.1⟩
  have hh : Differentiable ℂ fun τ : Fin g → Fin g → ℂ => core_arithmetic_eq_lem_134 (of τ) τ₀ := by
    simp only [core_arithmetic_eq_lem_134, det_apply', Matrix.smul_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fun_prop
  have D : ArtinGaloisNs2300 𝔥 (fun δ : PolynomialRingsNs300 𝔥 => arithmeticAction δ.1.1) (fun δ τ => (den δ.1.1 τ).det * core_arithmetic_eq_lem_134 (arithmeticAction δ.1.1 τ) τ₀ * (core_arithmetic_eq_lem_134 τ τ₀)⁻¹)
      fun τ => (τ.map im).det / ‖core_arithmetic_eq_lem_134 τ τ₀‖ ^ 2 := by
    refine ⟨d.sp, d.ne, fun τ u => ⟨(d.mul τ u).1, fun γ => ⟨core_arithmetic_mem_lem_340 d γ u, fun δ => ⟨core_arithmetic_eq_lem_12912 d δ γ u, ?_⟩⟩⟩,
      fun γ => ⟨(DifferentiableOn.mul (d.artin_galois_prop_lem_1672 γ).1 (hh.comp_differentiableOn (differentiableOn_pi.2 fun p =>
        differentiableOn_pi.2 fun q => (d.artin_galois_prop_lem_1672 γ).2 p q))).mul (hh.differentiableOn.inv fun τ u => hn _ u), (d.artin_galois_prop_lem_1672 γ).2⟩,
      fun γ => (d.rat γ).imp fun φ ⟨ψ, u, v⟩ => ⟨ψ, u, fun τ w =>
        ((((l1 g).1 _ (core_arithmetic_mem_lem_340 d γ w).1).2.2.2.2 _).1 (v τ w _ (h_mem_hyp_3248 τ w))).symm⟩, fun γ τ u => ?_, nu_2 h.1,
      Set.Finite.subset (s := (MulAction.stabilizer (PolynomialRingsNs300 𝔥) (⟨τ₀, h.1⟩ : absDef_314 g) : Set (PolynomialRingsNs300 𝔥))) (K.fin ⟨τ₀, h.1⟩)
        fun δ u => Subtype.ext (u τ₀ h0),
      ⊤, inferInstance, fun γ _ => ⟨γ.1, γ.2, fun _ _ => rfl⟩⟩
    · obtain ⟨e1, e2⟩ := ((d.mul τ u).2 γ).2 δ
      have := hn _ (core_arithmetic_mem_lem_340 d γ u)
      beta_reduce at e1 e2 this ⊢
      rw [e1, e2]
      field_simp
    · have e := d.threeSiteGhzOrWittVar γ τ u
      have := norm_ne_zero_iff.2 (hn _ (core_arithmetic_mem_lem_340 d γ u))
      beta_reduce at e this ⊢
      rw [pow_one, pow_one] at e
      rw [← e, norm_mul, norm_mul, norm_inv]
      field_simp
  refine ⟨d, fun Γ W => ⟨fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨c1, c2⟩ := closed_iff_lem.1 c
    refine ⟨closed_iff_lem.2 ⟨c1, fun τ u v => (c2 τ u v).imp fun f w => ⟨?_, w.2⟩⟩,
      (matrix_le_lem_184 d c1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨k, f1, -, C, e, linear_recurrence_eq_lem_228⟩ := w.1
      refine ⟨f1, 1 + |C| * g.factorial ^ k, e + g * k, fun τ u => ?_⟩
      obtain ⟨t1, t2⟩ : 1 ≤ coeff_abs_eq_zero_lem τ ∧ ∀ i j, |artinGaloisDef_132 τ i j| ≤ coeff_abs_eq_zero_lem τ := MatrixLinearNs672.abs_le_lem_1718 (artinGaloisDef_132 τ)
      have p := u.1.2.det_pos
      have a : ‖f τ‖ ^ 2 * (τ.map im).det ^ (1 * k) ≤ C * coeff_abs_eq_zero_lem τ ^ e := linear_recurrence_eq_lem_228 τ u _ (h_mem_hyp_3248 τ u)
      have b := Matrix.det_le (abv := AbsoluteValue.abs) (A := (τ.map im)⁻¹) fun i j => t2 (.inr i) (.inl j)
      rw [det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin, nsmul_eq_mul] at b
      rw [one_mul, ← le_mul_inv_iff₀ (by positivity), ← inv_pow] at a
      have c : ‖f τ‖ ^ 2 ≤ |C| * coeff_abs_eq_zero_lem τ ^ e * (g.factorial * coeff_abs_eq_zero_lem τ ^ g) ^ k := a.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (pow_le_pow_left₀ (by positivity)
          ((le_abs_self _).trans b) k) (by positivity) (by positivity))
      rw [add_mul, one_mul]
      exact le_trans (b := 1 + ‖f τ‖ ^ 2) (by nlinarith [sq_nonneg (‖f τ‖ - 1), norm_nonneg (f τ)])
        (add_le_add (one_le_pow₀ t1) (c.trans_eq (by ring)))
    · obtain ⟨f, ⟨k, f1⟩, f2, linear_recurrence_eq_lem_228⟩ := c2 _ (core_arithmetic_mem_lem_340 d γ (c1 v)) n
      exact f2 ((f1.inv γ u τ (c1 v)).trans (mul_eq_zero_of_right _ (linear_recurrence_eq_lem_228 τ v)))
  obtain ⟨c1, c2⟩ := closed_iff_lem.1 ((matrix_linear_eq_lem_5780 g 𝔥 _ _ _ _ D Γ W).2 c)
  refine closed_iff_lem.2 ⟨c1, fun τ u v => ?_⟩
  obtain ⟨f, ⟨k, f1, f2, C, linear_recurrence_eq_lem_228⟩, abelianHeightsDef_260, complexAnalyticDef_38⟩ := c2 τ u v
  refine ⟨fun σ => f σ * (core_arithmetic_eq_lem_134 σ τ₀)⁻¹ ^ k, ⟨k, DifferentiableOn.mul f1 ((hh.differentiableOn.inv fun τ u => hn _ u).pow k),
    fun γ x σ y => ?_, C, 0, fun σ y _ _ => ?_⟩, mul_ne_zero abelianHeightsDef_260 (pow_ne_zero k (inv_ne_zero (hn τ u))),
    fun σ y => mul_eq_zero_of_left (complexAnalyticDef_38 σ y) _⟩
  · have e := f2 γ x σ y
    have := hn _ (core_arithmetic_mem_lem_340 d γ y)
    beta_reduce at e this ⊢
    rw [e, mul_pow, mul_pow, inv_pow (core_arithmetic_eq_lem_134 (arithmeticAction _ _) _)]
    field_simp
  · refine le_trans (le_of_eq ?_) ((linear_recurrence_eq_lem_228 σ y).trans_eq (by rw [pow_zero, mul_one]))
    beta_reduce
    rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
    ring

end MatrixLinearNs642.MatrixLinearNs588
