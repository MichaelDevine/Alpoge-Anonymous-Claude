import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearNs186
import Proofs.MatrixLinear.MatrixLinearNs1796MatrixLinearIff
import Proofs.CoreArithmetic.WittSubspaceNs1056AbelianHeights260

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.ArtinGaloisNs2390
open Matrix Complex Filter Topology PureShimura.L
open CoreArithmeticNs3762 (WittSubspaceNs8 Frame)

theorem computable_abs_exists_lem {F : Type} [Field F] {n : ℕ} {p : CoreArithmeticNs1920 n F} (h : p * p = p) :
    ∃ (A : Matrix (Fin p.rank) (Fin n) F) (B : Matrix (Fin n) (Fin p.rank) F), A * B = 1 ∧ B * A = p := by
  let V := LinearMap.range p.mulVecLin
  let b : Module.Basis (Fin p.rank) F V := Module.finBasis F V
  refine ⟨LinearMap.toMatrix (Pi.basisFun F _) b p.mulVecLin.rangeRestrict,
    LinearMap.toMatrix b (Pi.basisFun F _) V.subtype, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    refine LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext ?_
    show p *ᵥ p *ᵥ x = p *ᵥ x
    rw [mulVec_mulVec, h]
  · rw [← LinearMap.toMatrix_comp]; ext i j; simp
theorem artin_galois_eq_lem_7476 {F : Type} [Field F] {n : ℕ} {p : CoreArithmeticNs1920 n F} (h : p * p = p) : p.trace = p.rank := by
  obtain ⟨A, B, a, b⟩ := computable_abs_exists_lem h
  exact (congrArg trace b).symm.trans (by rw [trace_mul_comm, a]; simp)
variable {D : PolynomialRingsNs280}
theorem mvpolyPolySumDef_28 (x : IsPolynomialRingsEqPred490 D.n ℂ) : (ad D.L ℂ x)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = -(matrix_linear_mem_lem_2370 D.L ℂ * ad D.L ℂ x) := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_eq_lem_1636, neg_mulVec, dotProduct_neg, mulVec_mulVec]
theorem polynomial_rings_mem_of_separable_val_lem (x : IsPolynomialRingsEqPred490 D.n ℂ) : (ad D.L ℂ x).trace = 0 := by
  have u := (det_ne_zero_lem_14 (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => trace (M * (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹)) (mvpolyPolySumDef_28 x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u] at this
  linear_combination this / 2
theorem core_arithmetic_eq_lem_11622 (D : PolynomialRingsNs280) : (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).rank = matrixLinearDef_510 D.L D.y₀ ∧ (D.pm D.y₀).trace = (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).rank := by
  have t := artin_galois_eq_lem_7476 (ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_eq_zero_lem_112 (D := D) D.mem)
  have z : (D.artinGaloisDef_152 D.y₀).trace = 0 := polynomial_rings_mem_of_separable_val_lem _
  have c := D.mem.1
  have q : -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ := by rw [neg_mul, neg_mul, ← pow_three', c, neg_neg]
  have r : (-ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀).rank = (ad D.L ℝ D.y₀).rank :=
    (rank_mul_le_right _ _).antisymm ((congrArg rank q).ge.trans (rank_mul_le_left _ _))
  have s := artin_galois_eq_lem_7476 (p := -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀) (by rw [← mul_assoc, mul_neg, q])
  have s' : (D.artinGaloisDef_152 D.y₀ ^ 2).trace = -((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [r, neg_mul, trace_neg, neg_eq_iff_eq_neg] at s
    rw [PolynomialRingsNs280.artinGaloisDef_152, ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_994, ← map_pow, sq, ← ofReal_natCast, ← ofReal_neg, ← s]
    simp [trace, Matrix.mul_apply]
  have p : (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).trace = 2⁻¹ * ((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, trace_neg, trace_smul, trace_add, trace_smul, z, s']; simp
  refine ⟨?_, by rw [← t, p, PolynomialRingsNs280.pm, trace_smul, trace_sub, trace_smul, z, s']; simp⟩
  have : ((ad D.L ℝ D.y₀).rank : ℂ) = (2 * (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).rank : ℕ) := by push_cast; rw [← t, p]; ring
  rw [matrixLinearDef_510, Nat.cast_injective this]; omega
theorem cen {e : CoreArithmeticNs1920 D.n ℝ} (matrix_linear_eq_lem_2184 : MatrixLinearNs826.IsSubmoduleEqZeroPred6 D e) (v : IsPolynomialRingsEqPred490 D.n ℂ) (h : ad D.L ℂ v * D.artinGaloisDef_152 D.y₀ = 0) : e.map ofReal *ᵥ v = 0 := by
  have c := matrix_linear_eq_lem_2648 D.mem
  refine MatrixLinearNs826.MatrixLinearNs1796.polyIdealPrimeDef matrix_linear_eq_lem_2184 MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_1022 one_ne_zero (W := {v | ad D.L ℂ v * ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) = 0}) (fun Z w m => ?_) (fun w m => ?_) v h
  · have m : ad D.L ℂ w * ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) = 0 := m
    have k : ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) *ᵥ (mvpoly_poly_eq_lem_10 Z + ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) *ᵥ mvpoly_poly_eq_lem_10 Z) = 0 := by
      rw [mulVec_add, ComplexAnalyticNs6.WittSubspaceNs1056.convexMeasureDef_696 D.mem, add_neg_cancel]
    have e : ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) *ᵥ w = ad D.L ℂ (mvpoly_poly_eq_lem_10 Z + ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) *ᵥ mvpoly_poly_eq_lem_10 Z) *ᵥ w := by
      rw [matrix_linear_eq_lem_7480, add_mulVec, matrix_eq_lem_1910 (_ *ᵥ _) w, mulVec_mulVec, m]; simp
    replace k := congrArg (ad D.L ℂ) k
    rw [matrix_linear_eq_lem_4996, sum_eq_zero_lem_176, sub_eq_zero] at k
    show _ * _ = 0
    rw [e, matrix_linear_eq_lem_4996, sub_mul, mul_assoc, m, mul_assoc, ← k, ← mul_assoc, m]; simp
  · have m : ad D.L ℂ w * ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) = 0 := m
    have m' : ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) * ad D.L ℂ w = 0 := by
      have := congrArg (·ᵀ * matrix_linear_mem_lem_2370 D.L ℂ) m
      simp only [transpose_mul, mul_assoc, mvpolyPolySumDef_28, mul_neg, transpose_zero, zero_mul] at this
      rw [← mul_assoc, mvpolyPolySumDef_28, neg_mul, neg_neg, mul_assoc] at this
      exact ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 (R := ℂ) D.mem).isUnit).mul_right_eq_zero.1 this
    have : ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) *ᵥ w = 0 := matrix_linear_eq_zero_lem_210 D.mem (by rw [matrix_linear_eq_lem_4996, m, m', sub_zero])
    simp [this]

theorem matrix_linear_prop_of_matrix_lem (s0 : IsDetExistsPred34) (sq : IsMvpolyPolyExistsPred322) {N : ℕ} {A : Matrix (Fin N) (Fin D.n) ℂ} {B : Matrix (Fin D.n) (Fin N) ℂ} (matrixLinearDef_184 : A * B = 1)
    (l : ∀ x, B * A * ad D.L ℂ x = ad D.L ℂ ((B * A) *ᵥ x) ∧ ad D.L ℂ x * (B * A) = ad D.L ℂ ((B * A) *ᵥ x))
    (kl : (B * A)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * (B * A)) (IsNormNormLePred : ∀ x, MatrixLinearNs650 D x ↔ (B * A) *ᵥ x = 0)
    (id : ∀ v, ad D.L ℂ v * D.artinGaloisDef_152 D.y₀ = 0 → (B * A) *ᵥ v = 0) (mvpolyPolyMvpolyDef_202 : (B * A) *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = mvpoly_poly_eq_lem_10 D.y₀) :
    ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l), ∃ ν 𝒬 E₀, PolynomialRingsNs1658 s H ν 𝒬 ∧ ArtinGaloisNs1484 D s E₀ := by
  let c : Fin N → CoreArithmeticNs1920 N ℂ := fun i => A * ad D.L ℂ (B *ᵥ Pi.single i 1) * B
  have ae : A * (B * A) = A := by rw [← Matrix.mul_assoc, matrixLinearDef_184, Matrix.one_mul]
  have artin_galois_le_lem_2990 : B * A * B = B := by rw [Matrix.mul_assoc, matrixLinearDef_184, Matrix.mul_one]
  have hc : ∀ x, cont_eq_lem_14 c x = A * ad D.L ℂ (B *ᵥ x) * B := fun x => by
    have : B *ᵥ x = ∑ i, x i • B *ᵥ Pi.single i 1 := by
      ext j; simp [mulVec, dotProduct, mul_comm, Finset.sum_apply]
    rw [this, sum_mem_lem_2116, Matrix.mul_sum, Matrix.sum_mul]; simp only [matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul]; rfl
  have linear_recurrence_eq_lem_486 : ∀ x, A * ad D.L ℂ x * B * A = A * ad D.L ℂ x := fun x => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (l x).2, ← (l x).1, ← Matrix.mul_assoc, ae]
  have linear_recurrence_eq_lem_500 : ∀ x, cont_eq_lem_14 c (A *ᵥ x) = A * ad D.L ℂ x * B := fun x => by rw [hc, mulVec_mulVec, ← (l x).1, ← Matrix.mul_assoc, ae]
  have linear_recurrence_eq_lem_320 : ∀ x (M : CoreArithmeticNs1920 D.n ℂ), A * ad D.L ℂ x * B * (A * M * B) = A * (ad D.L ℂ x * M) * B := fun x M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, linear_recurrence_eq_lem_486, Matrix.mul_assoc A]
  have en : ∀ i k j, c i k j = (A *ᵥ ad D.L ℂ (B *ᵥ Pi.single i 1) *ᵥ B *ᵥ Pi.single j 1) k := fun i k j => by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
  have absSumDef_22 : ad D.L ℂ (-I • mvpoly_poly_eq_lem_10 D.y₀) = -I • D.artinGaloisDef_152 D.y₀ := matrix_linear_eq_zero_lem_1314 _ _
  have matrix_linear_eq_lem_2250 : cont_eq_lem_14 c (A *ᵥ (-I • mvpoly_poly_eq_lem_10 D.y₀)) ^ 3 = cont_eq_lem_14 c (A *ᵥ (-I • mvpoly_poly_eq_lem_10 D.y₀)) := by
    rw [linear_recurrence_eq_lem_500, pow_three, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_320, ← pow_three, absSumDef_22, smul_pow, PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_lem_2648 D.mem]
    congr 2; rw [smul_neg, ← neg_smul]; congr 1; rw [pow_three]; linear_combination I * I_mul_I
  obtain ⟨r, H, ν, g, st, det_eq_lem_344, convexMeasureDef_662, tac_step_4⟩ := s0 N c (A *ᵥ (-I • mvpoly_poly_eq_lem_10 D.y₀))
    ⟨fun i j k => by rw [en, en, matrix_eq_lem_1910, mulVec_neg]; rfl, fun i j => by
      rw [show ∑ k, c i k j • c k = cont_eq_lem_14 c _ from Finset.sum_congr rfl fun k _ => congrArg (· • c k) (en i k j), linear_recurrence_eq_lem_500, matrix_linear_eq_lem_4996,
        linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_320, Matrix.mul_sub, Matrix.sub_mul]⟩
    (fun d => by
      obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 d
      have e : (of fun i j => (c i * c j).trace) = Bᵀ * matrix_linear_mem_lem_2370 D.L ℂ * B := by
        ext i j
        rw [of_apply, linear_recurrence_eq_lem_320, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, (l _).2, mulVec_mulVec, artin_galois_le_lem_2990, ← matrix_linear_eq_lem_12614,
          mulVec_mulVec, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc]; rfl
      have := congrArg (Aᵀ *ᵥ ·) hx
      simp only [e, mulVec_mulVec, mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, kl, Matrix.mul_assoc, artin_galois_le_lem_2990, ← mulVec_mulVec] at this
      have := congrArg (A *ᵥ ·) (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) this)
      exact x0 (by simpa [matrixLinearDef_184] using this)) matrix_linear_eq_lem_2250
    (fun z hz => by
      rw [linear_recurrence_eq_lem_500, hc, linear_recurrence_eq_lem_320] at hz
      have := congrArg (B * · * A) hz
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (l _).1, mulVec_mulVec, artin_galois_le_lem_2990, Matrix.mul_assoc, Matrix.mul_assoc,
        (l _).2, mulVec_smul, mvpolyPolyMvpolyDef_202, absSumDef_22, Matrix.mul_smul, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero)] at this
      have := congrArg (A *ᵥ ·) (id _ this)
      simpa [matrixLinearDef_184, artin_galois_le_lem_2990, ae] using this)
  obtain ⟨𝒬, core_arithmetic_iff_lem_206⟩ := sq N r H st
  have d3 : ∀ i, -(H.wt i ⬝ᵥ ν) = -1 ∨ -(H.wt i ⬝ᵥ ν) = 0 ∨ -(H.wt i ⬝ᵥ ν) = 1 := fun i => by
    have := congrArg (g * ·) matrix_linear_eq_lem_2250
    simp only [pow_three] at this
    rw [← mul_assoc, tac_step_4, mul_assoc, ← mul_assoc g, tac_step_4, mul_assoc, tac_step_4, ← mul_assoc, ← mul_assoc, det_eq_lem_344.mul_left_inj,
      diagonal_mul_diagonal, diagonal_mul_diagonal] at this
    have := congrFun (diagonal_injective this) i
    generalize -(H.wt i ⬝ᵥ ν) = d at this ⊢
    have e : (d + 1) * d * (d - 1) = 0 := by
      have : d * d * d = d := by exact_mod_cast this
      linear_combination this
    simp only [mul_eq_zero] at e; omega
  let w : Fin N → Fin 3 := fun i => ⟨(1 - H.wt i ⬝ᵥ ν).toNat, by have := d3 i; omega⟩
  have hw : ∀ i, ((w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ ν := fun i => Int.toNat_of_nonneg (by have := d3 i; omega)
  let s : WittSubspaceNs8 := ⟨N, H.L, w, fun a b c h => by
    have := congrArg (· ⬝ᵥ ν) (H.matrixLinearDef_1292 a b c h)
    simp only [add_dotProduct] at this
    have := hw a; have := hw b; have := hw c; omega, _, (Fintype.equivFin _).symm⟩
  have gi : g * A * (B * g⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, matrixLinearDef_184, Matrix.one_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 det_eq_lem_344)]
  have polynomial_rings_eq_lem_4404 : B * g⁻¹ * (g * A) = B * A := by
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 det_eq_lem_344)]
  have matrixLinearDef_1292 : g * A * (-I • D.artinGaloisDef_152 D.y₀) = (diagonal fun a => ((w a : ℕ) : ℂ) - 1) * (g * A) := by
    rw [Matrix.mul_assoc, ← absSumDef_22, ← linear_recurrence_eq_lem_486, ← linear_recurrence_eq_lem_500, ← Matrix.mul_assoc, tac_step_4, Matrix.mul_assoc]
    congr 2; funext a
    have := congrArg (Int.cast : ℤ → ℂ) (hw a)
    push_cast at this ⊢
    rw [this]; ring
  have g1 : ∀ a, (g * A) a ᵥ* D.artinGaloisDef_152 D.y₀ = (I * (((w a : ℕ) : ℂ) - 1)) • (g * A) a := fun a => funext fun k => by
    have := congrFun (congrFun matrixLinearDef_1292 a) k
    rw [Matrix.mul_smul, diagonal_mul] at this
    have e : -I * ((g * A) a ᵥ* D.artinGaloisDef_152 D.y₀) k = _ := this
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination I * e + ((g * A) a ᵥ* D.artinGaloisDef_152 D.y₀) k * I_mul_I
  have g2 : ∀ a, (g * A) a ᵥ* D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = (if w a = 2 then (1 : ℂ) else 0) • (g * A) a ∧
      (g * A) a ᵥ* D.pm D.y₀ = (if w a = 0 then (1 : ℂ) else 0) • (g * A) a := fun a => by
    simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, Matrix.vecMul_neg, vecMul_smul, vecMul_add, vecMul_sub, pow_two, ← vecMul_vecMul, g1, smul_vecMul, smul_smul,
      ← add_smul, ← sub_smul, ← neg_smul]
    generalize w a = t
    constructor <;> congr 1 <;> fin_cases t <;> simp <;> norm_num
  have matrix_linear_eq_lem_13958 : B * A * D.artinGaloisDef_152 D.y₀ = D.artinGaloisDef_152 D.y₀ := by rw [PolynomialRingsNs280.artinGaloisDef_152, (l _).1, mvpolyPolyMvpolyDef_202]
  have m1 : (Fintype.card {a // w a = 0}) = (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).rank := by
    have e : g * A * D.pm D.y₀ = (diagonal fun a => if w a = 0 then (1 : ℂ) else 0) * (g * A) := by
      ext a k; rw [diagonal_mul]; exact congrFun (g2 a).2 k
    have := congrArg (fun M => trace (B * g⁻¹ * M)) e
    rw [← Matrix.mul_assoc, polynomial_rings_eq_lem_4404, trace_mul_comm (B * g⁻¹), Matrix.mul_assoc (diagonal _), gi, Matrix.mul_one, PolynomialRingsNs280.pm, mul_smul_comm,
      mul_sub, mul_smul_comm, pow_two, ← mul_assoc, matrix_linear_eq_lem_13958, ← pow_two, ← PolynomialRingsNs280.pm, (core_arithmetic_eq_lem_11622 D).2, trace_diagonal, Finset.sum_boole] at this
    rw [Fintype.card_subtype]; exact_mod_cast this.symm
  refine ⟨s, r, H, ν, 𝒬, g * A, ⟨⟨rfl, st, hw⟩, core_arithmetic_iff_lem_206⟩, m1.trans (core_arithmetic_eq_lem_11622 D).1, ⟨?_, fun x => ?_, fun x => ?_, ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩, matrixLinearDef_1292⟩
  · exact (rank_le_height _).antisymm (by simpa [gi] using rank_mul_le_left (g * A) (B * g⁻¹))
  · show g * A * _ = ad H.L ℂ ((g * A) *ᵥ x) * (g * A)
    rw [Matrix.mul_assoc, ← linear_recurrence_eq_lem_486, ← linear_recurrence_eq_lem_500, ← Matrix.mul_assoc, convexMeasureDef_662, mulVec_mulVec, Matrix.mul_assoc]
  · refine .trans ⟨fun h => ?_, fun h => ?_⟩ (IsNormNormLePred x).symm
    · have h : (g * A) *ᵥ x = 0 := h
      rw [← polynomial_rings_eq_lem_4404, ← mulVec_mulVec, h, mulVec_zero]
    · show (g * A) *ᵥ x = 0
      rw [← ae, ← Matrix.mul_assoc, ← mulVec_mulVec, h, mulVec_zero]
  · have e : B * g⁻¹ * (g * A * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := by
      rw [← Matrix.mul_assoc, polynomial_rings_eq_lem_4404, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, matrix_linear_eq_lem_13958]
    exact ((rank_mul_le_right _ _).antisymm ((congrArg rank e).ge.trans (rank_mul_le_right _ _))).trans m1.symm
  · exact (g2 a).1.trans (by rw [ite_eq_right h, zero_smul])
  · exact (g2 a).2.trans (by rw [ite_eq_left h, one_smul])

theorem matrix_linear_exists_lem_1506 (s0 : IsDetExistsPred34) (sq : IsMvpolyPolyExistsPred322) : IsCoreArithmeticExistsPred270 := fun D => by
  obtain ⟨e, matrix_linear_eq_lem_2184⟩ := MatrixLinearNs826.MatrixLinearNs1796.ex D
  have E := MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_eq_lem_10350 D e matrix_linear_eq_lem_2184
  have complexAnalyticDef_42 : e.map ofReal * e.map ofReal = e.map ofReal := by
    have := congrArg ofRealHom.mapMatrix E.1
    rwa [map_mul] at this
  obtain ⟨A, B, matrixLinearDef_184, poly_prop_of_coeff_lem_4⟩ := computable_abs_exists_lem complexAnalyticDef_42
  refine matrix_linear_prop_of_matrix_lem s0 sq matrixLinearDef_184 (by rw [poly_prop_of_coeff_lem_4]; exact E.2.1) (by rw [poly_prop_of_coeff_lem_4]; exact (MatrixLinearNs826.MatrixLinearNs1796.IsSumEqPred54 matrix_linear_eq_lem_2184).matrix_linear_mem_lem_2370) (fun x => ?_) (by rw [poly_prop_of_coeff_lem_4]; exact cen matrix_linear_eq_lem_2184)
    (by rw [poly_prop_of_coeff_lem_4]; exact MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_260 matrix_linear_eq_lem_2184 MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_1022)
  rw [poly_prop_of_coeff_lem_4]
  refine ⟨fun h => MatrixLinearNs826.MatrixLinearNs1796.polyIdealPrimeDef matrix_linear_eq_lem_2184 MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_1022 (neg_ne_zero.2 I_ne_zero) MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_1326
    (fun w m => m.self_of_nhdsWithin MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_1022) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (mvpoly_poly_eq_lem_10 z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩
  rw [PolynomialRingsNs280.artinGaloisDef_152, ← MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_260 matrix_linear_eq_lem_2184 hy, ← (E.2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]

end PureShimura.MatrixLinearNs2048.ArtinGaloisNs2390
