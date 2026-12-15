import Proofs.CoreArithmetic.PCoreArithmeticIffPart3
import Proofs.MatrixLinear.MatrixLinearNs2868TensorLiouvilleExists
import Proofs.SchemesCurves.CMatrixLinearNs2678

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.MatrixLinearNs2892
open Matrix Finset PureShimura PureShimura.L PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem)

theorem matrixMatrixDef_4 {F : Type} [Field F] {n N : ℕ} {L : MatrixMatrixSumStruct n} (u : IsUnit (matrix_linear_mem_lem_2370 L F).det) {s : Fin N → CoreArithmeticNs1920 N F}
    {E : Matrix (Fin N) (Fin n) F} {Y : Matrix (Fin n) (Fin N) F} (e : E * Y = 1) (h : ∀ x, E * ad L F x = cont_eq_lem_14 s (E *ᵥ x) * E) :
    E * (matrix_linear_mem_lem_2370 L F)⁻¹ * Eᵀ * (of fun i j => (s i * s j).trace) = 1 := by
  have matrix_le_lem_204 : ∀ v w, w ⬝ᵥ matrix_linear_mem_lem_2370 L F *ᵥ ((matrix_linear_mem_lem_2370 L F)⁻¹ * Eᵀ) *ᵥ v = (E *ᵥ w) ⬝ᵥ v := fun v w => by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ u, dotProduct_mulVec, vecMul_transpose]
  have az : ∀ v, ad L F (((matrix_linear_mem_lem_2370 L F)⁻¹ * Eᵀ) *ᵥ v) * (Y * E) = ad L F (((matrix_linear_mem_lem_2370 L F)⁻¹ * Eᵀ) *ᵥ v) := fun v => by
    have k : ∀ x, E *ᵥ x = 0 → ad L F (((matrix_linear_mem_lem_2370 L F)⁻¹ * Eᵀ) *ᵥ v) *ᵥ x = 0 := fun x hx =>
      eq_zero_of_mulVec_eq_zero u.ne_zero (funext fun i => by
        have := matrix_eq_lem_1636 (L := L) x (Pi.single i 1) (((matrix_linear_mem_lem_2370 L F)⁻¹ * Eᵀ) *ᵥ v)
        rw [matrix_le_lem_204, mulVec_mulVec, h, hx, core_arithmetic_eq_lem_11254, map_zero, Matrix.zero_mul, zero_mulVec, zero_dotProduct, matrix_eq_lem_1910, mulVec_neg,
          dotProduct_neg, neg_neg, single_one_dotProduct] at this
        exact this.symm)
    refine ext_iff_mulVec.2 fun x => ?_
    have := k (x - (Y * E) *ᵥ x) (by rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul, sub_self])
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
    exact this.symm
  have tr : ∀ a b, a ⬝ᵥ (of fun i j => (s i * s j).trace) *ᵥ b = (cont_eq_lem_14 s a * cont_eq_lem_14 s b).trace := fun a b => by
    simp only [cont_eq_lem_14, Matrix.sum_mul, Matrix.mul_sum, trace_sum, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      dotProduct, mulVec, of_apply, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  refine mul_eq_one_comm.1 (mvpoly_poly_coeff_eq_lem_76 fun a v => ?_)
  have matrix_linear_eq_lem_13958 : E *ᵥ Y *ᵥ a = a := by rw [mulVec_mulVec, e, one_mulVec]
  have m : ∀ x z, cont_eq_lem_14 s (E *ᵥ x) * cont_eq_lem_14 s (E *ᵥ z) = E * (ad L F x * ad L F z * Y) := fun x z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc _ E, h, Matrix.mul_assoc, Matrix.mul_assoc, e, mul_one]
  rw [← mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec v E, tr, one_mulVec, ← matrix_linear_eq_lem_13958, m, trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, az, ← matrix_linear_eq_lem_12614, matrix_le_lem_204]

theorem matrix_linear_eq_lem_7690 : IsSumEqPred50 := fun D K μ n c N A _ P φ 𝓔 re => by
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  obtain ⟨Y, e⟩ := matrix_eq_lem_28 re.lie.1
  refine ⟨?_, fun b j k => ?_⟩
  · rw [show (of fun i j => φ (P.c i * P.c j).trace) = of fun i j => ((P.c i).map φ * (P.c j).map φ).trace from
      Matrix.ext fun i j => by simp [Matrix.trace, mul_apply]]
    exact matrixMatrixDef_4 (det_ne_zero_lem_14 D.mem).isUnit e re.lie.2
  have a1 : (of fun i => P.mvpoly_poly_ideal_eq_zero_lem_10 [i] b).map φ * 𝓔 = of fun i => c.row [i] b := Matrix.ext fun i => congrFun (matrix_linear_eq_lem_6964 re [i] b)
  have a0 : P.l.map φ * 𝓔 = of (c.row []) := Matrix.ext fun i => congrFun (matrix_linear_eq_lem_6964 re [] i)
  have h1 : 𝓔ᵀ * ((of fun j => P.l b ᵥ* P.c j).map φ * 𝓔) =
      of fun p q => c.row [] b ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1)) := Matrix.ext fun p q => by
    have := congrFun (congrArg ((φ ∘ P.l b) ᵥ* ·) (re.lie.2 (Pi.single p 1))) q
    simp only [← vecMul_vecMul, (re.co b).2.2.1] at this
    refine Eq.trans ?_ (this.symm.trans ?_)
    · rw [← Matrix.mul_assoc]
      refine congrArg (fun r => (r ᵥ* 𝓔) q) (funext fun k => ?_)
      simp only [mul_apply, MatrixLinearNs1610.ad, cont_eq_lem_14, vecMul, dotProduct, Matrix.sum_apply, mul_sum, mulVec_single_one, map_sum, map_mul,
        map_apply, of_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, Function.comp_apply, col_apply]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    · change ∑ k, c.row [] b k * _ = ∑ k, c.row [] b k * _
      simp [ad, Pi.single_apply]
  have h2 : (of fun p q => c.row [] b ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1))) =
      𝓔ᵀ * (((of fun i => P.mvpoly_poly_ideal_eq_zero_lem_10 [i] b)ᵀ * P.l - P.lᵀ * of fun i => P.mvpoly_poly_ideal_eq_zero_lem_10 [i] b).map φ * 𝓔) := by
    simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, transpose_map, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      a0, a1, ← Matrix.mul_assoc 𝓔ᵀ, ← transpose_mul]
    ext p q
    have := μ.matrix_linear_le_of_matrix_lem_2 (Pi.single p 1) (Pi.single q 1) (c.t b)
    rw [c.ch, c.ch (Pi.single q 1) (μ.ξ _ _)] at this
    simp only [of_apply, coeff_sum_eq_lem_40, Matrix.sub_apply, mul_apply, transpose_apply, MatrixLinearNs44.row, List.foldr, mul_comm (c.δ _ _)]
    linear_combination this
  have can : ∀ t : CoreArithmeticNs1920 N μ.M, Yᵀ * (𝓔ᵀ * (t * 𝓔)) * Y = t := fun t => by
    rw [← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul, Matrix.mul_assoc, e, mul_one]
  refine (congrFun (congrFun ((can _).symm.trans ((congrArg (Yᵀ * · * Y) (h1.trans h2)).trans (can _))) j) k).trans (congrArg φ ?_)
  simp only [Matrix.sub_apply, mul_apply, transpose_apply, of_apply, sum_sub_distrib, mul_comm (P.mvpoly_poly_ideal_eq_zero_lem_10 _ b j)]

theorem matrix_linear_eq_lem_2486 (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (val_fld_3346 : F.PolynomialRingsNs1912) : IsSubmoduleMemPred20 := fun D W hk hγ z x hx => by
  obtain ⟨U, u, s, hs⟩ := IsMvpolyPolyCardExistsPred10 D 3 three_pos dvd_rfl
  obtain ⟨⟨U', matrix_linear_eq_of_matrix_lem_1332, hc, ht⟩, -⟩ := sp D
  have le := ((val_fld_3346 D U' _).2 (ht _ u.1.1).1).2.2 U _ u.1 fun y hy => s.ge hy.1
  obtain ⟨e, he⟩ := core_arithmetic_iff_lem_378 D
  have q : ∀ a : IsPolynomialRingsEqPred490 D.n ℚ, ad D.L ℂ (Rat.castHom ℂ ∘ a) *ᵥ x ∈ W := fun a => by
    obtain ⟨a, ha, k, hk', rfl⟩ := Submodule.mem_sup.1 (matrix_linear_eq_of_matrix_lem_1332.sup_eq_top.ge (Submodule.mem_top (x := a)))
    rw [show Rat.castHom ℂ ∘ (a + k) = Rat.castHom ℂ ∘ a + mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 k) from funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26], matrix_linear_eq_lem_7480, add_mulVec]
    refine W.add_mem ?_ (hk _ ((he _).1.2 ?_))
    · rw [← matrix_sum_eq_lem_132]
      refine Submodule.span_induction (p := fun A _ => A.map (Rat.castHom ℂ) *ᵥ x ∈ W) ?_ (by simp) (fun A B _ _ h1 h2 => ?_)
        (fun r A _ h => ?_) (hs a (le ha))
      · rintro _ ⟨γ, g, rfl⟩
        rw [← RingHom.mapMatrix_apply, map_sub, map_one, sub_mulVec, one_mulVec]
        exact W.sub_mem (hγ γ g x hx) hx
      · rw [Matrix.map_add _ (map_add _), add_mulVec]; exact W.add_mem h1 h2
      · rw [show (r • A).map (Rat.castHom ℂ) = (r : ℂ) • A.map (Rat.castHom ℂ) from Matrix.ext fun _ _ => by simp, smul_mulVec]
        exact W.smul_mem _ h
    · have : MatrixLinearNs650 D (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 k)) := fun y hy => by
        rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, show ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 k = 0 from (hc k).1 hk' y hy]
        exact funext fun _ => Complex.ofReal_zero
      rw [mulVec_mulVec, (he _).2.1, (he _).1.1 this, sum_eq_zero_lem_176, zero_mulVec]
  rw [pi_eq_sum_univ' z, sum_mem_lem_2116, Matrix.sum_mulVec]
  refine W.sum_mem fun i _ => ?_
  rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, show (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℂ) = Rat.castHom ℂ ∘ (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℚ) from
    funext fun j => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]]
  exact W.smul_mem _ (q _)

end PureShimuraBounds.C.MatrixLinearNs2892
