import Proofs.MatrixLinear.KMvpolyPolyTot
import Proofs.MatrixLinear.GTau2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.ArtinGaloisNs3102.K
open Matrix Polynomial PureShimura.L
open Lie (matrix_linear_le_of_matrix_lem_2 MatrixLinearNs34)
open NormedSpace (exp)
open PureShimura.CombinatoricsGraphNs1064.G Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P P' : Matrix ι ι ℂ}
def matrixLinearDef_28 (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => tau_2 (update (fun _ => 1) l x), fun x y => by ext; simp only [prod_mem_of_matrix_lem_12, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [prod_mem_of_matrix_lem_12, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg tau_2 (update_eq_self l _)).trans abelian_heights_eq_zero_lem_150) fun x y => .symm ((witt_subspace_eq_of_matrix_lem_78 _ _).trans (congrArg tau_2 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem core_arithmetic_eq_lem_13532 {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (matrixLinearDef_28 l x) (matrixLinearDef_28 l' y) :=
  (witt_subspace_eq_of_matrix_lem_78 _ _).trans (.trans (congrArg tau_2 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (witt_subspace_eq_of_matrix_lem_78 _ _).symm)
theorem sum_eq_of_matrix_lem_240 (x y : Matrix ι ι ℂ) : matrixDef_424 κ (x * y - y * x) = matrixDef_424 κ x * matrixDef_424 κ y - matrixDef_424 κ y * matrixDef_424 κ x := by
  change ∑ l, matrixLinearDef_28 l _ = (∑ l, matrixLinearDef_28 l x) * (∑ l, matrixLinearDef_28 l y) - (∑ l, matrixLinearDef_28 l y) * ∑ l, matrixLinearDef_28 l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, matrixLinearDef_28 l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (core_arithmetic_eq_lem_13532 h.symm x y),
    map_sub, map_mul, map_mul]
theorem sum_mem_of_matrix_lem_8 (x : Matrix ι ι ℂ) : exp (matrixDef_424 κ x) = rho κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, matrixLinearDef_28 l x) = tau_2 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, if_false]; exact abelian_heights_eq_zero_lem_150.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => core_arithmetic_eq_lem_13532 (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (matrixLinearDef_28 l x) = matrixLinearDef_28 l (exp x) from (NormedSpace.map_exp (matrixLinearDef_28 (ι := ι) l) (matrixLinearDef_28 l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (witt_subspace_eq_of_matrix_lem_78 _ _).trans (congrArg tau_2 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg tau_2 (funext fun l => if_pos (Finset.mem_univ l)))
theorem sum_prod_eq_lem_32 (a : κ → ι → ℂ) : (tau_2 fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [tau_2, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
theorem prod_eq_lem_540 (a : ι → ℂ) : rho κ (P * diagonal a * P') = rho κ P * diagonal (fun I => ∏ l, a (I l)) * rho κ P' := by
  rw [matrix_eq_lem_1748, matrix_eq_lem_1748, ← sum_prod_eq_lem_32 fun _ => a]; rfl
variable (u : P' * P = 1)
include u
theorem sum_eq_lem_918 : rho κ P' * rho κ P = 1 := by rw [← matrix_eq_lem_1748, u, abelian_heights_eq_zero_lem_150]
theorem sum_lt_lem_172 (a : ι → ℂ) : matrixDef_424 κ (P * diagonal a * P') = rho κ P * diagonal (fun I => ∑ l, a (I l)) * rho κ P' := by
  rw [← mul_one (matrixDef_424 κ _), ← sum_eq_lem_918 (mul_eq_one_comm.1 u), ← mul_assoc, ← matrix_lt_lem_54 (x := diagonal a) (by rw [mul_assoc, u, mul_one])]
  congr 2
  refine (Finset.sum_congr rfl fun l _ => (congrArg tau_2 (funext fun j => ?_)).trans (sum_prod_eq_lem_32 (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℂ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
end

variable {D : PolynomialRingsNs280} {x : IsPolynomialRingsEqPred490 D.n ℂ}
theorem core_arithmetic_eq_lem_11622 (a : ArtinGaloisNs2546 D.L x) : ((mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x)).rank : ℂ) = 2⁻¹ * (ad D.L ℂ x ^ 2).trace := by
  have u := (det_ne_zero_lem_14 (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹).trace) (matrix_linear_eq_lem_290 (L := D.L) x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, neg_mul, trace_neg, trace_transpose, trace_mul_cycle (matrix_linear_mem_lem_2370 D.L ℂ), nonsing_inv_mul _ u,
    one_mul, self_eq_neg] at this
  rw [← matrix_linear_eq_lem_9624 (matrix_linear_eq_zero_lem_112 a), mvpoly_poly_coeff_ne_zero_lem, trace_smul, trace_add, this, add_zero, smul_eq_mul]

theorem rep : IsPolynomialRingsEqPred18 := fun D μ a => by
  obtain ⟨G₀, S₀, f1, f2⟩ := computable_abs_exists_lem (matrix_linear_eq_zero_lem_112 a)
  generalize hk : (mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ μ)).rank = k at G₀ S₀ f1 f2
  obtain ⟨d, B, B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_eq_of_mvpoly_poly_lem (Submodule.span ℂ {w | ∃ x, ∃ G : Matrix (Fin k) (Fin D.n) ℂ, CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) μ x ∧
    G * ad D.L ℂ x = G ∧ w = matrix_det_deriv_eq_zero_lem G})
  have st : ∀ g ∈ MatrixLinearNs974 D.L, B * rho (Fin k) g * B' * B = B * rho (Fin k) g := fun g m => ext_iff_vecMul.2 fun w => by
    obtain ⟨-, ⟨g', m', e⟩, -⟩ := sum_eq_lem_2258 m
    rw [Matrix.mul_assoc, ← vecMul_vecMul w, ← vecMul_vecMul w]
    refine polynomial_rings_eq_lem_3516 _ ((Submodule.mem_comap (f := (rho (Fin k) g).vecMulLinear)).1 (Submodule.span_le.2 ?_ (polynomial_rings_eq_lem_4406 w)))
    rintro _ ⟨x, G, c, f, rfl⟩
    exact Submodule.subset_span ⟨_, G * g, c.trans ((sum_eq_lem_2258 m').2.2 x (abs_eq_lem_666 c a).1), by
      rw [(sum_eq_lem_2258 m').1.matrix_linear_eq_lem_11628 (mul_eq_one_comm.1 e), ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, e, Matrix.mul_one, f],
      matrix_eq_lem_2600 G g⟩
  have sd : ∀ y, B * matrixDef_424 (Fin k) (ad D.L ℂ y) * B' * B = B * matrixDef_424 (Fin k) (ad D.L ℂ y) := fun y => by
    have := matrix_eq_zero_lem_196 (G := B) (A := matrixDef_424 (Fin k) (ad D.L ℂ y)) (B := B' * B - 1) fun t => by
      rw [← map_smul, sum_mem_of_matrix_lem_8, ← matrix_linear_eq_zero_lem_1314, Matrix.mul_sub, ← Matrix.mul_assoc, st _ (matrix_linear_mem_lem_1596 _), Matrix.mul_one, sub_self]
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
  have cn : ∀ {M : CoreArithmeticNs1920 d ℂ} {M' : Matrix (Fin k → Fin D.n) (Fin k → Fin D.n) ℂ}, M * B = B * M' → M = B * M' * B' :=
    fun e => by rw [← e, Matrix.mul_assoc, mvpoly_poly_eq_lem_1986, mul_one]
  obtain ⟨R, r⟩ : ∃ R : CoreArithmeticNs1920 d (ArtinGaloisNs880.MatrixLinearNs2040 D.n ℂ), ∀ g, R.map (mvpoly_poly_eq_lem_1066 · g) = B * rho (Fin k) g * B' :=
    ⟨B.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)) * rho (Fin k) (of fun i j => .X (i, j) : CoreArithmeticNs1920 D.n (ArtinGaloisNs880.MatrixLinearNs2040 D.n ℂ)) *
      B'.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)), fun g => by
      refine (Matrix.map_mul (f := MvPolynomial.eval _)).trans ?_
      rw [Matrix.map_mul, mvpoly_poly_eq_lem_1212]
      congr 3 <;> ext <;> simp⟩
  obtain ⟨derivDef_48, r'⟩ : ∃ derivDef_48 : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 d ℂ, ∀ y, derivDef_48 y = B * matrixDef_424 (Fin k) (ad D.L ℂ y) * B' :=
    ⟨⟨⟨fun y => B * matrixDef_424 (Fin k) (ad D.L ℂ y) * B', fun y z => by rw [matrix_linear_eq_lem_7480, map_add, Matrix.mul_add, Matrix.add_mul]⟩, fun c y => by
      simp only [matrix_linear_eq_zero_lem_1314, map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl⟩, fun _ => rfl⟩
  refine ⟨k, d, R, derivDef_48, fun g m h => ?_, fun y z => ?_, fun y => ?_, fun P P' b c q h u m e w => ?_, spec.2 ?_, fun y c t s => ?_⟩
  · simp only [r, ← Matrix.mul_assoc, st g m, matrix_eq_lem_1748]
  · simp only [r', ← Matrix.mul_assoc, sd, matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_4996, sum_eq_of_matrix_lem_240, Matrix.mul_sub, Matrix.sub_mul]
  · rw [r, r', cn (cont_matrix_eq_lem_22 (sd y)), sum_mem_of_matrix_lem_8]
  · rw [r, r', cn (matrix_eq_lem_562 (st _ m) q), e, prod_eq_lem_540, matrix_linear_eq_lem_2862 (sum_eq_lem_918 u), sum_lt_lem_172 u, funext w]
  · have g : G₀ * mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ μ) = G₀ := by rw [← f2, ← Matrix.mul_assoc, f1, Matrix.one_mul]
    have e : G₀ * ad D.L ℂ μ = (1 : CoreArithmeticNs1920 k ℂ) * G₀ := by rw [Matrix.one_mul, ← g, Matrix.mul_assoc, matrix_linear_eq_lem_4892 a]
    have m := polynomial_rings_eq_lem_3516 (matrix_det_deriv_eq_zero_lem G₀) (Submodule.subset_span ⟨μ, G₀, .refl, e.trans G₀.one_mul, rfl⟩)
    refine ⟨matrix_det_deriv_eq_zero_lem G₀ ᵥ* B', fun z => ?_, ?_⟩
    · have := det_eq_of_matrix_lem_184 G₀ (fun _ => S₀) id
      rw [← m, ← vecMul_vecMul, z, zero_vecMul,    zero_vecMul, f1] at this
      exact zero_ne_one (this.trans det_one)
    rw [r', ← vecMul_vecMul, ← vecMul_vecMul,      vecMul_vecMul _ B', m, matrix_linear_eq_of_matrix_lem_80 e, smul_vecMul, trace_one, Fintype.card_fin]
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260⟩ := spec.1 s
  obtain ⟨P, P', v, u, e, v1⟩ := matrix_exists_lem_290 c
  obtain ⟨I, i⟩ := ne_iff.1 (show w ᵥ* B ᵥ* rho (Fin k) P ≠ 0 from fun z => polynomial_rings_lt_lem_158 (by
    rw [← vecMul_one w, ← mvpoly_poly_eq_lem_1986, ← Matrix.mul_one B, ← sum_eq_lem_918 (mul_eq_one_comm.1 u), ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, z,
      zero_vecMul, zero_vecMul]))
  have linear_recurrence_eq_lem_486 := congrFun (congrArg (· ᵥ* B ᵥ* rho (Fin k) P) abelianHeightsDef_260) I
  have linear_recurrence_eq_lem_476 : ∀ (z f : _ → ℂ), (z ᵥ* (rho (Fin k) P * diagonal f * rho (Fin k) P') ᵥ* rho (Fin k) P) I = (z ᵥ* rho (Fin k) P) I * f I := fun z f => by
    rw [vecMul_vecMul, mul_assoc, sum_eq_lem_918 u, mul_one, ← vecMul_vecMul, vecMul_diagonal]
  beta_reduce at linear_recurrence_eq_lem_486
  rw [vecMul_vecMul w, r', sd, e, sum_lt_lem_172 u, ← vecMul_vecMul w, linear_recurrence_eq_lem_476, smul_vecMul, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_comm,
    mul_left_inj' i] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 := (Finset.sum_eq_sum_iff_of_le (s := .univ) (f := fun l => v (I l)) (g := fun _ => 1) fun l _ => by have := v1 (I l); omega).1
    (Int.cast_injective (α := ℂ) (by simpa using linear_recurrence_eq_lem_486))
  obtain ⟨_, ⟨x, G, c', f, rfl⟩, z⟩ := Set.not_subset.1 (mt (Submodule.span_le (p := LinearMap.ker
    (rho (Fin k) (mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ y))).vecMulLinear)).2 fun l => i (by
      have := linear_recurrence_eq_lem_476 (w ᵥ* B) fun J => ∏ l, ((2 : ℂ)⁻¹ • ((fun i => (v i : ℂ)) ^ 2 + fun i => (v i : ℂ))) (J l)
      rw [← prod_eq_lem_540, show P * _ * P' = mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ y) from (map_smul (matrix_linear_le_lem_12 u) _ _).trans (by rw [map_add, map_pow, e]; rfl),
        show _ ᵥ* _ ᵥ* _ = 0 from l (polynomial_rings_eq_lem_4406 w), Finset.prod_eq_one fun l m => by norm_num [show v (I l) = 1 from linear_recurrence_eq_lem_500 l m],
        mul_one, zero_vecMul] at this
      exact this.symm))
  obtain ⟨J, j⟩ := ne_iff.1 (mt (matrix_eq_lem_2600 G _).trans z)
  obtain ⟨S, s⟩ := artinGaloisDef_56 (A := mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x)) (B := mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ y)) (by
    have := matrix_eq_lem_2322 (G.one_mul.trans f.symm)
    rw [mvpoly_poly_coeff_ne_zero_lem, one_pow, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, Matrix.one_mul] at this
    rw [Nat.cast_injective ((core_arithmetic_eq_lem_11622 c).trans (t ▸ (core_arithmetic_eq_lem_11622 a).symm)), hk, ← Fintype.card_fin k,
      ← rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 j.isUnit), this, Matrix.mul_assoc]
    generalize mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ x) * mvpoly_poly_coeff_ne_zero_lem (ad D.L ℂ y) = X
    rw [show (G * X).submatrix id J = G * (X * (1 : CoreArithmeticNs1920 D.n ℂ).submatrix id J) from Matrix.ext fun _ _ => by
      simp [Matrix.mul_apply, one_apply]]
    exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
  exact c'.trans (matrix_linear_eq_lem_3368 (abs_eq_lem_666 c' a).1 c ((abs_eq_lem_666 c' a).2.trans t.symm) s)

open MvPolynomial in
theorem IsSubmoduleIffPred : IsFinrankPrimeValExistsPred := fun D d R x x' l h => matrix_eq_lem_1236 fun j => by
  let Y : CoreArithmeticNs1920 d (MvPolynomial (Fin D.n) ℂ) := of fun a b => ∑ i, R (Pi.single i 1) a b • .X i
  have r : ∀ y a b, ∑ i, R (Pi.single i 1) a b * y i = R y a b := fun y a b => by
    rw [← congrArg (R · a b) (Finset.univ_sum_single y), map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_one (y i), ← smul_eq_mul (y i), Pi.single_smul', map_smul]; simp [mul_comm]
  have e : ∀ y, (MvPolynomial.eval y).mapMatrix Y = R y := fun y => Matrix.ext fun a b => by simp [Y, r]
  obtain ⟨τ, β, s, Q, i, f⟩ := matrix_linear_exists_lem_22 ℚ (Y ^ j).trace
  have t : ∀ y, (R y ^ j).trace = ∑ b ∈ s, β b * MvPolynomial.aeval y (Q b) := fun y => by
    rw [← e, ← map_pow, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, f]
    simp [MvPolynomial.aeval_def]
  rw [t, t]
  refine Finset.sum_congr rfl fun b m => congrArg _ (h _ fun a => MvPolynomial.ext _ _ fun ν => ?_)
  let v := (ad D.L ℚ a).map MvPolynomial.C *ᵥ (MvPolynomial.X : _ → MvPolynomial _ ℚ)
  let δ := ∑ i, (v i).map (algebraMap ℚ ℂ) • pderiv (R := ℂ) i
  have k : ∀ p, δ p = ∑ i, (v i).map (algebraMap ℚ ℂ) * pderiv i p := fun p =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := MvPolynomial _ ℂ) (M := MvPolynomial _ ℂ)) _ _) p).trans (Finset.sum_apply _ _ _)
  have := matrix_linear_eq_zero_of_matrix_lem_52 δ (Y := Y) (Z := (R fun i => a i).map MvPolynomial.C) (Matrix.ext fun p q => MvPolynomial.funext fun y => by
    refine .trans ?_ (congrFun₂ (show R (matrix_linear_le_of_matrix_lem_2 D.L ℂ (fun i => a i) y) = (MvPolynomial.eval y).mapMatrix _ by
      rw [l, map_sub, map_mul, map_mul, e]; congr 2 <;> ext <;> simp) p q)
    rw [← r, map_apply, show Y p q = _ from of_apply _ _ _, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, k, Fintype.sum_eq_single i fun _ h => by rw [pderiv_X_of_ne h.symm, mul_zero], pderiv_X_self, mul_one,
      MvPolynomial.smul_eval]
    exact congrArg _ (by simp [v, matrix_linear_le_of_matrix_lem_2, mulVec, dotProduct, ad, Matrix.sum_apply])) j
  rw [f, map_sum] at this
  refine linearIndependent_iff'.1 i s (fun b => (∑ i, pderiv i (Q b) * v i).coeff ν) (.trans (Finset.sum_congr rfl fun b _ => ?_)
    ((MvPolynomial.coeff_sum s _ ν).symm.trans (congrArg (·.coeff ν) this))) b m
  rw [Derivation.map_smul, k, MvPolynomial.coeff_smul, Algebra.smul_def, mul_comm, ← MvPolynomial.coeff_map, map_sum]
  exact congrArg (fun P : MvPolynomial _ ℂ => β b * P.coeff ν) (Finset.sum_congr rfl fun i _ => by rw [map_mul, pderiv_map, mul_comm])

end PureShimura.ArtinGaloisNs3102.K
