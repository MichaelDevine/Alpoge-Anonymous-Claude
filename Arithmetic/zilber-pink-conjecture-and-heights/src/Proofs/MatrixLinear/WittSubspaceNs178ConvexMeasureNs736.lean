import Proofs.MatrixLinear.WittSubspaceNs178SubmoduleExists18

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.WittSubspaceNs178
open PureShimura Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740.A PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332 Function
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 deriv_eq_zero_lem coreArithmeticDef_224)
open CoreArithmeticNs3740 (matrixMatrixDef_106 CoreArithmeticStepNs2 ConvexMeasureCellNs8 ArtinGaloisStruct496)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 polynomial_rings_mem_lem_578)
variable {D : PolynomialRingsNs280} {m : ℕ} {E : Fin m → PolynomialRingsNs280} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {x : ∀ j, IsPolynomialRingsEqPred490 (E j).n ℝ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {γ : matrixLinearDef_768 D.n} {g : ∀ j, matrixLinearDef_768 (E j).n} {N d : ℕ}
variable (ι) in
def ConvexMeasureNs736 (x : ∀ j, IsPolynomialRingsEqPred490 (E j).n ℝ) : IsPolynomialRingsEqPred490 D.n ℝ := ∑ j, submoduleMatrixMatrixDef_2 (ι j) *ᵥ x j
variable (D E π ι) in
structure ArtinGaloisNs78 : Prop where
  s : ∀ j, IsPolynomialRingsNeZeroPred (E j)
  h : ∀ j, D.Hom (E j) (π j)
  o : ∀ j, π j * ι j = 1
  z : ∀ i j, i ≠ j → π i * ι j = 0
  p : ∀ y ∈ D.X, ∑ j, submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y = y
  b : ∀ j, (E j).y₀ = submoduleMatrixMatrixDef_2 (π j) *ᵥ D.y₀
namespace ArtinGaloisNs78
variable (c : ArtinGaloisNs78 D E π ι)
include c
theorem o' (j) : submoduleMatrixMatrixDef_2 (π j) * submoduleMatrixMatrixDef_2 (ι j) = 1 := by rw [← matrix_eq_lem_2850, c.o, matrix_eq_lem_870]
theorem z' (i j) (e : i ≠ j) : submoduleMatrixMatrixDef_2 (π i) * submoduleMatrixMatrixDef_2 (ι j) = 0 := by rw [← matrix_eq_lem_2850, c.z i j e]; exact Matrix.map_zero _ Rat.cast_zero
theorem polynomial_rings_eq_lem_3520 (i) : submoduleMatrixMatrixDef_2 (π i) *ᵥ ConvexMeasureNs736 ι x = x i := matrix_det_sum_mem_lem_4 (π := fun j => submoduleMatrixMatrixDef_2 (π j)) (ι := fun j => submoduleMatrixMatrixDef_2 (ι j)) c.o' c.z' x i
theorem polynomialRingsDef_1072 (hy : y ∈ D.X) (φ : ℝ →ₗ[ℚ] ℚ) : ∑ j, ι j *ᵥ π j *ᵥ (φ ∘ y) = φ ∘ y := by
  simp only [← matrix_iff_lem_134]
  exact (map_sum (φ.compLeft (Fin D.n)) _ _).symm.trans (congrArg (φ ∘ ·) (c.p y hy))
theorem linear_recurrence_eq_lem_500 (j x) : ad D.L ℚ x * ι j = ι j * ad (E j).L ℚ (π j *ᵥ x) := by
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ : ∃ G : MatrixLinearNs1520 D.n, D.y₀ ∈ matrixLinearDef_666 G ∧ (∀ x, ∀ v ∈ G, ad D.L ℚ x *ᵥ v ∈ G) ∧ ∀ v ∈ G, ∑ j, ι j *ᵥ π j *ᵥ v = v := by
    have a : MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolySumDef D ≤ matrixLinearDef_666 (sInf {U | ∀ y ∈ D.X, y ∈ matrixLinearDef_666 U}) := Submodule.span_le.2 fun y m => submodule_iff_lem_170.2 fun _ k => k y m
    have b : ∀ V, (∀ y ∈ D.X, y ∈ matrixLinearDef_666 V) → sInf {U | ∀ y ∈ D.X, y ∈ matrixLinearDef_666 U} ≤ V := fun _ k => sInf_le k
    exact ⟨_, a (Submodule.subset_span mvpoly_poly_coeff_le_lem_62), fun x _ w => Submodule.mem_comap.1 (b (Submodule.comap (ad D.L ℚ x).mulVecLin _) (fun y m =>
      submodule_matrix_iff_lem_6.2 (by rw [← matrix_eq_lem_2154]; exact a (MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolyIdealDef_2 _ (Submodule.subset_span m)))) w), fun v m =>
      (LinearMap.sum_apply _ (fun j => (ι j).mulVecLin ∘ₗ (π j).mulVecLin) v).symm.trans (b (LinearMap.eqLocus _ .id)
        (fun y t => matrix_linear_iff_lem_1258.2 fun φ => (LinearMap.sum_apply _ _ _).trans (c.polynomialRingsDef_1072 t φ)) m)⟩
  have linear_recurrence_eq_lem_486 : ∀ x, ∀ v ∈ G, (∀ i, i ≠ j → ad (E i).L ℚ (π i *ᵥ x) *ᵥ π i *ᵥ v = 0) →
      ad D.L ℚ x *ᵥ v = ι j *ᵥ ad (E j).L ℚ (π j *ᵥ x) *ᵥ π j *ᵥ v := fun x v m t => by
    rw [← coreArithmeticDef_2204 _ (g2 x v m), Finset.sum_eq_single j (fun i _ e => by rw [← matrix_linear_eq_zero_lem_964 ((c.h i).1 x).symm, t i e, mulVec_zero]) (by simp),
      matrix_linear_eq_zero_lem_964 ((c.h j).1 x).symm]
  have sum_mem_lem_736 : ∀ v, π j *ᵥ ι j *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o, one_mulVec]
  have core_arithmetic_eq_of_matrix_lem_184 : ∀ i, i ≠ j → ∀ v, π i *ᵥ ι j *ᵥ v = 0 := fun i e v => by rw [mulVec_mulVec, c.z i j e, zero_mulVec]
  have t : G.map (π j).mulVecLin = ⊤ := ((c.s j).2 _ (by
    rintro u _ ⟨v, m, rfl⟩
    exact ⟨_, g2 (ι j *ᵥ u) v m, (matrix_linear_eq_zero_lem_964 ((c.h j).1 _).symm v).symm.trans (by rw [sum_mem_lem_736]; rfl)⟩)).resolve_left fun e => (c.s j).1 (by
      have : (E j).y₀ ∈ matrixLinearDef_666 (G.map (π j).mulVecLin) := by rw [submodule_mem_lem_98, c.b j]; exact ⟨_, g1, rfl⟩
      rw [e] at this
      exact (submodule_iff_lem_198 (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this)
  have matrix_linear_le_of_matrix_lem_2 : ∀ u w, ι j *ᵥ ad (E j).L ℚ u *ᵥ w ∈ G := fun u w => by
    obtain ⟨v, m, rfl⟩ := t.ge (Submodule.mem_top (x := w))
    have := g2 (ι j *ᵥ u) v m
    rwa [linear_recurrence_eq_lem_486 _ v m fun i e => by rw [core_arithmetic_eq_of_matrix_lem_184 i e, sum_eq_zero_lem_176, zero_mulVec], sum_mem_lem_736] at this
  have submoduleDef_184 : ∀ v, ι j *ᵥ v ∈ G := fun v => ((c.s j).2 (G.comap (ι j).mulVecLin) fun u w _ => matrix_linear_le_of_matrix_lem_2 u w).elim (fun e => by
    rw [matrix_linear_eq_zero_lem_210 (E j).mem (x := v) (mulVec_injective (funext fun w => ((Submodule.mem_bot ℚ).1 (e.le (matrix_linear_le_of_matrix_lem_2 v w))).trans
      (zero_mulVec w).symm)), mulVec_zero]
    exact zero_mem _) fun e => e.ge trivial
  exact mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, linear_recurrence_eq_lem_486 x _ (submoduleDef_184 v) fun i e => by rw [core_arithmetic_eq_of_matrix_lem_184 i e, mulVec_zero], sum_mem_lem_736])
theorem matrix_linear_eq_lem_1882 (j x) : ad D.L ℝ x * submoduleMatrixMatrixDef_2 (ι j) = submoduleMatrixMatrixDef_2 (ι j) * ad (E j).L ℝ (submoduleMatrixMatrixDef_2 (π j) *ᵥ x) :=
  (submodule_iff_lem_198 (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (submoduleMatrixMatrixDef_2 (ι j)) ∘ₗ matrixDef_478 D.L ℝ)
    (mulLinearMap ℝ (submoduleMatrixMatrixDef_2 (ι j)) ∘ₗ matrixDef_478 (E j).L ℝ ∘ₗ (submoduleMatrixMatrixDef_2 (π j)).mulVecLin))).2 (fun x _ =>
      show ad D.L ℝ _ * submoduleMatrixMatrixDef_2 (ι j) = submoduleMatrixMatrixDef_2 (ι j) * ad (E j).L ℝ (submoduleMatrixMatrixDef_2 (π j) *ᵥ _) by rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, c.linear_recurrence_eq_lem_500]) matrix_linear_mem_lem_2534
theorem IsCoreArithmeticEqPred (hy : y ∈ D.X) (j) : MatrixLinearNs2500 (E j) D (submoduleMatrixMatrixDef_2 (ι j)) (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y) 1 := by
  have sum_mem_lem_736 : ∀ v, submoduleMatrixMatrixDef_2 (π j) *ᵥ submoduleMatrixMatrixDef_2 (ι j) *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o', one_mulVec]
  have a : ∀ x, ad D.L ℝ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ x) * submoduleMatrixMatrixDef_2 (ι j) = submoduleMatrixMatrixDef_2 (ι j) * ad (E j).L ℝ x := fun x => by rw [c.matrix_linear_eq_lem_1882, sum_mem_lem_736]
  have b : ad D.L ℝ (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y) * submoduleMatrixMatrixDef_2 (ι j) = 0 := by rw [c.matrix_linear_eq_lem_1882, mulVec_sub, sum_mem_lem_736, sub_self, sum_eq_zero_lem_176, Matrix.mul_zero]
  refine ⟨a, b, fun x hx => ?_, LeftInverse.injective (g := (submoduleMatrixMatrixDef_2 (π j)).mulVec) sum_mem_lem_736, mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [one_smul, matrix_linear_eq_lem_12614, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, linear_recurrence_eq_lem_320 (c.matrix_linear_eq_lem_1882 j) u,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, a, Matrix.mul_assoc, ← Matrix.mul_assoc (submoduleMatrixMatrixDef_2 (π j)), c.o', Matrix.one_mul]⟩
  obtain ⟨v, -, rfl, -⟩ := ((mvpolyPolySumDef (E j)).2.2.2.2 _ (artinGaloisDef_8 (c.h j) hy)).2.2.1 x hx
  have e1 : NormedSpace.exp (ad D.L ℝ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ v)) * submoduleMatrixMatrixDef_2 (ι j) = submoduleMatrixMatrixDef_2 (ι j) * NormedSpace.exp (ad (E j).L ℝ v) :=
    submodule_mem_lem (MatrixLinearNs442 (submoduleMatrixMatrixDef_2 (ι j))) (A := ad D.L ℝ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ v)) (B := ad (E j).L ℝ v) (a v)
  have e0 : ad D.L ℝ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ v) *ᵥ (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y) = 0 := by
    rw [matrix_eq_lem_1910, mulVec_mulVec v, b, zero_mulVec, neg_zero]
  have e2 : _ * _ = _ * _ := submodule_mem_lem (MatrixLinearNs442 (replicateCol (Fin 1) (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y))) (A := ad D.L ℝ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ v))
    (B := 0) (show _ * _ = _ * _ from Matrix.ext fun i _ => (congrFun e0 i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at e2
  replace e2 : NormedSpace.exp (ad D.L ℝ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ v)) *ᵥ (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y) = y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y :=
    funext fun i => congrFun (congrFun e2 i) 0
  rw [← matrix_linear_eq_zero_lem_964 e1, ← e2, ← mulVec_add, add_sub_cancel]
  exact (closed_abs_eq_lem_4 (matrix_linear_mem_lem_1518 _)).2 y hy
theorem matrix_linear_eq_lem_3708 (j t) : ConvexMeasureNs736 ι (update x j t) = submoduleMatrixMatrixDef_2 (ι j) *ᵥ t + (ConvexMeasureNs736 ι x - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ ConvexMeasureNs736 ι x) := by
  rw [c.polynomial_rings_eq_lem_3520, ConvexMeasureNs736, ConvexMeasureNs736, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self,
    add_sub_cancel_left]
  exact congrArg _ (Finset.sum_congr rfl fun i m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem matrix_linear_mem_lem_2048 (h : ∀ j, x j ∈ (E j).X) : ConvexMeasureNs736 ι x ∈ D.X := propIndicator (P := fun u => ConvexMeasureNs736 ι u ∈ D.X) (x₀ := fun j => submoduleMatrixMatrixDef_2 (π j) *ᵥ D.y₀)
  ((congrArg (· ∈ D.X) (c.p _ mvpoly_poly_coeff_le_lem_62)).mpr mvpoly_poly_coeff_le_lem_62) fun y j m => (congrArg (· ∈ D.X) (c.matrix_linear_eq_lem_3708 j _)).mpr ((c.IsCoreArithmeticEqPred m j).mem _ (h j))
theorem matrix_linear_eq_lem_5134 (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) (r : ∀ j, matrixMatrixDef_106 (g j) * π j = π j * matrixMatrixDef_106 γ) (hy : y ∈ D.X) :
    arithmeticAction γ y = ConvexMeasureNs736 ι fun j => arithmeticAction (g j) (submoduleMatrixMatrixDef_2 (π j) *ᵥ y) :=
  (c.p _ (polynomial_rings_mem_lem_578 a hy)).symm.trans (Finset.sum_congr rfl fun j _ => congrArg _ (matrix_linear_eq_lem_9546 (r j) y).symm)
theorem prod_eq_lem_448 (r : ∀ j, matrixMatrixDef_106 (g j) * π j = π j * matrixMatrixDef_106 γ) (hy : y ∈ D.X) :
    D.detDef_26 (IsAbsPropPred2 D γ) y = ∏ j, (E j).detDef_26 (IsAbsPropPred2 (E j) (g j)) (submoduleMatrixMatrixDef_2 (π j) *ᵥ y) := by
  have pl : ∀ j, (E j).mvpoly_poly_coeff_ne_zero_lem (E j).y₀ * (submoduleMatrixMatrixDef_2 (π j)).map ofReal = (submoduleMatrixMatrixDef_2 (π j)).map ofReal * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := fun j => by
    rw [c.b j]; exact matrix_linear_eq_lem_8968 (c.h j) _
  have t : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = D.artinGaloisDef_152 D.y₀ * -((2 : ℂ)⁻¹ • (I • 1 + D.artinGaloisDef_152 D.y₀)) := by
    rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, mul_one, sq]
  generalize -((2 : ℂ)⁻¹ • (I • 1 + D.artinGaloisDef_152 D.y₀)) = T at t
  refine det_prod_eq_of_matrix_sum_lem (π := fun j => (submoduleMatrixMatrixDef_2 (π j)).map ofReal) (ι := fun j => (submoduleMatrixMatrixDef_2 (ι j)).map ofReal) (Y := D.artinGaloisDef_152 D.y₀)
    (T := T * (IsAbsPropPred2 D γ * D.e2 (D.co D.y₀ y) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) - T)
    (fun j => (matrix_eq_lem_2202 _ _).symm.trans (by rw [c.o']; exact Matrix.map_one _ ofReal_zero ofReal_one))
    (fun i j e => (matrix_eq_lem_2202 _ _).symm.trans (by rw [c.z' i j e]; exact Matrix.map_zero _ ofReal_zero))
    (fun j => matrix_eq_lem_650 (linear_recurrence_eq_lem_226 (linear_recurrence_eq_lem_226 (linear_recurrence_eq_lem_226 (pl j) (matrix_linear_ne_zero_lem_512 (r j))) (by rw [c.b j, matrix_linear_eq_lem_10524 (c.h j) mvpoly_poly_coeff_le_lem_62 hy]; exact matrix_linear_eq_lem_6442 (c.h j) _)) (pl j))
      (matrix_eq_lem_2072 matrix_linear_eq_lem_12524 (pl j))) (by rw [mul_sub, ← mul_assoc (D.artinGaloisDef_152 _), ← t]; noncomm_ring) ?_
  simp only [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, ← matrix_eq_lem_2202]
  refine (map_sum ofRealHom.mapMatrix _ _).symm.trans (congrArg (Matrix.map · ofReal) ?_)
  exact (Finset.sum_congr rfl fun j _ => by rw [linear_recurrence_eq_lem_320 (c.matrix_linear_eq_lem_1882 j), complex_analytic_eq_of_mvpoly_poly_lem_2 (c.h j)]).trans ((sum_mem_lem_2116 _ _).symm.trans (congrArg _ (c.p _ mvpoly_poly_coeff_le_lem_62)))
theorem mvpoly_poly_deriv_eq_lem_36 : ∑ j, deriv_eq_zero_lem (E j) ≤ deriv_eq_zero_lem D := (Nat.le_div_iff_mul_le two_pos).2 (by
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _).trans (sum_le_of_matrix_lem_50 (π := fun j => submoduleMatrixMatrixDef_2 (π j)) (ι := fun j => submoduleMatrixMatrixDef_2 (ι j))
    c.o' c.z' fun j => (c.matrix_linear_eq_lem_1882 j _).trans (by rw [← c.b j])))
theorem combinatorics_graph_le_lem_680 : m ≤ D.n := by
  simpa using (Finset.card_nsmul_le_sum _ _ 1 fun j _ => (MatrixLinearNs1676.MatrixLinearNs2118.matrix_linear_exists_lem_866 (c.s j)).elim fun _ e => by omega).trans
    (c.mvpoly_poly_deriv_eq_lem_36.trans MatrixLinearNs1676.MatrixLinearNs2118.finrank_submodule_le_lem_8)
theorem polynomial_rings_eq_lem_898 (h : ∀ j, (E j).CombinatoricsGraphNs366 (x j)) : D.CombinatoricsGraphNs366 (ConvexMeasureNs736 ι x) := (submodule_exists_lem_18 (c.matrix_linear_mem_lem_2048 fun j => (h j).1)).2 fun φ ψ => by
  rw [← c.polynomialRingsDef_1072 (c.matrix_linear_mem_lem_2048 fun j => (h j).1) ψ, mulVec_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [matrix_linear_eq_zero_lem_964 (c.linear_recurrence_eq_lem_500 j _), ← matrix_iff_lem_134, ← matrix_iff_lem_134, c.polynomial_rings_eq_lem_3520, (submodule_exists_lem_18 (h j).1).1 (h j), mulVec_zero]
variable (hd : ∀ j a b, (d : ℚ) * π j a b ∈ (⊥ : Subring ℚ)) (hd' : ∀ j a b, (d : ℚ) * ι j a b ∈ (⊥ : Subring ℚ))
include hd hd'
theorem deriv_norm_integral_le_lem_2 (t : 3 ∣ N) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (N * (d * d))) (j) : ∃ g ∈ (E j).core_arithmetic_eq_of_matrix_lem_476 N, matrixMatrixDef_106 g * π j = π j * matrixMatrixDef_106 γ :=
  (IsAbelianHeightsEqZeroPred14 (c.o j) (fun x => by rw [c.linear_recurrence_eq_lem_500, mulVec_mulVec, c.o, one_mulVec]) (hd j) (hd' j) (fun γ A a _ e x hx => by
    have := artinGaloisDef_8 (c.h j) (polynomial_rings_mem_lem_578 a (c.matrix_linear_mem_lem_2048 (matrix_eq_lem_724 (X := fun i => (E i).X) (fun i => mvpoly_poly_coeff_le_lem_62) hx)))
    rwa [show submoduleMatrixMatrixDef_2 (π j) *ᵥ arithmeticAction γ _ = _ from (matrix_linear_eq_zero_lem_964 (show submoduleMatrixMatrixDef_2 A * submoduleMatrixMatrixDef_2 (π j) = submoduleMatrixMatrixDef_2 (π j) * artinGaloisDef_1108 ℝ γ by
      rw [← matrixLinearDef_906, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, e]) _).symm, c.polynomial_rings_eq_lem_3520, update_self] at this) h
    (MatrixLinearNs1676.CoreArithmeticNs1196.matrix_linear_eq_lem_7170 (t.mul_right _) h _ fun z => by
      rw [Matrix.mul_assoc, (c.h j).1, ← Matrix.mul_assoc, ← c.linear_recurrence_eq_lem_500, Matrix.mul_assoc]).symm).imp fun _ u => ⟨u.1, u.2.2⟩
theorem up (h : ∀ j, g j ∈ (E j).core_arithmetic_eq_of_matrix_lem_476 (N * (d * d))) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ∀ j, matrixMatrixDef_106 (g j) * π j = π j * matrixMatrixDef_106 γ := by
  have k : ∀ g : ∀ j, matrixLinearDef_768 (E j).n, (∀ j, g j ∈ (E j).core_arithmetic_eq_of_matrix_lem_476 (N * (d * d))) → ∃ A, (∀ j, matrixMatrixDef_106 (g j) * π j = π j * A) ∧
      (1 - ∑ j, ι j * π j) * A = 1 - ∑ j, ι j * π j ∧ D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g h => by
    have l : ∀ i, matrixMatrixDef_106 (g i) * π i = π i * (1 + ∑ j, ι j * ((matrixMatrixDef_106 (g j) - 1) * π j)) := fun i => by
      rw [Matrix.mul_add, sum_eq_lem_1020 c.o c.z, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    refine ⟨_, l, (core_arithmetic_exists_lem_182 c.o c.z _ _).trans (mul_one _), ⟨fun x => matrix_eq_lem_2638 (π := π) (ι := ι) (fun i => ?_) ?_, fun y hy => ?_⟩, fun a b => ?_⟩
    · rw [← linear_recurrence_eq_lem_226 (l i) ((c.h i).1 x).symm, ← linear_recurrence_eq_lem_226 ((c.h i).1 _).symm (l i), ← matrix_linear_eq_zero_lem_964 (l i)]
      exact congrArg (· * π i) (matrix_linear_eq_lem_11240 (la (h i)) _)
    · rw [← mul_assoc, core_arithmetic_exists_lem_182 c.o c.z, mul_one, mul_add (ad D.L ℚ _), Finset.mul_sum]
      simp only [← Matrix.mul_assoc (ad D.L ℚ _), c.linear_recurrence_eq_lem_500, Matrix.mul_assoc (ι _)]
      rw [core_arithmetic_exists_lem_182 c.o c.z, mul_one, add_mulVec, one_mulVec, sum_mulVec, matrix_linear_eq_lem_7480, sum_mem_lem_2116]
      simp only [← mulVec_mulVec, fun j => linear_recurrence_eq_lem_320 (c.linear_recurrence_eq_lem_500 j)]
      rw [core_arithmetic_exists_lem_182 c.o c.z]
    · have e : ∀ j, (Rat.castHom ℝ).mapMatrix (ι j * ((matrixMatrixDef_106 (g j) - 1) * π j)) = submoduleMatrixMatrixDef_2 (ι j) * ((artinGaloisDef_1108 ℝ (g j) - 1) * submoduleMatrixMatrixDef_2 (π j)) := fun j =>
        (matrix_eq_lem_2850 _ _).trans (by
          rw [matrix_eq_lem_2850, show submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 (g j) - 1) = _ from (map_sub (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg₂ _ (matrixLinearDef_906 _) matrix_eq_lem_870)])
      change (Rat.castHom ℝ).mapMatrix _ *ᵥ y ∈ _
      simp only [map_add, map_one, map_sum, e, add_mulVec, one_mulVec, sum_mulVec, ← mulVec_mulVec, sub_mulVec, mulVec_sub,
        Finset.sum_sub_distrib, c.p y hy, add_sub_cancel]
      exact c.matrix_linear_mem_lem_2048 fun j => polynomial_rings_mem_lem_578 (la (h j)) (artinGaloisDef_8 (c.h j) hy)
    choose t e using fun j => matrix_linear_eq_of_matrix_lem_522 (hd' j) (hd j) (core_arithmetic_mem_lem_1012 (h j)) a b
    exact ⟨∑ j, t j, by simp only [add_sub_cancel_left, Matrix.sum_apply, e, Int.cast_sum, Finset.mul_sum]⟩
  obtain ⟨A, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := k g h
  obtain ⟨A', r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := k (fun j => (g j)⁻¹) fun j => inv_mem (h j)
  obtain ⟨γ, u, rfl⟩ := matrix_linear_exists_lem_646 (matrix_eq_lem_2638 (π := π) (ι := ι) (fun i => by rw [← linear_recurrence_eq_lem_226 (p1 i) (r1 i), (artinGaloisDef_98 _).1, matrix_linear_eq_lem_12524])
    (by rw [← mul_assoc, p2, r2, mul_one])) core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_238 matrix_linear_le_lem_512 matrix_linear_le_lem_1950
  exact ⟨γ, u, p1⟩
theorem coeff_eq_of_submodule_lem (d0 : 0 < d) {Γ B} (l : ConvexMeasureCellNs8 D Γ B) (j) : ∃ Γ', ConvexMeasureCellNs8 (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ a ∈ Γ', ∃ γ ∈ Γ, ∀ i, matrixMatrixDef_106 (update (fun i => (1 : matrixLinearDef_768 (E i).n)) j a i) * π i = π i * matrixMatrixDef_106 γ := by
  obtain ⟨φ, e⟩ : ∃ φ : ∀ i, matrixLinearDef_768 (E j).n × matrixLinearDef_768 D.n →* matrixLinearDef_768 D.n × matrixLinearDef_768 (E i).n, ∀ i p,
      φ i p = (p.2, update (fun i => (1 : matrixLinearDef_768 (E i).n)) j p.1 i) := ⟨fun i => (MonoidHom.snd _ _).prod ((Pi.evalMonoidHom _ i).comp
        ((MonoidHom.mulSingle (fun i => matrixLinearDef_768 (E i).n) j).comp (MonoidHom.fst _ _))), fun _ _ => rfl⟩
  obtain ⟨S, s⟩ : ∃ S : Subgroup (matrixLinearDef_768 (E j).n × matrixLinearDef_768 D.n), ∀ a γ, (a, γ) ∈ S ↔
      ∀ i, matrixMatrixDef_106 (update (fun i => (1 : matrixLinearDef_768 (E i).n)) j a i) * π i = π i * matrixMatrixDef_106 γ :=
    ⟨⨅ i, (CombinatoricsGraphNs618 (π i)).comap (φ i), fun a γ => by simp only [Subgroup.mem_iInf, Subgroup.mem_comap, e]; exact Iff.rfl⟩
  have t : ∀ a ∈ (E j).core_arithmetic_eq_of_matrix_lem_476 (3 * (d * d)), ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, (a, γ) ∈ S := fun a m => by
    simp only [s]
    exact c.up hd hd' ((forall_update_iff (fun i => (1 : matrixLinearDef_768 (E i).n)) fun i (a : matrixLinearDef_768 (E i).n) => a ∈ (E i).core_arithmetic_eq_of_matrix_lem_476 (3 * (d * d))).2
      ⟨m, fun i _ => one_mem _⟩)
  have u := IsArtinGaloisLtPred2 t l.2.1.ne'
  exact ⟨_, matrix_linear_prop_lem_2062 (fun _ m => (diff_on_diff_norm_iff_lem.1 m).1) ⟨u.1, u.2.trans l.2.2⟩ (mul_pos three_pos (mul_pos d0 d0)) (dvd_mul_right _ _),
    fun a m => by simpa only [s] using (diff_on_diff_norm_iff_lem.1 m).2⟩
omit hd hd' in
theorem matrix_linear_eq_lem_588 (cn : IsDiffAbsExistsPred) (hx : ∀ i, x i ∈ (E i).X) {j a t} (ht : t ∈ (E j).X) (u : IsMatrixLinearEqPred634 D.L D.y₀ γ)
    (r : ∀ i, matrixMatrixDef_106 (update (fun i => (1 : matrixLinearDef_768 (E i).n)) j a i) * π i = π i * matrixMatrixDef_106 γ) :
    ConvexMeasureNs736 ι (update x j (arithmeticAction a t)) = arithmeticAction γ (ConvexMeasureNs736 ι (update x j t)) ∧
      (E j).detDef_26 (IsAbsPropPred2 (E j) a) t = D.detDef_26 (IsAbsPropPred2 D γ) (ConvexMeasureNs736 ι (update x j t)) := by
  have v := c.matrix_linear_mem_lem_2048 (matrix_eq_lem_724 (X := fun i => (E i).X) hx ht)
  rw [c.matrix_linear_eq_lem_5134 u r v, c.prod_eq_lem_448 r v, Finset.prod_eq_single j (fun i _ e => by
    rw [update_of_ne e, show IsAbsPropPred2 (E i) 1 = 1 from matrix_eq_lem_1670]; exact CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn (artinGaloisDef_8 (c.h i) v)) (by simp)]
  simp only [c.polynomial_rings_eq_lem_3520, update_self, and_true]
  refine congrArg _ (funext fun i => ?_)
  by_cases e : i = j
  · subst e; simp only [update_self]
  · simp only [update_of_ne e, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248]
theorem idealIdealDef (cn : IsDiffAbsExistsPred) (tensorKronecker : ArtinGaloisStruct496) (d0 : 0 < d) {Γ B} (l : ConvexMeasureCellNs8 D Γ B) (j) : ∃ Γ', ConvexMeasureCellNs8 (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ k, ∀ f ∈ PolynomialRingsNs514 D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) → (fun t => f (ConvexMeasureNs736 ι (update x j t))) ∈ PolynomialRingsNs514 (E j) Γ' k := by
  obtain ⟨Γ', p, q⟩ := c.coeff_eq_of_submodule_lem hd hd' d0 l j
  refine ⟨Γ', p, fun k f F x hx => And.intro (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 ((c.IsCoreArithmeticEqPred (c.matrix_linear_mem_lem_2048 hx) j).IsNormAbsExistsPred8 tensorKronecker F.1) fun t _ => congrArg f (c.matrix_linear_eq_lem_3708 j t))
    fun a m t ht => ?_⟩
  obtain ⟨γ, m, r⟩ := q a m
  obtain ⟨u, v⟩ := c.matrix_linear_eq_lem_588 cn hx ht (la (l.1 m)) r
  beta_reduce
  rw [u, v]
  exact F.2 γ m _ (c.matrix_linear_mem_lem_2048 (matrix_eq_lem_724 (X := fun i => (E i).X) hx ht))
end ArtinGaloisNs78
end PureShimuraBounds.PolynomialRingsNs1402.WittSubspaceNs178
