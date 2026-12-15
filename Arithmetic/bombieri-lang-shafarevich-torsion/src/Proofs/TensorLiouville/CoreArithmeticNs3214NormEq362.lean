import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs1448CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3214Mono
import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticEqPart2
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace PolynomialRingsNs220
variable {n r r' : ℕ}

theorem norm_eq_lem_362 (x y : Fin r → ℂ) : ⟪ev x, ev y⟫_ℂ = star x ⬝ᵥ y := by simp [PiLp.inner_apply, dotProduct, mul_comm]
theorem euclid_matrix_norm_le_lem (x : Fin r → ℂ) : matrixNormSumDef x = ‖ev x‖ ^ 2 := by simp [matrixNormSumDef, EuclideanSpace.norm_sq_eq]

theorem fin {S : Matrix (Fin r) (Fin r) ℂ} {S' : Matrix (Fin r') (Fin r') ℂ} {U : Matrix (Fin r') (Fin r) ℂ} {x : Fin r → ℂ}
    {ε : ℂ} (hε : ‖ε‖ = 1) (h1 : Uᴴ * S' * U = S) (h2 : S'ᴴ * S' = 1) (h3 : S *ᵥ x = ε • x) : matrixNormSumDef x ≤ matrixNormSumDef (U *ᵥ x) := by
  have a : star x ⬝ᵥ S *ᵥ x = star (U *ᵥ x) ⬝ᵥ S' *ᵥ (U *ᵥ x) := by
    rw [← h1, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  generalize U *ᵥ x = x' at a
  have b : ‖ev (S' *ᵥ x')‖ = ‖ev x'‖ :=
    CoreArithmeticNs1448.norm_eq_lem_158 (by rw [norm_eq_lem_362, norm_eq_lem_362, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h2, one_mulVec])
  have c := norm_inner_le_norm (𝕜 := ℂ) (ev x') (ev (S' *ᵥ x'))
  rw [norm_eq_lem_362, ← a, h3, dotProduct_smul, ← norm_eq_lem_362, b, norm_smul, hε, one_mul, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm, ← sq] at c
  rw [euclid_matrix_norm_le_lem, euclid_matrix_norm_le_lem]
  exact c

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ConvexMeasureNs1070 n V} {Z : MatrixLinearNs2890 n}

theorem witt_subspace_exists_lem_2 (K : ArtinGaloisNs80 G Z) (b : Fin r → Completion K.S) (Ω : Z.M → ℂ) : K.IsSubmoduleIffPred b [] Ω = co b (K.top Ω) := one_mulVec _
theorem computable_eq_lem_6 (K : ArtinGaloisNs80 G Z) (b : Fin r → Completion K.S) (μ : Z.M → E n →L[ℝ] E n) (l : List (Z.M → E n →L[ℝ] E n))
    (Ω : Z.M → ℂ) : K.IsSubmoduleIffPred b (μ :: l) Ω = matrixLinearDef_1188 b (K.sumDef_80 μ) *ᵥ K.IsSubmoduleIffPred b l Ω := by
  rw [ArtinGaloisNs80.IsSubmoduleIffPred, ArtinGaloisNs80.IsSubmoduleIffPred, List.map_cons, List.prod_cons, mulVec_mulVec]

theorem TensorLiouvilleStruct26 [FiniteDimensional ℂ V] (H : CoreArithmeticNs2628) (K : ArtinGaloisNs80 G Z) {b : Fin r → Completion K.S} (f : K.P.IsFrame b) {Ω : Z.M → ℂ}
    (t : CoreArithmeticNs54 (n := n) Ω) (l : List (Z.M → E n →L[ℝ] E n)) (w : ∀ μ ∈ l, ConvexMeasureNs1494 (matrixLinearDef_1188 b K.P.T) (matrixLinearDef_1188 b (K.sumDef_80 μ)) (-2)) :
    matrixLinearDef_1188 b K.P.σ *ᵥ K.IsSubmoduleIffPred b l Ω = (-1 : ℂ) ^ l.length • K.IsSubmoduleIffPred b l Ω := by
  obtain ⟨-, -, abelian_heights_eq_lem_2914, -, val_fld_5106, val_fld_2816, -⟩ := H.MatrixLinearNs1214 K.S K.P ((H.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K).1 r b f
  rw [val_fld_2816]
  induction l with
  | nil =>
    have h1 := (abelian_heights_eq_lem_2914 _ (CoreArithmeticNs370.core_arithmetic_mem_lem_746 K.P)).2 ((K.top Ω : K.S) : Completion K.S)
    have h2 : K.P.T.completion ((K.top Ω : K.S) : Completion K.S) = (((n : ℂ) • K.top Ω : K.S) : Completion K.S) := by
      rw [← (H.ConvexMeasureNs1752 n V G Z K Ω t).2.2.2.1]
      simp
    rw [h2, CoreArithmeticNs370.core_arithmetic_eq_lem_21162] at h1
    rw [witt_subspace_exists_lem_2]
    exact ((H.A1 _ n (matrixLinearDef_1188 b K.P.T)).2.2.2 (Fin r → ℂ) (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom 0 _ n.zero_le
      (h1.symm.trans (by simp [coreArithmeticDef_22]))).2
  | cons μ l ih =>
    have a := (((H.A1 _ K.P.n (matrixLinearDef_1188 b K.P.T)).2.2.1 val_fld_5106).2.2.2.2.2.2.1 _ (w μ (List.mem_cons_self ..))).2.2
    rw [computable_eq_lem_6, mulVec_mulVec, a, neg_mulVec, ← mulVec_mulVec, ih fun ν h => w ν (List.mem_cons_of_mem _ h), mulVec_smul,
      List.length_cons, pow_succ, mul_neg_one, neg_smul]

end PolynomialRingsNs220

open PolynomialRingsNs220 in
theorem core_arithmetic_eq_lem_9298 : CoreArithmeticNs2628 → IsContDetExistsPred2 → IsContDetIntegralEqPred := by
  intro H supp_coeff_eq_lem_16 n V _ _ _ G Z K g h K'
  refine ⟨fun F hF => ?_, fun r r' b b' l Ω f f' t w => ?_⟩
  · have c1 := (supp_coeff_eq_lem_16 n Z g fun x => ⟨_, Z.artin_galois_prop_lem_1672 x, mem_chart_source _ x, continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
      (((H.MatrixLinearNs238 n V G (Z.linear_recurrence_eq_of_computable_lem g h)).2.2.1 _ (Z.artin_galois_prop_lem_1672 x) _ (mem_chart_target _ x)).2.1 j k).continuousAt⟩).comp
      (Continuous.prodMk_right (0 : ℝ))
    have c2 : Continuous fun x => (g x).det.re / (Z.g x).det.re := c1.congr fun x => by simp
    have matrix_linear_eq_lem_12938 : Continuous fun x => ((F x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hF
    have combinatoricsGraphDef_634 : Continuous fun x => ((F x * ((g x).det.re / (Z.g x).det.re) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hF.mul c2)
    obtain ⟨m, c, A, hA, polynomial_rings_iff_lem_290⟩ := BinaryPolynomial.SchemesCurvesNs32 H.toPolynomialRingsNs32 Z
    have v₀ := K'.convex_measure_eq_lem_7024.1
    have v₁ := K.convex_measure_eq_lem_7024.1
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    refine BinaryPolynomial.convexMeasureDef_460 (X := (Z.linear_recurrence_eq_of_computable_lem g h).M) (Y := Z.M) K'.μ K.μ id continuous_id (fun l => (c l).source)
      (fun l => (c l).open_source) (fun z => (polynomial_rings_iff_lem_290 z).imp fun l h => h.1) matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 fun l B hB coreArithmeticDef_2210 => ?_
    refine (K'.convex_measure_eq_lem_7024.2.2 (c l) (hA l).1 _ matrix_linear_eq_lem_12938 B hB coreArithmeticDef_2210).trans (Eq.trans ?_ (K.convex_measure_eq_lem_7024.2.2 (c l) (hA l).1 _ combinatoricsGraphDef_634 B hB coreArithmeticDef_2210).symm)
    refine congrArg _ (funext fun y => ?_)
    obtain ⟨p1, p2, -⟩ := (H.MatrixLinearNs1222 n).2.1 _ (Z.pos ((c l).symm y))
    obtain ⟨-, core_arithmetic_exists_lem_182, -⟩ := (H.MatrixLinearNs1222 n).2.1 _ (h.1 ((c l).symm y))
    have core_arithmetic_ne_zero_lem_70 : (((Z.g ((c l).symm y)).det.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
    change _ * (g ((c l).symm y)).det * _ = _
    rw [Complex.ofReal_mul, Complex.ofReal_div, ← core_arithmetic_exists_lem_182, ← p2]
    rw [← p2] at core_arithmetic_ne_zero_lem_70
    field_simp
  · let Φ : Z.M ≃ₜ (Z.linear_recurrence_eq_of_computable_lem g h).M := Homeomorph.refl Z.M
    have matrixLinearDef_962 : ∀ c, abs_le_of_sum_lem Φ c = c := fun c => OpenPartialHomeomorph.refl_trans c
    have polynomial_rings_prop_lem_664 : IsConvexMeasureEqPred210 Φ := fun z => by
      rw [matrixLinearDef_962]
      exact ((H.D1 n Z).1 _ (Z.artin_galois_prop_lem_1672 z)).1
    obtain ⟨e, he, -⟩ := H.BinaryPolynomial n V G _ K' Z K Φ polynomial_rings_prop_lem_664
    obtain ⟨e', matrix_linear_eq_zero_lem_1192, -⟩ := H.BinaryPolynomial n V G Z K _ K' Φ.symm ((H.PolynomialRingsNs244 n Z _ Φ).1 polynomial_rings_prop_lem_664).1
    have iso := (H.MatrixLinearNs1854 n V G _ K' Z K Φ polynomial_rings_prop_lem_664 e e' he matrix_linear_eq_zero_lem_1192).1
    have p := ((H.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K).1
    have p' := ((H.IsMvpolyPolyIdealExistsPred44 n V G _).2 K').1
    have matrix_linear_eq_lem_2184 : ∀ s x, K.ι (e s) x = K'.ι s x := fun s x => by
      have := he _ ((H.D1 n Z).1 _ (Z.artin_galois_prop_lem_1672 x)).1 s _ (mem_chart_target _ x)
      rw [matrixLinearDef_962] at this
      exact ((H.D2 n V G Z).1 _ x).1.symm.trans (this.trans ((H.D2 n V G Z).1 _ x).1)
    have matrix_deriv_coeff_eq_lem : ∀ X' X a, K'.IsCoreArithmeticPropPred12 X' a → K.IsCoreArithmeticPropPred12 X a → sumDef_32 e e' X' = X := fun X' X a a' a₀ =>
      ContinuousLinearMap.ext fun u => K.inj (funext fun x => (matrix_linear_eq_lem_2184 (X' (e' u)) x).trans ((a' _ x).trans
        ((congrArg (a x) ((matrix_linear_eq_lem_2184 _ x).symm.trans (congrArg (K.ι · x) (iso.right u)))).trans (a₀ u x).symm)))
    have coreArithmeticDef_1432 : ∀ (Z : MatrixLinearNs2890 n) (K : ArtinGaloisNs80 G Z), K.IsCoreArithmeticPropPred12 K.P.N fun _ => G.N := fun Z K =>
      (H.CoreArithmeticNs2762 n V G Z K).1 (fun _ => G.N) ((H.MatrixLinearNs238 n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
    obtain ⟨-, -, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := H.MatrixLinearNs1352 K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f
    obtain ⟨-, c2, matrix_linear_eq_lem_12938, -⟩ := H.MatrixLinearNs1398 K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f (matrix_deriv_coeff_eq_lem _ _ _ (coreArithmeticDef_1432 _ K') (coreArithmeticDef_1432 Z K))
    have key : ∀ l : List (Z.M → E n →L[ℝ] E n), (∀ μ ∈ l, IsConvexMeasureExistsPred108 μ) → matrixDef_164 b' b e' *ᵥ K.IsSubmoduleIffPred b l Ω = K'.IsSubmoduleIffPred b' l Ω := by
      intro l w
      induction l with
      | nil =>
        have o := H.ConvexMeasureNs1752 n V G Z K Ω t
        have o' := H.ConvexMeasureNs1752 n V G _ K' Ω t
        have q : e (K'.top Ω) = K.top Ω := K.inj (funext fun x => (matrix_linear_eq_lem_2184 _ x).trans ((congrFun o'.1 x).trans (congrFun o.1 x).symm))
        rw [witt_subspace_exists_lem_2, witt_subspace_exists_lem_2 K', ← q, matrix_linear_eq_lem_12938 _ o'.2.2.1, mulVec_mulVec, matrix_linear_le_lem_2088, one_mulVec]
      | cons μ l ih =>
        have k := w μ (List.mem_cons_self ..)
        obtain ⟨a1, -, a3, -⟩ := H.K1 n V G _ K' μ k
        have q := c2 _ a3
        rw [matrix_deriv_coeff_eq_lem _ _ _ a1 (H.K1 n V G Z K μ k).1] at q
        rw [computable_eq_lem_6, computable_eq_lem_6 K', ← ih fun ν h => w ν (List.mem_cons_of_mem _ h), ← q, mulVec_mulVec, mulVec_mulVec,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_linear_le_lem_2088, Matrix.one_mul]
    obtain ⟨-, -, -, val_fld_1812, val_fld_5106, val_fld_2816, -⟩ := H.MatrixLinearNs1214 K'.S K'.P p' r' b' f'
    rw [← key l fun μ m => (w μ m).1]
    refine fin (by simp) matrix_linear_lt_lem_352 ?_ (TensorLiouvilleStruct26 H K f t l fun μ m => (w μ m).2)
    rw [← val_fld_1812 _ _ (H.WittSubspaceNs1172 _ _ p'.1).2.2.2.1, val_fld_2816]
    exact ((H.A1 _ _ _).2.2.1 val_fld_5106).2.2.2.2.1

end ProjectiveVarieties.CoreArithmeticNs3214
