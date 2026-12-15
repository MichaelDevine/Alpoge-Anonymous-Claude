import Proofs.ArtinGalois.MatrixLinearNs1606MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.CoreArithmeticNs1486
open Matrix Complex PureShimura.L
open NormedSpace (exp)
variable {D : PolynomialRingsNs280} {x : IsPolynomialRingsEqPred490 D.n ℝ} {u u' : CoreArithmeticNs1920 D.n ℂ}

theorem mvpoly_poly_tot_deg_le_lem_236 {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l : 𝔸 →ₗ[ℝ] E) (A u : 𝔸)
    (h : ∀ t : ℝ, l (exp (t • -A) * u * exp (t • A)) = 0) : l (u * A - A * u) = 0 := by
  have d := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_exp_smul_const (-A) (0 : ℝ)).mul_const u).fun_mul (hasDerivAt_exp_smul_const A (0 : ℝ)))
  refine (congrArg l ?_).trans (d.unique ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq (.of_forall h)))
  simp only [zero_smul, NormedSpace.exp_zero]
  noncomm_ring
variable (D) in
def tensorLiouvilleDef_74 (u : CoreArithmeticNs1920 D.n ℂ) : Prop := ∀ x ∈ D.X, ∀ v, CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 x) v → CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 x) (u *ᵥ v)
open scoped Matrix.Norms.Operator in
theorem matrix_linear_eq_lem_3800 (h : tensorLiouvilleDef_74 D u) (Z : IsPolynomialRingsEqPred490 D.n ℝ) : tensorLiouvilleDef_74 D (u * ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) - ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) * u) := fun x m v a => by
  refine sub_eq_zero.1 (mvpoly_poly_tot_deg_le_lem_236 ((((coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x))).mulVecLin - .id) ∘ₗ (mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ) _ u
    fun t => sub_eq_zero.2 ?_)
  have e : t • ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) = ad D.L ℂ (mvpoly_poly_eq_lem_10 (t • Z)) := by
    rw [show mvpoly_poly_eq_lem_10 (t • Z) = (t : ℂ) • mvpoly_poly_eq_lem_10 Z from funext fun _ => ofReal_mul _ _, matrix_linear_eq_zero_lem_1314, coe_smul]
  have c : exp (ad D.L ℂ (mvpoly_poly_eq_lem_10 (t • Z))) *ᵥ mvpoly_poly_eq_lem_10 x = mvpoly_poly_eq_lem_10 (exp (ad D.L ℝ (t • Z)) *ᵥ x) := by
    rw [matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_400]
    exact congrArg (· *ᵥ mvpoly_poly_eq_lem_10 x) (NormedSpace.map_exp (ofRealHom.mapMatrix : CoreArithmeticNs1920 D.n ℝ →+* CoreArithmeticNs1920 D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) _).symm
  have i := core_arithmetic_eq_lem_19690 (ad D.L ℂ (mvpoly_poly_eq_lem_10 (t • Z)))
  have g := core_arithmetic_mem_lem_320 (L := D.L) (mvpoly_poly_eq_lem_10 (t • Z))
  have k := (g.core_arithmetic_eq_lem_90 i).up (mul_eq_one_comm.1 i) (h _ (cont_mem_lem_18 (t • Z) m) _ (c ▸ g.up i a))
  rw [← c, mulVec_mulVec (mvpoly_poly_eq_lem_10 x), mul_eq_one_comm.1 i, one_mulVec, mulVec_mulVec, mulVec_mulVec] at k
  rw [smul_neg, e]
  exact k
theorem matrix_linear_eq_zero_of_det_lem {c : IsPolynomialRingsEqPred490 D.n ℂ} (h : tensorLiouvilleDef_74 D (ad D.L ℂ c)) (m : x ∈ D.X) : D.artinGaloisDef_152 x *ᵥ c = 0 := by
  let N : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ) :=
    { carrier := {c | tensorLiouvilleDef_74 D (ad D.L ℂ c)}
      add_mem' := fun a b x m v k => by rw [matrix_linear_eq_lem_7480, add_mulVec]; exact (a x m v k).add (b x m v k)
      zero_mem' := fun x m v k => by rw [sum_eq_zero_lem_176, zero_mulVec]; exact mulVec_zero _
      smul_mem' := fun s c a x m v k => by
        rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact (mulVec_smul _ _ _).trans (congrArg (s • ·) (a x m v k)) }
  have id : ∀ c ∈ N, ∀ z, ad D.L ℂ c *ᵥ z ∈ N := fun c a z => by
    rw [pi_eq_sum_univ' z, mulVec_sum]
    refine sum_mem fun i _ => ?_
    rw [mulVec_smul, show (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℂ) = mvpoly_poly_eq_lem_10 (Pi.single i 1) from funext fun k => by
      simp [mvpoly_poly_eq_lem_10, Pi.single_apply, apply_ite ofReal]]
    exact N.smul_mem _ ((congrArg (tensorLiouvilleDef_74 D) (matrix_linear_eq_lem_4996 c _)).mpr (matrix_linear_eq_lem_3800 a _))
  have p : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ m
  have IsCoreArithmeticLtPred24 := core_arithmetic_eq_lem_23454 p
  have core_arithmetic_eq_lem_15176 : ∀ a, IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ a = I • ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ a := fun a => smul_mulVec _ _ _
  have sk : ∀ a b, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ b = -((IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ b) := fun a b => by
    rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, smul_dotProduct, matrix_eq_lem_1636, mulVec_smul, dotProduct_smul, smul_neg, neg_neg]
  have matrix_linear_le_lem_2040 : ∀ c ∈ N, ∀ v, IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ v = -v → v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ c = 0 := fun c a v e => by
    have k := sk (ad D.L ℂ c *ᵥ v) (mvpoly_poly_eq_lem_10 x)
    rw [CoreArithmeticNs3786.wt IsCoreArithmeticLtPred24 (a x m v (by
      simp only [CoreArithmeticNs3786, coreArithmeticDef_2384, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg]; module)), core_arithmetic_eq_lem_15176, matrix_linear_eq_zero_lem_986, smul_zero,
      mulVec_zero, dotProduct_zero, neg_dotProduct, neg_neg, matrix_eq_lem_1636, matrix_eq_lem_1910, mulVec_neg, dotProduct_neg, neg_neg] at k
    rw [← neg_neg (v ⬝ᵥ _), ← neg_dotProduct, ← e, ← sk, core_arithmetic_eq_lem_15176, mulVec_smul, dotProduct_smul, ← k, smul_zero]
  have nd : ∀ q, (∀ z, z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ q = 0) → q = 0 := fun q k => eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 p)
    (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
  have d1 : IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ c ∈ N := by
    rw [core_arithmetic_eq_lem_15176, matrix_eq_lem_1910]; exact N.smul_mem _ (neg_mem (id c h _))
  have d2 : IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ c = -(IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ c) := eq_neg_of_add_eq_zero_left (nd _ fun z => by
    rw [mulVec_add, dotProduct_add, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← sub_dotProduct]
    exact matrix_linear_le_lem_2040 c h _ (by rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, IsCoreArithmeticLtPred24, neg_sub, mulVec_mulVec]))
  refine (smul_eq_zero.1 ((core_arithmetic_eq_lem_15176 c).symm.trans (nd _ fun z => (matrix_linear_eq_lem_12614 _ _).trans (isNilpotent_trace_of_isNilpotent
    ⟨2, ext_iff_mulVec.2 fun q => ?_⟩).eq_zero))).resolve_left I_ne_zero
  have r := id _ (id _ d1 q) z
  generalize IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ c = d at d2 r
  rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 z (_ *ᵥ q), mulVec_neg, matrix_eq_lem_1910 d (_ *ᵥ z),
    nd (ad D.L ℂ (_ *ᵥ z) *ᵥ d) fun t => by rw [← neg_eq_zero, ← matrix_eq_lem_1636, matrix_linear_eq_lem_2948, matrix_linear_le_lem_2040 _ (id _ r t) d d2]]
  simp
theorem triv (a : MatrixLinearNs2814 D.L u) (e : u * u' = 1) (h : tensorLiouvilleDef_74 D u) (Z : IsPolynomialRingsEqPred490 D.n ℝ) (m : x ∈ D.X) :
    D.artinGaloisDef_152 x *ᵥ (u *ᵥ mvpoly_poly_eq_lem_10 Z - mvpoly_poly_eq_lem_10 Z) = 0 := matrix_linear_eq_zero_of_det_lem (fun z k v b => by
  obtain ⟨w, c, rfl⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (h z k))
    (Submodule.equivMapOfInjective u.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
      (LinearMap.eqLocus (coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 z))).mulVecLin .id)).finrank_eq.symm).ge b
  rw [mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_7996, sub_mul, ← a]
  exact matrix_linear_eq_lem_3800 h Z z k w c) m
theorem matrix_linear_prop_of_mvpoly_poly_lem_538 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (s : S ⊆ D.X) (d : ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ S, MvPolynomial.eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0)
    (h : ∀ x ∈ S, (1 - D.mvpoly_poly_coeff_ne_zero_lem x) * u * D.mvpoly_poly_coeff_ne_zero_lem x = 0) : tensorLiouvilleDef_74 D u := by
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ x ∈ D.X, (∀ v, CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 x) v → CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 D.y₀) (matrixLinearDef_1088 (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      (∀ v, CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 D.y₀) v → CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 x) (matrixLinearDef_1088 (ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      matrixLinearDef_1088 (ad D.L ℂ (D.co D.y₀ x)) * matrixLinearDef_1088 (-ad D.L ℂ (D.co D.y₀ x)) = 1 := fun x m => by
    obtain ⟨c1, c2, -⟩ := ((ch D).1 _ sumDef_200).2 x m
    have matrix_linear_eq_lem_12938 := ((artinGaloisDef_260 D).2.2 _ sumDef_200).2.1 _ c1
    have g := core_arithmetic_eq_lem_6198 matrix_linear_eq_lem_12938
    have i := core_arithmetic_eq_lem_2490 matrix_linear_eq_lem_12938
    have t := CoreArithmeticNs3786.statement_type_bridge (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ m)) (g.IsCoreArithmeticLtPred24 i (core_arithmetic_eq_lem_23454 D.mem)) (by
      rw [CoreArithmeticNs3786, ← core_arithmetic_iff_lem_1020]; exact c2.2)
    refine ⟨fun v a => ?_, fun v a => (t _).2 (g.up i a), i⟩
    have := (g.core_arithmetic_eq_lem_90 i).up (mul_eq_one_comm.1 i) ((t v).1 a)
    rwa [mulVec_mulVec (mvpoly_poly_eq_lem_10 D.y₀), mul_eq_one_comm.1 i, one_mulVec] at this
  intro x m v a
  obtain ⟨w, hw⟩ : ∃ w, matrixLinearDef_1088 (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v = w := ⟨_, rfl⟩
  have b := hw ▸ (k x m).1 v a
  obtain ⟨P, hP⟩ : ∃ P : IsPolynomialRingsEqPred490 D.n (MvPolynomial (Fin D.n) ℂ), ∀ ξ i, MvPolynomial.eval ξ (P i) =
      (((coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 D.y₀)) - 1) * matrixLinearDef_1088 (-ad D.L ℂ ξ) * u * matrixLinearDef_1088 (ad D.L ℂ ξ)) *ᵥ w) i :=
    ⟨((coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 D.y₀)) - 1).map MvPolynomial.C * matrixLinearDef_1088 (-ad D.L _ MvPolynomial.X) * u.map MvPolynomial.C *
      matrixLinearDef_1088 (ad D.L _ MvPolynomial.X)) *ᵥ (MvPolynomial.C ∘ w), fun ξ i => by
      have e1 : ∀ M : CoreArithmeticNs1920 D.n ℂ, (MvPolynomial.aeval ξ).mapMatrix (M.map MvPolynomial.C) = M :=
        fun M => Matrix.ext fun i j => MvPolynomial.aeval_C _ _
      have e2 : (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix (ad D.L _ MvPolynomial.X) = ad D.L ℂ ξ :=
        (MatrixLinearNs1606.matrix_sum_eq_lem_132 (MvPolynomial.eval ξ) _).trans (congrArg _ (funext fun i => MvPolynomial.eval_X i))
      refine ((MvPolynomial.eval ξ).map_mulVec _ _ i).trans (congrFun (congrArg₂ _ ?_
        (funext fun i => MvPolynomial.eval_C _)) i)
      change (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix _ = _
      simp only [map_mul, matrixLinearDef_1088, map_add, map_one, map_smul, map_pow, map_neg, e1, e2]⟩
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec] at hP
  have z := (k x m).2.1 _ (sub_eq_zero.1 (funext fun i => (hP _ i).symm.trans (d _ (fun z c => (hP _ i).trans
    (congrFun (sub_eq_zero.2 ((k z (s c)).1 _ ?_)) i)) x m)))
  · rwa [← hw, mulVec_mulVec v, mulVec_mulVec, (k x m).2.2, one_mulVec, one_mulVec] at z
  have q := (k z (s c)).2.1 w b
  rw [CoreArithmeticNs3786, ← core_arithmetic_iff_lem_1020] at q ⊢
  have r := congrArg (· *ᵥ matrixLinearDef_1088 (ad D.L ℂ (D.co D.y₀ z)) *ᵥ w) (h z c)
  simp only [← mulVec_mulVec, q, sub_mulVec, one_mulVec, zero_mulVec] at r
  exact (sub_eq_zero.1 r).symm

end PureShimura.H.CoreArithmeticNs1486
