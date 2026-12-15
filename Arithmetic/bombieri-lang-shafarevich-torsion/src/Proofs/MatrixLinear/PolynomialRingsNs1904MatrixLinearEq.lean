module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRings1114
import Proofs.MatrixLinear.PolynomialRingsNs260DerivEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem matrix_linear_eq_zero_lem_1156 (o : Option (Fin g)) (G : combinatoricsGraphDef_64 g) :
    PolynomialRingsNs260.MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (Pi.single (.inr o) 1) (combinatoricsGraphDef_602 g G) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine PolynomialRingsNs260.MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ _
    (F := fun y => PolynomialRingsNs260.MatrixLinearNs2920.extend_2 G fun s => y (.inl s))
    (fun y => (PolynomialRingsNs260.MatrixLinearNs2920.matrix_linear_eq_lem_10724 G ⟨fun s => y.1 (.inl s), y.2⟩).symm) x ?_
  have h : (fun t : ℂ => PolynomialRingsNs260.MatrixLinearNs2920.extend_2 G fun s =>
      (x.1 + t • (Pi.single (.inr o) 1 : combinatoricsGraphDef_252 g → ℂ)) (.inl s)) =
      fun _ => PolynomialRingsNs260.MatrixLinearNs2920.extend_2 G fun s => x.1 (.inl s) := by
    funext t
    congr 1
    funext s
    simp
  rw [h]
  exact hasDerivAt_const _ _

private theorem matrix_linear_eq_lem_3022 (c : CoreArithmeticNs3768 g M) :
    PolynomialRingsNs260.MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (Pi.single (.inr none) 1) (combinatoricsGraphDef_348 M c) =
      combinatoricsGraphDef_94 0 M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  refine PolynomialRingsNs260.MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ _
    (F := fun y => y (.inr none) *
      matrixDef_900 0 M (matrixDef_182 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c)
    (fun _ => rfl) x ?_
  have h : (fun t : ℂ => (x.1 + t • (Pi.single (.inr none) 1 : combinatoricsGraphDef_252 g → ℂ)) (.inr none) *
      matrixDef_900 0 M (matrixDef_182 fun s => (x.1 + t • (Pi.single (.inr none) 1 : combinatoricsGraphDef_252 g → ℂ)) (.inl s))
        ((1 : ℂ) • fun i => (x.1 + t • (Pi.single (.inr none) 1 : combinatoricsGraphDef_252 g → ℂ)) (.inr (some i))) c) =
      fun t => (x.1 (.inr none) + t) * (combinatoricsGraphDef_94 0 M 1 c).1 x := by
    funext t
    simp
    exact Or.inl (by show _ = matrixDef_900 0 M _ ((1 : ℂ) • _) c; rw [one_smul])
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℂ)).const_add (x.1 (.inr none))).mul_const ((combinatoricsGraphDef_94 0 M 1 c).1 x)

private theorem matrix_linear_eq_lem_6630 (j : Fin g) (c : CoreArithmeticNs3768 g M) :
    PolynomialRingsNs260.MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (Pi.single (.inr (some j)) 1) (combinatoricsGraphDef_348 M c) =
      (2 * Real.pi * Complex.I : ℂ) • (combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 {j} M 1 c) := by
  have h : combinatoricsGraphDef_480 j (combinatoricsGraphDef_348 M c) = combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 {j} M 1 c := by
    rw [combinatoricsGraphDef_348, Derivation.leibniz, combinatorics_graph_eq_lem_4576, combinatorics_graph_eq_zero_lem_430, smul_zero,
      add_zero, smul_eq_mul, Multiset.cons_zero]
  rw [← h, combinatoricsGraphDef_480, Derivation.smul_apply, smul_smul, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

private theorem matrix_linear_eq_lem_6524 : absDef_216 g (combinatoricsGraphDef_156 g) = combinatoricsGraphDef_670 g :=
  Subtype.ext (funext fun _ => rfl)

private theorem matrix_linear_eq_lem_9660 (s : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M) :
    absDef_216 g (combinatoricsGraphDef_94 s M 1 c) = combinatoricsGraphDef_456 s M c := by
  refine Subtype.ext (funext fun x => ?_)
  show matrixDef_900 s M (matrixDef_182 fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c = matrixDef_900 s M (matrixDef_182 x.1) 0 c
  rw [one_smul]
  rfl

private def IsMatrixLinearLtPred38 (hM : 0 < M) : CoreArithmeticNs3768 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

private theorem matrix_linear_prop_lem_1872 (hM : 0 < M) (s : Multiset (Fin g)) (x : absDef_104 g) :
    (combinatoricsGraphDef_456 s M (IsMatrixLinearLtPred38 (g := g) hM)).1 x = matrixSumMatrixDef_30 s (matrixDef_182 x.1) 0 0 := by
  show matrixSumMatrixDef_30 s _ (fun j => (((⟨0, hM⟩ : Fin M) : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + (((⟨0, hM⟩ : Fin M) : ℕ) : ℂ) / M) = _
  congr 1 <;> funext j <;> simp

private theorem matrix_linear_prop_lem_1274 (hM : 0 < M) (j : Fin g) :
    combinatoricsGraphDef_456 {j} M (IsMatrixLinearLtPred38 (g := g) hM) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  rw [matrix_linear_prop_lem_1872]
  have h := card_eq_of_matrix_lem_22 {j} (matrixDef_182 x.1) 0 0
  rw [neg_zero, neg_zero, Multiset.card_singleton, pow_one, neg_one_mul] at h
  show _ = (0 : ℂ)
  linear_combination h / 2

private theorem matrix_eq_lem_2674 : Siegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul Complex.I, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem matrix_exp_sum_eq_lem (u : Fin g → ℝ) :
    matrixDef_738 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 u =
      ((Real.exp (-Real.pi * ∑ j, u j ^ 2) : ℝ) : ℂ) := by
  rw [matrixDef_738, Complex.ofReal_exp]
  congr 1
  have core_arithmetic_eq_lem_15176 : Matrix.mulVec (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (fun j => (u j : ℂ)) = fun j => Complex.I * u j := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [core_arithmetic_eq_lem_15176]
  simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (Real.pi * (u j : ℂ) ^ 2) * Complex.I_sq

private theorem matrix_ne_zero_lem_32 :
    matrixSumMatrixDef_30 0 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 ≠ 0 := by
  set r : (Fin g → ℤ) → ℝ := fun n => Real.exp (-Real.pi * ∑ j, ((n j : ℝ) + (0 : Fin g → ℝ) j) ^ 2) with hr
  have h_abs_hyp_36 : ∀ n : Fin g → ℤ, matrixDef_272 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) *
      matrixDef_738 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) =
      ((r n : ℝ) : ℂ) := fun n => by
    rw [matrix_exp_sum_eq_lem]
    simp [matrixDef_272, hr]
  have hs : Summable r := (norm_eq_of_matrix_lem_6 0 matrix_eq_lem_2674 0 0).congr fun n => by
    rw [h_abs_hyp_36, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpos : 0 < ∑' n, r n := hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [matrixSumMatrixDef_30]
  simp_rw [h_abs_hyp_36]
  rw [← Complex.ofReal_tsum]
  exact_mod_cast hpos.ne'

private theorem matrix_linear_prop_lem_756 (hM : 0 < M) :
    combinatoricsGraphDef_456 0 M (IsMatrixLinearLtPred38 (g := g) hM) ≠ 0 := by
  obtain ⟨x, hx, -⟩ := combinatorics_graph_eq_of_matrix_lem_146 (matrix_eq_lem_2674 (g := g)) 1
  intro h0
  have h := congrArg (fun F : combinatoricsGraphDef_64 g => F.1 x) h0
  rw [matrix_linear_prop_lem_1872, hx] at h
  exact matrix_ne_zero_lem_32 h

private theorem det_eq_of_matrix_lem_226 {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix (Option n) (Option n) R) (h : ∀ j, A none (some j) = 0) :
    A.det = A none none * (A.submatrix some some).det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} n) A]
  have hA : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} n) (Equiv.optionEquivSumPUnit.{0, 0} n) A =
      Matrix.fromBlocks (A.submatrix some some) (Matrix.of fun i (_ : PUnit.{1}) => A (some i) none) 0
        (Matrix.of fun (_ _ : PUnit.{1}) => A none none) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, h]
  rw [hA, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun (_ _ : PUnit.{1}) => A none none)]
  simp only [Matrix.of_apply]
  ring

private def matrixLinearDef_178 (hM : 0 < M) (E : Fin g → CoreArithmeticNs3768 g M) (o : Option (Fin g)) :
    CoreArithmeticNs3768 g M :=
  o.elim (IsMatrixLinearLtPred38 hM) E

private def matrixLinearDef_1500 (hM : 0 < M) (f : Frame g M) (E : Fin g → CoreArithmeticNs3768 g M) :
    combinatoricsGraphDef_252 g → combinatoricsGraphDef_514 g :=
  Sum.elim (fun s => combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M (f s))) fun o => combinatoricsGraphDef_348 M (matrixLinearDef_178 hM E o)

private theorem matrix_linear_ne_zero_lem_620 (hM : 0 < M) {f : Frame g M} (hf : combinatoricsGraphDef_520 M f ≠ 0)
    {E : Fin g → CoreArithmeticNs3768 g M} (hE : matrixDetDef_70 M E ≠ 0) :
    PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef (matrixLinearDef_1500 hM f E) ≠ 0 := by
  classical
  set J := Matrix.of fun s t : combinatoricsGraphDef_252 g =>
    PolynomialRingsNs260.MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (Pi.single t 1) (matrixLinearDef_1500 hM f E s) with matrix_eq_zero_lem_168
  have h12 : J.toBlocks₁₂ = 0 := by
    ext s o
    simp [J, Matrix.toBlocks₁₂, matrixLinearDef_1500, matrix_linear_eq_zero_lem_1156]
  have h_step_hyp_13094 : J.toBlocks₁₁ = (combinatoricsGraphDef_602 g).mapMatrix (Matrix.of fun s t : matrixDef_596 g =>
      PolynomialRingsNs260.MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M (f s))) := by
    exact Matrix.ext fun s t => combinatorics_graph_eq_lem_3006 t _
  have diff_det_eq_of_matrix_lem_6 : PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef (matrixLinearDef_1500 hM f E) =
      combinatoricsGraphDef_602 g (PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef fun s => matrixSumMatrixDef_10 M (f s)) * J.toBlocks₂₂.det := by
    show J.det = _
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks J]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, h_step_hyp_13094, ← AlgHom.map_det]
    rfl
  have hbase : PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef (fun s => matrixSumMatrixDef_10 M (f s)) ≠ 0 := fun h1 => hf (by
    simp [combinatoricsGraphDef_520, cardDef_72, h1])
  obtain ⟨hκ, hG⟩ : combinatoricsGraphDef_670 g ^ (g + 2) ≠ 0 ∧
      (Matrix.of fun i j => combinatoricsGraphDef_456 {j} M (E i)).det ≠ 0 := by
    rw [matrixDetDef_70] at hE
    exact ⟨left_ne_zero_of_mul hE, right_ne_zero_of_mul hE⟩
  have hN : (absDef_216 g).mapMatrix J.toBlocks₂₂ = Matrix.of fun o o' : Option (Fin g) =>
      o'.elim (combinatoricsGraphDef_456 0 M (matrixLinearDef_178 hM E o)) fun j =>
        (2 * Real.pi * Complex.I : ℂ) • (combinatoricsGraphDef_670 g * combinatoricsGraphDef_456 {j} M (matrixLinearDef_178 hM E o)) := by
    ext o o'
    rcases o' with _ | j
    · simp [J, Matrix.toBlocks₂₂, matrixLinearDef_1500, matrix_linear_eq_lem_3022, matrix_linear_eq_lem_9660]
    · simp [J, Matrix.toBlocks₂₂, matrixLinearDef_1500, matrix_linear_eq_lem_6630, matrix_linear_eq_lem_9660,
        matrix_linear_eq_lem_6524]
  have h_det_ne_zero_hyp_38 : absDef_216 g J.toBlocks₂₂.det ≠ 0 := by
    rw [AlgHom.map_det, hN, det_eq_of_matrix_lem_226 _ fun j => by
      simp [matrixLinearDef_178, matrix_linear_prop_lem_1274]]
    have hsub : (Matrix.of fun o o' : Option (Fin g) =>
        o'.elim (combinatoricsGraphDef_456 0 M (matrixLinearDef_178 hM E o)) fun j =>
          (2 * Real.pi * Complex.I : ℂ) • (combinatoricsGraphDef_670 g * combinatoricsGraphDef_456 {j} M (matrixLinearDef_178 hM E o))).submatrix
          some some = (algebraMap ℂ (combinatoricsGraphDef_64 g) (2 * Real.pi * Complex.I) * combinatoricsGraphDef_670 g) •
        Matrix.of fun i j => combinatoricsGraphDef_456 {j} M (E i) := by
      ext i j
      simp [matrixLinearDef_178, Algebra.smul_def, mul_assoc]
    rw [hsub, Matrix.det_smul]
    refine mul_ne_zero (matrix_linear_prop_lem_756 hM) (mul_ne_zero (pow_ne_zero _ ?_) hG)
    refine mul_ne_zero ?_ (fun h => hκ (by rw [h, zero_pow (by omega)]))
    exact (map_ne_zero_iff _ (algebraMap ℂ (combinatoricsGraphDef_64 g)).injective).2 Complex.two_pi_I_ne_zero
  rw [diff_det_eq_of_matrix_lem_6]
  refine mul_ne_zero ((map_ne_zero_iff _ inj_eq_zero_lem_2).2 hbase) fun h => h_det_ne_zero_hyp_38 ?_
  rw [h, map_zero]

private theorem convex_exists_lem : IsPreconnected (absDef_116 g : Set (combinatoricsGraphDef_252 g → ℂ)) :=
  (show Convex ℝ (absDef_116 g : Set (combinatoricsGraphDef_252 g → ℂ)) from
    fun _ hx _ hy _ _ ha hb hab => convex_matrix_abs_prop_lem hx hy ha hb hab).isPreconnected

theorem matrix_linear_eq_lem_10808 (hM : 0 < M) {f : Frame g M} (hf : combinatoricsGraphDef_520 M f ≠ 0)
    {E : Fin g → CoreArithmeticNs3768 g M} (hE : matrixDetDef_70 M E ≠ 0) : ∃ c : Fin (g + 1) → CoreArithmeticNs3768 g M,
    AlgebraicIndependent ℚ
      (Sum.elim (fun i => coreArithmeticDef_1292 g (wittSubspaceDef_198 M (f i))) fun j => coreArithmeticDef_2682 M (c j)) := by
  classical
  refine ⟨fun k => matrixLinearDef_178 hM E (finSuccEquiv g k), ?_⟩
  have hC : AlgebraicIndependent ℂ (matrixLinearDef_1500 hM f E) :=
    PolynomialRingsNs260.MatrixLinearNs2920.matrix_linear_prop_lem_2394 convex_exists_lem
      (matrix_linear_ne_zero_lem_620 hM hf hE)
  have hF := (hC.map' (f := IsScalarTower.toAlgHom ℂ (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g))
    (IsFractionRing.injective _ _)).restrictScalars (R := ℚ) (algebraMap ℚ ℂ).injective
  have hc := hF.comp (Sum.map id (finSuccEquiv g))
    (Sum.map_injective.2 ⟨Function.injective_id, (finSuccEquiv g).injective⟩)
  convert hc using 1
  funext i
  rcases i with i | k
  · exact IsFractionRing.lift_algebraMap (g := (injDef_124 g).toRingHom) inj_eq_lem_94 _
  · rfl

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
