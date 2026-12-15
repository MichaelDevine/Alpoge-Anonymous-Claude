module
public import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28
public import Proofs.MatrixLinear.AbelianHeightsLiftMatrixLinear352
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs424

open MvPolynomial Arithmetic2.AbelianHeights Arithmetic2.PolynomialRingsNs260 Matrix Complex

variable {g M : ℕ}

theorem witt_subspace_eq_of_mvpoly_poly_lem_184 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem matrix_linear_eq_of_mvpoly_poly_lem_328 {σ A : Type} [CommRing A] {w : σ → ℕ} {d : ℕ}
    {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w d) (κ : A) (x : σ → A) :
    aeval (fun l => κ ^ w l * x l) P = κ ^ d * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, w i * m i = d := by
    rw [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, hw]
  ring

private theorem matrix_linear_eq_lem_7376 {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : MatrixLinearNs2920 U}
    (h : ∀ x, MatrixLinearNs2920.value_2 x F = MatrixLinearNs2920.value_2 x G) : F = G :=
  Subtype.ext (funext h)

def mvpolyPolyDef_1060 (R : CoreArithmeticNs3768 g M → MatrixStruct28 g M → MatrixStruct28 g M → CoreArithmeticNs3768 g M →
    MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ) (a : CoreArithmeticNs3768 g M) (e e' : MatrixStruct28 g M)
    (c : CoreArithmeticNs3768 g M) : CoreArithmeticStruct348 g :=
  aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (algebraMap ℂ (CoreArithmeticStruct348 g) (matrixLinearDef_1310 M)) (matrixLinearDef_1528 0 M))
    (R a e e' c)

theorem sum_eq_zero_of_mvpoly_poly_lem_2 {s : ℕ} {R : CoreArithmeticNs3768 g M → MatrixStruct28 g M → MatrixStruct28 g M →
    CoreArithmeticNs3768 g M → MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ} (hR : IsMvpolyPolyPropPred154 s R)
    (a : CoreArithmeticNs3768 g M) (e e' : MatrixStruct28 g M) :
    ∑ c, mvpolyPolyDef_1060 R a e e' c * matrixLinearDef_1528 0 M c = 0 ∧
      ∀ j k, (2 : CoreArithmeticStruct348 g) ^ g * matrixLinearDef_1528 0 M a ^ 2 *
        (matrixLinearDef_1528 {j} M e.1 * matrixLinearDef_1528 {k} M e'.1 + matrixLinearDef_1528 {k} M e.1 * matrixLinearDef_1528 {j} M e'.1) =
          ∑ c, mvpolyPolyDef_1060 R a e e' c * matrixLinearDef_1528 {j, k} M c := by
  let h_step_hyp_13838 : CoreArithmeticNs3768 g M → combinatoricsGraphDef_64 g := fun c =>
    aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M)) (combinatoricsGraphDef_456 0 M))
      (R a e e' c)
  have hρ : ∀ c, mvpolyPolyDef_1060 R a e e' c = injDef_124 g (h_step_hyp_13838 c) := by
    intro c
    rw [mvpolyPolyDef_1060, show injDef_124 g (h_step_hyp_13838 c) = (injDef_124 g).toRingHom (h_step_hyp_13838 c) from rfl]
    dsimp only [h_step_hyp_13838]
    erw [witt_subspace_eq_of_mvpoly_poly_lem_184]
    congr 2
    funext o
    cases o with
    | none => exact ((injDef_124 g).commutes _).symm
    | some b => rfl
  have zmodDef_48 : ∀ (x : absDef_104 g) c, MatrixLinearNs2920.value_2 x (h_step_hyp_13838 c) =
      aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M) (matrixDef_668 M (matrixDef_182 x.1)))
        (R a e e' c) := by
    intro x c
    rw [show MatrixLinearNs2920.value_2 x (h_step_hyp_13838 c) = (MatrixLinearNs2920.value_2 x).toRingHom (h_step_hyp_13838 c) from rfl]
    dsimp only [h_step_hyp_13838]
    erw [witt_subspace_eq_of_mvpoly_poly_lem_184]
    congr 2
    funext o
    cases o with
    | none => exact (MatrixLinearNs2920.value_2 x).commutes _
    | some b =>
      show matrixDef_900 0 M (matrixDef_182 x.1) 0 b = matrixDef_668 M (matrixDef_182 x.1) b
      rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98]
  have h_step_hyp_34084 : ∀ (x : absDef_104 g) (s' : Multiset (Fin g)) (b : CoreArithmeticNs3768 g M),
      MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_456 s' M b) = matrixDef_900 s' M (matrixDef_182 x.1) 0 b := fun _ _ _ => rfl
  obtain ⟨-, H⟩ := hR a e e'
  constructor
  · have key : ∑ c, h_step_hyp_13838 c * combinatoricsGraphDef_456 0 M c = 0 := by
      refine matrix_linear_eq_lem_7376 fun x => ?_
      simp only [map_sum, map_mul, map_zero, zmodDef_48, h_step_hyp_34084]
      have h := (H _ x.2).1
      simp only [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98] at h ⊢
      exact h
    have := congrArg (injDef_124 g) key
    simp only [map_sum, map_mul, map_zero] at this
    simp only [hρ]
    exact this
  · intro j k
    have key : (2 : combinatoricsGraphDef_64 g) ^ g * combinatoricsGraphDef_456 0 M a ^ 2 *
        (combinatoricsGraphDef_456 {j} M e.1 * combinatoricsGraphDef_456 {k} M e'.1 + combinatoricsGraphDef_456 {k} M e.1 * combinatoricsGraphDef_456 {j} M e'.1) =
          ∑ c, h_step_hyp_13838 c * combinatoricsGraphDef_456 {j, k} M c := by
      refine matrix_linear_eq_lem_7376 fun x => ?_
      simp only [map_sum, map_mul, map_add, map_pow, map_ofNat, zmodDef_48, h_step_hyp_34084]
      have h := (H _ x.2).2 j k
      simp only [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98, mvpolyPolyMatrixDef] at h ⊢
      exact h
    have := congrArg (injDef_124 g) key
    simp only [map_sum, map_mul, map_add, map_pow, map_ofNat] at this
    simp only [hρ]
    exact this

theorem sum_eq_of_mvpoly_poly_lem_100 {s : ℕ} {R : CoreArithmeticNs3768 g M → MatrixStruct28 g M →
    MatrixStruct28 g M → CoreArithmeticNs3768 g M → MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ}
    (hR : IsMvpolyPolyPropPred154 s R) (a : CoreArithmeticNs3768 g M) (e e' : MatrixStruct28 g M) :
    ((2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M a) ^ 2) • (matrixLinearDef_1090 g • submoduleDef_224 M e.1 e'.1) =
      ∑ c, aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (algebraMap ℂ (CoreArithmeticStruct348 g) (matrixLinearDef_1310 M))
        fun b => injDef_124 g (matrixSumMatrixDef_10 M b)) (R a e e' c) • matrixLinearDef_148 M c := by
  obtain ⟨H0, H2⟩ := sum_eq_zero_of_mvpoly_poly_lem_2 hR a e e'
  have hhom : ∀ c, aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (algebraMap ℂ (CoreArithmeticStruct348 g) (matrixLinearDef_1310 M))
      fun b => injDef_124 g (matrixSumMatrixDef_10 M b)) (R a e e' c) = matrixLinearDef_1090 g ^ 3 * mvpolyPolyDef_1060 R a e e' c := by
    intro c
    rw [mvpolyPolyDef_1060, ← matrix_linear_eq_of_mvpoly_poly_lem_328 ((hR a e e').1 c).2]
    congr 2
    funext o
    cases o with
    | none => simp
    | some b => simp [matrix_linear_eq_lem_4208]
  simp only [hhom]
  simp only [matrix_linear_eq_lem_4208]
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [submoduleDef_224, Option.elim_none, mul_zero, matrix_linear_eq_lem_1278]
    have h' : ∑ c, matrixLinearDef_1090 g ^ 3 * mvpolyPolyDef_1060 R a e e' c * matrixLinearDef_1528 0 M c = 0 := by
      rw [← mul_zero (matrixLinearDef_1090 g ^ 3), ← H0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [h', mul_zero]
  | some p =>
    simp only [submoduleDef_224, Option.elim_some, matrix_linear_eq_lem_8666]
    have := congrArg (matrixLinearDef_1090 g ^ 4 * matrixLinearDef_370 g * ·) (H2 p.1.1 p.1.2)
    simp only [Finset.mul_sum] at this
    convert this using 1
    · ring
    · exact Finset.sum_congr rfl fun c _ => by ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs424
