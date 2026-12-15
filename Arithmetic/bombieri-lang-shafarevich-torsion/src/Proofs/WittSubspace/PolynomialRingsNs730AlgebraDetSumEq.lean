module
public import Proofs.SchemesCurves.PolynomialRingsNs730LawsSchemesCurvesEq
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrix596

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs730
open MvPolynomial Matrix Arithmetic2.PolynomialRingsNs260

section Algebra
variable {n A : Type} [Fintype n] [DecidableEq n] [CommRing A]

theorem det_sum_eq_of_matrix_lem_44 (N : Matrix n n A) (w : n → A) (k : n) :
    N.det * w k = ∑ j, (N.updateRow j w).det * N j k := by
  have h := congrFun (mulVec_cramer Nᵀ w) k
  simp only [mulVec, dotProduct, transpose_apply, cramer_apply, updateCol_transpose, det_transpose,
    Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matrix_det_card_eq_lem (N B : Matrix n n A) :
    (Matrix.of fun i j => (N.updateRow j (B i)).det).det = B.det * N.det ^ (Fintype.card n - 1) := by
  have h : (Matrix.of fun i j => (N.updateRow j (B i)).det) = B * (adjugate Nᵀ)ᵀ := by
    ext i j
    rw [of_apply, mul_apply, ← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, det_mul, det_transpose, det_adjugate, det_transpose]

theorem witt_subspace_eq_of_mvpoly_poly_lem_414 {σ : Type} {w : σ → ℕ} {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous w d) (κ : A) (y : σ → A) :
    aeval (fun i => κ ^ w i * y i) P = κ ^ d * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = d := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show ∑ i ∈ m.support, w i * m i = ∑ i ∈ m.support, m i * w i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

end Algebra

theorem witt_subspace_eq_of_mvpoly_poly_lem_276 {σ S S' : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S'] (h : S →+* S')
    (x : σ → S) (P : MvPolynomial σ ℤ) : aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

variable {g M : ℕ}

theorem witt_subspace_eq_lem_1330 {F G : combinatoricsGraphDef_64 g} (h : ∀ p : absDef_104 g, MatrixLinearNs2920.value_2 p F = MatrixLinearNs2920.value_2 p G) :
    F = G :=
  Subtype.ext (funext h)

theorem witt_subspace_eq_lem_482 (c : CoreArithmeticNs3768 g M) (p : absDef_104 g) :
    MatrixLinearNs2920.value_2 p (matrixSumMatrixDef_10 M c) = p.1 none * matrixDef_668 M (matrixDef_182 p.1) c :=
  combinatorics_graph_eq_lem_210 M c p

theorem witt_subspace_eq_lem_402 (E : Fin g → CoreArithmeticNs3768 g M) (p : absDef_104 g) :
    MatrixLinearNs2920.value_2 p (matrixDetDef_70 M E) = p.1 none ^ (g + 2) * matrixDetMatrixDef_14 M (matrixDef_182 p.1) E :=
  combinatorics_graph_eq_lem_3500 M E p

variable (T : PolynomialRingsNs1592 g M)

theorem witt_subspace_eq_of_mvpoly_poly_lem_234 (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : T.ρ P = aeval (fun l => T.ρ (X l)) P := by
  have h : T.ρ = (aeval fun l => T.ρ (X l)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (T.ρ.comp C)
      ((aeval fun l => T.ρ (X l)).toRingHom.comp C)) r) fun l => by simp
  exact RingHom.congr_fun h P

variable {R : CoreArithmeticNs3768 g M → MatrixStruct28 g M → MatrixStruct28 g M → CoreArithmeticNs3768 g M →
  MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ}

def mvpolyPolyDef_410 (R : CoreArithmeticNs3768 g M → MatrixStruct28 g M → MatrixStruct28 g M → CoreArithmeticNs3768 g M →
    MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ) (a : CoreArithmeticNs3768 g M) (e e' : MatrixStruct28 g M)
    (c : CoreArithmeticNs3768 g M) : combinatoricsGraphDef_64 g :=
  aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M)) (matrixSumMatrixDef_10 M))
    (R a e e' c)

theorem witt_subspace_eq_of_mvpoly_poly_lem_52 (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : (mvpolyPolyDef_358 T R U).E)
    (c : T.cone.θ) : T.ρ ((mvpolyPolyDef_358 T R U).R a e e' c) =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (mvpolyPolyDef_410 R (T.val_fld_4770 a) e e' (T.val_fld_4770 c)) := by
  change T.ρ (aeval _ (R (T.val_fld_4770 a) e e' (T.val_fld_4770 c))) = _
  unfold mvpolyPolyDef_410
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_276, ← witt_subspace_eq_of_mvpoly_poly_lem_276]
  congr 2
  funext o
  cases o with
  | none => simp [T.prop_fld_2170, IsScalarTower.algebraMap_apply ℂ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)]
  | some b => simp [T.prop_fld_1262]

theorem witt_subspace_eq_lem_2464 {s : ℕ} (hR : IsMvpolyPolyPropPred154 s R) (p : absDef_104 g) (a e e' c) :
    MatrixLinearNs2920.value_2 p (mvpolyPolyDef_410 R a e e' c) = p.1 none ^ 3 *
      aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M) (matrixDef_668 M (matrixDef_182 p.1)))
        (R a e e' c) := by
  show (MatrixLinearNs2920.value_2 p : combinatoricsGraphDef_64 g →+* ℂ) (aeval _ _) = _
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_276, ← witt_subspace_eq_of_mvpoly_poly_lem_414 ((hR a e e').1 c).2]
  congr 2
  funext o
  cases o with
  | none =>
    show MatrixLinearNs2920.value_2 p (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M)) = p.1 none ^ 0 * matrixLinearDef_1310 M
    simp
  | some b =>
    show MatrixLinearNs2920.value_2 p (matrixSumMatrixDef_10 M b) = p.1 none ^ 1 * matrixDef_668 M (matrixDef_182 p.1) b
    rw [witt_subspace_eq_lem_482, pow_one]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs730
