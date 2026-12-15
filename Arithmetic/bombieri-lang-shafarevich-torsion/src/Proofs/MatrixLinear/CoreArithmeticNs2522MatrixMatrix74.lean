import Proofs.MatrixLinear.CoreArithmeticNs2522Submodule188

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ}

def matrixMatrixDef_74 (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ := (blockDiagonal Ω).submatrix ε ε

def IsMvpolyPolyCoeffLePred {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
theorem sum_eq_lem_488 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

theorem matrix_linear_eq_of_matrix_lem_932 {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R) (x : Fin h → R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k => x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
theorem matrix_linear_iff_lem_82 {R : Type} (x : I → (Fin g → R) × (Fin g → R)) : ∃ a, ∀ i, IsMvpolyPolyCoeffLePred ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [IsMvpolyPolyCoeffLePred]⟩

omit [Fintype I] [DecidableEq I] in
theorem matrix_linear_iff_lem_178 (a : PolynomialRingsStruct384 (Fin h)) : a ∈ MatrixLinearNs2444 (Fin h) ↔ ∀ i, IsMvpolyPolyCoeffLePred ε i a ∈ MatrixLinearNs2444 (Fin g) := by
  simp only [MatrixLinearNs2444, IsMvpolyPolyCoeffLePred, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem matrix_linear_eq_lem_10476 (h_step_hyp_61992 : ∀ i, MatrixLinearNs1282 (Ω i)) : MatrixLinearNs1282 (matrixMatrixDef_74 ε Ω) := by
  have hs : (matrixMatrixDef_74 ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (h_step_hyp_61992 i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (matrixMatrixDef_74 ε Ω).map Complex.im = (blockDiagonal fun i => (Ω i).map Complex.im).submatrix ε ε := by
    rw [matrixMatrixDef_74, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, sum_eq_lem_488 ε]
  simp only [matrix_linear_eq_of_matrix_lem_932]
  refine Finset.sum_pos' (fun i _ => (h_step_hyp_61992 i).2.posSemidef.dotProduct_mulVec_nonneg fun k => x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (h_step_hyp_61992 _).2.dotProduct_mulVec_pos (x := fun k => x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem sum_eq_lem_2208 (a b : PolynomialRingsStruct384 (Fin h)) : IsMatrixSumEqPred2 a b = ∑ i, IsMatrixSumEqPred2 (IsMvpolyPolyCoeffLePred ε i a) (IsMvpolyPolyCoeffLePred ε i b) := by
  simp only [IsMatrixSumEqPred2, sum_eq_lem_488 ε a.1, sum_eq_lem_488 ε a.2, Finset.sum_sub_distrib, IsMvpolyPolyCoeffLePred]

omit [DecidableEq I] in
theorem sum_prod_eq_lem_82 (a b : V (Fin h)) : sym a b = ∑ i, sym (IsMvpolyPolyCoeffLePred ε i a) (IsMvpolyPolyCoeffLePred ε i b) := by
  simp only [sym, sum_eq_lem_488 ε a.1, sum_eq_lem_488 ε a.2, Finset.sum_sub_distrib, IsMvpolyPolyCoeffLePred]

omit [DecidableEq I] in
theorem matrix_sum_prod_eq_lem (t : I → ℂ) : ex (∑ i, t i) = ∏ i, ex (t i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem matrix_linear_eq_lem_11920 : ∃ Q : PolynomialRingsStruct384 (Fin h) ⧸ MatrixLinearNs2444 (Fin h) ≃+ (I → PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g)),
    ∀ (a : PolynomialRingsStruct384 (Fin h)) i, Q a i = (IsMvpolyPolyCoeffLePred ε i a : PolynomialRingsStruct384 (Fin g)) := by
  let φ : PolynomialRingsStruct384 (Fin h) →+ (I → PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (IsMvpolyPolyCoeffLePred ε i a : PolynomialRingsStruct384 (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := matrix_linear_iff_lem_82 ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : MatrixLinearNs2444 (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [matrix_linear_iff_lem_178 ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem finrank_prod_eq_lem_10 {F : I → V (Fin g) → ℂ} (hF : ∀ i, MatrixLinearNs1424 (Ω i) (MatrixLinearNs2444 _) q (F i)) :
    MatrixLinearNs1424 (matrixMatrixDef_74 ε Ω) (MatrixLinearNs2444 _) q fun x => ∏ i, F i (IsMvpolyPolyCoeffLePred ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : V (Fin h)) (i : I) :
      (fun k => convex_measure_exists_lem_240 (matrixMatrixDef_74 ε Ω) a (ε.symm (k, i))) = convex_measure_exists_lem_240 (Ω i) (IsMvpolyPolyCoeffLePred ε i a) :=
    congrArg (· + artinGaloisDef_132 (IsMvpolyPolyCoeffLePred ε i a).2) (matrix_linear_eq_of_matrix_lem_932 ε Ω (artinGaloisDef_132 a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, sum_eq_lem_488 ε (artinGaloisDef_132 a.1), Finset.mul_sum, matrix_sum_prod_eq_lem, Finset.prod_mul_distrib]
    rfl
  · simp only [mvpoly_poly_eq_lem_4, sum_prod_eq_lem_82 ε, Complex.ofReal_sum, Finset.mul_sum, matrix_sum_prod_eq_lem, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((matrix_linear_iff_lem_178 ε l).1 hl i)) (IsMvpolyPolyCoeffLePred ε i a)

omit [DecidableEq I] in
theorem prod_ne_zero_lem_32 {F : I → V (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : V (Fin h) => ∏ i, F i (IsMvpolyPolyCoeffLePred ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := matrix_linear_iff_lem_82 ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end CoreArithmeticNs2522
