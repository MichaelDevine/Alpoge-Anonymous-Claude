module
public import Proofs.WittSubspace.PolynomialRingsNs106System
public import Proofs.PolynomialRings.DerivationChainDerivEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.ConvexMeasureNs80
open MvPolynomial Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.Derivation

theorem sum_eq_lem_722 {ι A : Type} [CommRing A] [Algebra ℚ A] (s : Finset ι) (g : ι → A)
    (D : ι → Derivation ℚ A A) (y : A) : (∑ j ∈ s, g j • D j) y = ∑ j ∈ s, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

variable (S : System) (lead : S.B → S.σ)

def mvpolyPolyIdealDef_178 (i : S.ν) : MvPolynomial (S.σ ⊕ S.ν) ℚ := map (algebraMap ℤ ℚ) (S.ρ i)

def mvpolyPolyIdealDef_156 : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Ideal.span (Set.range (mvpolyPolyIdealDef_178 S) ∪ Set.range fun s : S.σ => X (.inl (lead (S.β (.inl s)))) - 1)

def mvpolyPolyMatrixDef_102 : Matrix S.ν S.ν (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Matrix.of fun i j => pderiv (.inr j) ((mvpolyPolyIdealDef_178 S) i)

def mvpolyPolyMatrixDef_92 (t : S.σ) : S.σ ⊕ S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ :=
  Sum.elim (fun s => if s = t then (mvpolyPolyMatrixDef_102 S).det else 0)
    (-(Matrix.mulVec (mvpolyPolyMatrixDef_102 S).adjugate fun i => pderiv (.inl t) ((mvpolyPolyIdealDef_178 S) i)))

def mvpolyPolyDerivDef_8 (t : S.σ) : Derivation ℚ (MvPolynomial (S.σ ⊕ S.ν) ℚ) (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  ∑ l, (mvpolyPolyMatrixDef_92 S) t l • pderiv l

theorem deriv_sum_eq_of_mvpoly_poly_lem_12 (t : S.σ) (q : MvPolynomial (S.σ ⊕ S.ν) ℚ) :
    (mvpolyPolyDerivDef_8 S) t q = ∑ l, (mvpolyPolyMatrixDef_92 S) t l * pderiv l q :=
  sum_eq_lem_722 _ _ _ _

theorem deriv_eq_zero_lem_128 (t : S.σ) (l : S.σ ⊕ S.ν) : (mvpolyPolyDerivDef_8 S) t (X l) = (mvpolyPolyMatrixDef_92 S) t l := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_12]
  simp [pderiv_X, Pi.single_apply]

theorem matrix_det_deriv_eq_zero_lem_2 (t : S.σ) (i : S.ν) : (mvpolyPolyDerivDef_8 S) t ((mvpolyPolyIdealDef_178 S) i) = 0 := by
  have h : Matrix.mulVec (mvpolyPolyMatrixDef_102 S) (Matrix.mulVec (mvpolyPolyMatrixDef_102 S).adjugate fun i => pderiv (.inl t) ((mvpolyPolyIdealDef_178 S) i)) =
      (mvpolyPolyMatrixDef_102 S).det • fun i => pderiv (.inl t) ((mvpolyPolyIdealDef_178 S) i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : ∀ w : S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ,
      Matrix.mulVec (mvpolyPolyMatrixDef_102 S) w = (mvpolyPolyMatrixDef_102 S).det • (fun i => pderiv (.inl t) ((mvpolyPolyIdealDef_178 S) i)) →
      ∑ x, w x * pderiv (.inr x) ((mvpolyPolyIdealDef_178 S) i) = (mvpolyPolyMatrixDef_102 S).det * pderiv (.inl t) ((mvpolyPolyIdealDef_178 S) i) := by
    intro w hw
    have := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [deriv_sum_eq_of_mvpoly_poly_lem_12, Fintype.sum_sum_type]
  simp only [mvpolyPolyMatrixDef_92, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, Finset.sum_neg_distrib]
  rw [key _ h]
  ring

theorem matrix_linear_ne_lem_70 (hl : S.IsWittSubspaceEqPred1426 lead) (t : S.WittSubspaceNs64 lead) (s : S.σ) : lead (S.β (.inl s)) ≠ t.1 := by
  intro h
  apply t.2
  have := hl s
  rw [h] at this
  rw [this, h]

theorem matrix_linear_mem_lem_1622 (hl : S.IsWittSubspaceEqPred1426 lead) (t : S.WittSubspaceNs64 lead) :
    ∀ a ∈ (mvpolyPolyIdealDef_156 S) lead, (mvpolyPolyDerivDef_8 S) t.1 a ∈ (mvpolyPolyIdealDef_156 S) lead := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · rw [matrix_det_deriv_eq_zero_lem_2]; exact zero_mem _
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, deriv_eq_zero_lem_128]
      simp only [mvpolyPolyMatrixDef_92, Sum.elim_inl, if_neg ((matrix_linear_ne_lem_70 S) lead hl t s)]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

theorem matrix_det_eq_of_mvpoly_poly_lem_32 {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) :
    aeval x (mvpolyPolyMatrixDef_102 S).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [mvpolyPolyMatrixDef_102, mvpolyPolyIdealDef_178, pderiv_map, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [aeval_map_algebraMap]

theorem matrix_linear_eq_lem_2126 {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) (i : S.ν) :
    aeval x ((mvpolyPolyIdealDef_178 S) i) = aeval x (S.ρ i) := by
  rw [mvpolyPolyIdealDef_178, aeval_map_algebraMap]

end Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.ConvexMeasureNs80
