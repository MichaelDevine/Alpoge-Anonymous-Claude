import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.Matrix.MatrixComplexExpEq7
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq7
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
set_option autoImplicit false

open aux_sym_2950.T AuxNs2092.K Matrix
theorem aux_sym_3085.P.aux_sym_1796 : aux_sym_3085.auxDef_8021 := by
  intro g h Λ W N s hl
  obtain ⟨H, hH, k⟩ := aux_sym_3085.P.MatrixComplexNs14.aux_sym_7531 s.1 s.2
  replace k (a b) : (aux_sym_106 H (aux_sym_5201 W a) (aux_sym_5201 W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, e⟩ := MvpolyMatrixNs57.aux_sym_5811 s hH k
  obtain ⟨Λ', -, t⟩ := ring_hom_complex_iff_lem_7 s
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  have p (z w) : aux_sym_106 (Nᴴ * H * N) z w = aux_sym_106 H (N *ᵥ z) (N *ᵥ w) := aux_sym_3085.P.MatrixComplexNs14.pull H N z w
  have v (a) : Complex.exp (Real.pi / 2 * f (aux_sym_5201 W a)) • aux_sym_7047 4 W (aux_sym_5201 W a) = Complex.exp (Real.pi / 2 * aux_sym_106 H (aux_sym_5201 W a) (aux_sym_5201 W a)) • aux_sym_317 4 W a := by
    rw [e, aux_sym_3085.P.MatrixComplexNs14.aux_decl_150, s.aux_eq_lem_3278, smul_smul, ex]
  have aux_sym_2809 : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z := (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  refine ⟨Nᴴ * H * N, fun z => Complex.exp (Real.pi / 2 * f (N *ᵥ z)) • aux_sym_7047 4 W (N *ᵥ z), ⟨isHermitian_conjTranspose_mul_mul N hH,
    (((d.comp aux_sym_2809).const_mul _).cexp).smul (t.diff.comp aux_sym_2809), fun l m => ⟨1, norm_one, fun z => ?_⟩⟩, fun z w b b' u u' => by rw [p, ← u, ← u', k],
    fun z b u => ⟨Complex.exp (Real.pi / 2 * aux_sym_106 H (aux_sym_5201 W b) (aux_sym_5201 W b)), Complex.exp_ne_zero _, by beta_reduce; rw [← u]; exact v b⟩⟩
  obtain ⟨b, m, u⟩ := hl l m
  obtain ⟨l', rfl⟩ := MvpolyMatrixNs57.aux_sym_9014 m
  obtain ⟨a, u'⟩ := P.surjective (N *ᵥ z)
  rw [hP] at u'
  beta_reduce
  rw [p, p, mulVec_add, ← u, ← u', v a, ← aux_eq_lem_8190, v, s.aux_eq_lem_8871 (by decide), aux_eq_lem_8190, MvpolyMatrixNs57.eq_of_complex_lem_586, MvpolyMatrixNs57.complex_eq_lem_631 hH (aux_sym_5201 W a) (aux_sym_5201 W (aux_sym_5846 l')), smul_smul, smul_smul, ex,
    aux_sym_3085.P.MatrixComplexNs14.e2 _ _ _ (k _ _)]
