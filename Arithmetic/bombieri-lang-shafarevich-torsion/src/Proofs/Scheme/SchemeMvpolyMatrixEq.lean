import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.Scheme.SchemeMatrixSubmoduleEq
import Proofs.MvPolynomial.MvpolyMatrixFinrankNeZero2
import Proofs.Scheme.SchemeMatrixSubmoduleNeZero
import Proofs.MvPolynomial.MvpolyPolyMatrix38
import Proofs.Matrix.MatrixRingHomComplexEq2

namespace aux_sym_4240.aux_sym_4831

open aux_sym_3715 aux_sym_3715.B.G
open AuxNs1944 AuxNs372 Filter Topology Matrix CategoryTheory AlgebraicGeometry
open aux_sym_4191 (complexDef_566)
variable {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type} [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ aux_sym_3628 A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : aux_sym_3628 A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem eq_of_complex_lem_845 {x y : ι → ℂ} (h : complexDef_566 x y) (i j : ι) : x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem iff_of_complex_lem_51 {x y : ι → ℂ} (h : complexDef_566 x y) (j : ι) : x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem aux_lem_30204 (k : RingHomComplexDerivStruct t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : AuxNs3923.AuxNs79 π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : aux_sym_3628 A σ, ⊤ ≤ Q.aux_decl_92 ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r => ev Q.aux_decl_92 V (t r)) P = 0 := by
  classical
  have aux_sym_3558 : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have aux_sym_3724 : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp aux_sym_3558) i
  have aux_sym_5420 : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    AuxNs2092.K.complex_of_deriv_lem_4 isOpen_univ (aux_sym_3724 i).differentiableOn a trivial
  obtain ⟨C, hC, aux_sym_5201⟩ := compact_mem_of_submodule_norm_lem_2 s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).aux_decl_92 V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).aux_decl_92 V (t r)) P = 0 := fun p => by
    refine aux_sym_807 (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact of_complex_analytic_lem_14 (aux_sym_5420 p.1) (aux_sym_5420 p.2)
      | some r => exact of_complex_lem_789 k (t r)
    · obtain ⟨y, hy, m⟩ := aux_sym_5201 z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, eq_of_complex_lem_845 b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, eq_of_complex_lem_845 b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none => exact (aux_sym_5420 i z).continuousAt.div (aux_sym_5420 j z).continuousAt ((iff_of_complex_lem_51 b j).1 n)
  | some r => exact ((k.aux_sym_5811 V (t r)).2.differentiableAt ((k.aux_sym_5811 V (t r)).1.mem_nhds hQ)).continuousAt

theorem matrix_complex_eq_of_submodule_lem (k : RingHomComplexDerivStruct t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : AuxNs3923.AuxNs79 π f)
    (e' : AuxNs3923.AuxNs79 π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ} (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → complexDef_566 (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, aux_sym_3628.map A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := aux_lem_30204 k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ := matrix_complex_eq_of_mvpoly_lem_3 e' (m.comp (κ.comp ((aux_sym_3628.map A _ c').comp u)))
    (τ := fun z r => ev (u z).aux_decl_92 V (t r)) (analyticAt_pi_iff.2 fun j =>
      AuxNs2092.K.complex_of_deriv_lem_4 (k.aux_sym_5811 V (t j)).1 (k.aux_sym_5811 V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.aux_sym_5811 V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := aux_sym_5868.aux_lem_29786 hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.aux_sym_1139 (κ (aux_sym_3628.map A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (iff_of_complex_lem_51 p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (aux_sym_3628.map A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (eq_of_complex_lem_845 p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : aux_sym_3628.map A _ c' (u x) = Q := by
    rw [← hx, eq_of_ring_hom_lem_227 (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply aux_sym_3628.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.aux_decl_92 = _
    simp
  rw [← this]
  rfl

end aux_sym_4240.aux_sym_4831
