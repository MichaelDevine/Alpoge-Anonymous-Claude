import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme178
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyNe
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly562
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly306
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly470
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart18
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly1130

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem mvpoly_poly_matrix_eq_lem_38 (k : Type u) [Field k] (M n q : ℕ)
    (lift : Fin q → MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u, 0} (Fin M)), ⊤))
    (s : Fin q → Fin n) :
    schemesCurvesDef_670 k M n q (fun j => mvpolyPolyDef_306 k M n (lift j)) s =
      mvpolyPolyDef_306 k M n
        (Matrix.det (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j))) := by
  have key : ∀ i j : Fin q,
      mvpolyPolyMatrixDef_102 k M n q (fun j => mvpolyPolyDef_306 k M n (lift j)) s i j =
        (mvpolyPolyDef_1104 k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm
          (mvpolyPolyDef_306 k M n (MvPolynomial.pderiv (s i) (lift j))) := by
    intro i j
    have h0 : mvpolyPolyDef_562 k M n q (fun j => mvpolyPolyDef_306 k M n (lift j)) j
        = (mvpolyPolyDef_1104 k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (mvpolyPolyDef_306 k M n (lift j)) := rfl
    rw [mvpoly_poly_deriv_eq_lem_98, h0]
    exact mvpoly_poly_deriv_eq_lem_256 k M n (s i) (lift j)
  have h_eq_hyp_8270 : mvpolyPolyMatrixDef_102 k M n q (fun j => mvpolyPolyDef_306 k M n (lift j)) s =
      ((((mvpolyPolyDef_1104 k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          (mvpolyPolyDef_306 k M n)).mapMatrix)
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j)) := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact key i j
  show mvpolyPolyDef_1104 k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (mvpolyPolyMatrixDef_102 k M n q (fun j => mvpolyPolyDef_306 k M n (lift j)) s).det = _
  rw [h_eq_hyp_8270, ← RingHom.map_det]
  simp

theorem schemes_curves_prop_of_mvpoly_poly_lem_28 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n q : ℕ) (b : Fin n → B')
    (he : e ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)) = polynomial_rings_eq_lem_1446)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (lift : Fin q → MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u, 0} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j)
    (s : Fin q → Fin n) :
    (schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop
        (schemesCurvesDef_670 k M n q (fun j => mvpolyPolyDef_306 k M n (lift j)) s) =
      (Scheme.ΓSpecIso B').inv
        (Matrix.det (Matrix.of fun i j : Fin q =>
          MvPolynomial.eval₂ σ.hom b ((MvPolynomial.pderiv (s i)) (rel j)))) := by
  have mvpoly_poly_coeff_eq_lem_106 : ∀ i j : Fin q,
      (MvPolynomial.map (CommRingCat.Hom.hom (Scheme.Hom.appTop e)))
          (MvPolynomial.pderiv (s i) (lift j)) = MvPolynomial.pderiv (s i) (rel j) := by
    intro i j
    rw [← MvPolynomial.pderiv_map, hlift j]
  have hM1 : ((MvPolynomial.map (CommRingCat.Hom.hom (Scheme.Hom.appTop e))).mapMatrix
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j)))
      = Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j) := by
    refine Matrix.ext fun i j => ?_
    simpa [RingHom.mapMatrix_apply] using mvpoly_poly_coeff_eq_lem_106 i j
  have hM2 : ((MvPolynomial.eval₂Hom (CommRingCat.Hom.hom σ) b).mapMatrix
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j)))
      = Matrix.of fun i j : Fin q =>
          MvPolynomial.eval₂ (CommRingCat.Hom.hom σ) b (MvPolynomial.pderiv (s i) (rel j)) := by
    refine Matrix.ext fun i j => ?_
    simp [RingHom.mapMatrix_apply]
  rw [mvpoly_poly_matrix_eq_lem_38 k M n q lift s,
    scheme_eq_of_mvpoly_poly_lem k A polynomial_rings_eq_lem_1446 M e σ n b he]
  congr 1
  rw [RingHom.map_det, hM1]
  show (MvPolynomial.eval₂Hom (CommRingCat.Hom.hom σ) b)
      (Matrix.det (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j))) = _
  rw [RingHom.map_det, hM2]

theorem schemes_curves_eq_lem_2982 : ClosedSchemeStruct12.{u} := by
  intro k _ _ X Y A mvpolyPolyIdealDef_20 polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_1446 _ _ _ _ i _ _ M ρ _ hρ r h _ _ y
  have : IsAffine X := isAffine_of_isAffineHom (f := i)
  obtain ⟨V, hyV, h_step_hyp_28078, B', τ, hasDerivDef_10, hτ, h_lt_hyp_1796, hpb⟩ :=
    SchemesCurvesNs804.scheme_exists_of_closed_lem i r h y
  have := h_lt_hyp_1796
  let _ : Algebra Γ(A, ⊤) B' := (CommRingCat.Hom.hom τ).toAlgebra
  have halg : (algebraMap Γ(A, ⊤) B') = CommRingCat.Hom.hom τ := rfl
  obtain ⟨⟨ι, κ, hκ, hι, P, h_step_hyp_11392⟩⟩ := hτ
  have := hι
  have := hκ
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  have hA : Algebra.IsStandardSmooth Γ(A, ⊤) B' := ⟨⟨ι, κ, hκ, hι, ⟨P⟩⟩⟩
  have hss : RingHom.IsStandardSmooth (CommRingCat.Hom.hom τ) := hA
  have h_step_hyp_2946 : Smooth (schemeDef_178 A τ) :=
    SchemesCurvesNs804.schemes_curves_prop_of_scheme_lem_656 τ hss
  have := h_step_hyp_2946
  obtain ⟨n, ev, hn⟩ : ∃ (n : ℕ) (_ : ι ≃ Fin n), Nat.card ι = n :=
    ⟨_, Finite.equivFin ι, rfl⟩
  obtain ⟨q, coreArithmeticDef_1504, hq⟩ : ∃ (q : ℕ) (_ : κ ≃ Fin q), Nat.card κ = q :=
    ⟨_, Finite.equivFin κ, rfl⟩
  have h_le_hyp_68 : Nat.card ι - Nat.card κ = r := h_step_hyp_11392
  have hle : Nat.card κ ≤ Nat.card ι := Nat.card_le_card_of_injective P.map P.map_inj
  have hnq : n = q + r := by omega
  obtain ⟨b, hb⟩ : ∃ b : Fin n → B', b = fun t => P.val (ev.symm t) := ⟨_, rfl⟩
  obtain ⟨rel, h_step_hyp_13928⟩ : ∃ rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤),
      rel = fun j => MvPolynomial.rename ⇑ev (P.relation (coreArithmeticDef_1504.symm j)) := ⟨_, rfl⟩
  obtain ⟨s, h_step_hyp_21154⟩ : ∃ s : Fin q → Fin n, s = fun j => ev (P.map (coreArithmeticDef_1504.symm j)) := ⟨_, rfl⟩
  have h_inj_hyp_90 : Function.Injective s := by
    intro a₁ a₂ hab
    simp only [h_step_hyp_21154] at hab
    exact coreArithmeticDef_1504.symm.injective (P.map_inj (ev.injective hab))
  have h_eq_hyp_9342 : (b ∘ ⇑ev) = P.val := by
    funext x
    simp [hb]
  have hvb : (P.val ∘ ⇑ev.symm) = b := by
    funext t
    simp [hb]
  have heval : ∀ p : MvPolynomial ι Γ(A, ⊤),
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b (MvPolynomial.rename ⇑ev p) =
        MvPolynomial.aeval P.val p := by
    intro p
    rw [MvPolynomial.eval₂_rename, h_eq_hyp_9342, MvPolynomial.aeval_def, halg]
  have hE : ∀ x : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.aeval P.val (MvPolynomial.rename ⇑ev.symm x) =
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b x := by
    intro x
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, hvb, halg]
  have h_step_hyp_27826 : ∀ x : MvPolynomial ι Γ(A, ⊤),
      MvPolynomial.aeval P.val x = 0 ↔ x ∈ Ideal.span (Set.range P.relation) := by
    intro x
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simp [RingHom.mem_ker]
  have h_sum_mem_hyp_86 : ∀ j : κ, MvPolynomial.aeval P.val (P.relation j) = 0 := fun j =>
    (h_step_hyp_27826 _).mpr (Ideal.subset_span ⟨j, rfl⟩)
  have hsub : Ideal.map (MvPolynomial.rename ⇑ev) (Ideal.span (Set.range P.relation))
      ≤ Ideal.span (Set.range rel) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro z ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.subset_span ⟨coreArithmeticDef_1504 j, by simp [h_step_hyp_13928]⟩
  have det_exists_lem_30 : RingHom.ker (MvPolynomial.eval₂Hom (CommRingCat.Hom.hom τ) b) =
      Ideal.span (Set.range rel) := by
    apply le_antisymm
    · intro x hx
      have hx' : MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b x = 0 := by
        simpa [RingHom.mem_ker] using hx
      have h1 : MvPolynomial.rename ⇑ev.symm x ∈ Ideal.span (Set.range P.relation) :=
        (h_step_hyp_27826 _).mp (by rw [hE x]; exact hx')
      have h2 := hsub (Ideal.mem_map_of_mem _ h1)
      rw [MvPolynomial.rename_rename, Equiv.self_comp_symm] at h2
      simpa using h2
    · rw [Ideal.span_le]
      rintro z ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, h_step_hyp_13928]
      rw [heval]
      exact h_sum_mem_hyp_86 _
  have h_step_hyp_35312 : ∀ i₀ j₀ : Fin q,
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b (MvPolynomial.pderiv (s i₀) (rel j₀)) =
        MvPolynomial.aeval P.val (P.jacobiMatrix (coreArithmeticDef_1504.symm i₀) (coreArithmeticDef_1504.symm j₀)) := by
    intro i₀ j₀
    simp only [h_step_hyp_21154, h_step_hyp_13928]
    rw [MvPolynomial.pderiv_rename (f := ⇑ev) ev.injective, heval, P.jacobiMatrix_apply]
  have hj := P.jacobian_eq_jacobiMatrix_det
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i₀ j₀ : Fin q =>
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
          (MvPolynomial.pderiv (s i₀) (rel j₀))).det = P.jacobian := by
    have h1 : (Matrix.of fun i₀ j₀ : Fin q =>
          MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
            (MvPolynomial.pderiv (s i₀) (rel j₀)))
        = (P.jacobiMatrix.map ⇑(MvPolynomial.aeval P.val).toRingHom).submatrix
            ⇑coreArithmeticDef_1504.symm ⇑coreArithmeticDef_1504.symm := by
      refine Matrix.ext fun i₀ j₀ => ?_
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact h_step_hyp_35312 i₀ j₀
    rw [h1, Matrix.det_submatrix_equiv_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa [Algebra.Generators.algebraMap_apply] using hj.symm
  have hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b p = x := by
    intro x
    refine ⟨MvPolynomial.rename ⇑ev (P.σ x), ?_⟩
    rw [heval]
    exact P.aeval_val_σ x
  choose lift h_step_hyp_13220 using fun j : Fin q => mvpoly_poly_eq_lem_2594 k A M ρ n q rel j
  have hΔ : IsUnit ((schemeDef_176 k A polynomial_rings_eq_lem_1446 M ρ τ n b).appTop
      (schemesCurvesDef_670 k M n q (fun j => mvpolyPolyDef_306 k M n (lift j)) s)) := by
    rw [schemes_curves_prop_of_mvpoly_poly_lem_28 k A polynomial_rings_eq_lem_1446 M ρ τ n q b hρ rel lift h_step_hyp_13220 s]
    have h2 : IsUnit ((Matrix.of fun i₀ j₀ : Fin q =>
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
          ((MvPolynomial.pderiv (s i₀)) (rel j₀))).det) := by
      rw [diff_det_eq_of_matrix_lem_6]
      exact P.jacobian_isUnit
    exact h2.map ((Scheme.ΓSpecIso B').inv).hom
  have h_step_hyp_33136 : Smooth (schemeDef_178 A τ ≫ polynomial_rings_eq_lem_1446) := by infer_instance
  have h_finite_hyp_16 : LocallyOfFiniteType (schemeDef_178 A τ ≫ polynomial_rings_eq_lem_1446) := by infer_instance
  have h_step_hyp_57208 : QuasiCompact (schemeDef_178 A τ ≫ polynomial_rings_eq_lem_1446) := by infer_instance
  refine ⟨V, hyV, h_step_hyp_28078, Spec B', schemeDef_178 A τ ≫ polynomial_rings_eq_lem_1446, inferInstance, h_step_hyp_33136,
    h_finite_hyp_16, h_step_hyp_57208, schemeDef_178 A τ, h_step_hyp_2946, rfl, hasDerivDef_10, h_lt_hyp_1796, hpb, n, q, hnq,
    schemeDef_176 k A polynomial_rings_eq_lem_1446 M ρ τ n b, ?_, ?_, (fun j => mvpolyPolyDef_306 k M n (lift j)),
    schemesCurvesDef_670 k M n q (fun j => mvpolyPolyDef_306 k M n (lift j)) s, ?_, ?_, ?_⟩
  · exact schemes_curves_prop_of_mvpoly_poly_lem_110 k A polynomial_rings_eq_lem_1446 M ρ τ n b hρ hgen
  · exact schemes_curves_eq_of_scheme_lem_1126 k A polynomial_rings_eq_lem_1446 M ρ τ n b hρ
  · exact schemes_curves_prop_of_mvpoly_poly_lem_10 k A polynomial_rings_eq_lem_1446 M ρ τ n b hρ q rel det_exists_lem_30 lift h_step_hyp_13220
  · exact schemes_curves_prop_of_scheme_lem_270 k A polynomial_rings_eq_lem_1446 M ρ τ n b _ hΔ
  · exact schemes_curves_prop_of_inj_lem_24 k M n q (fun j => mvpolyPolyDef_306 k M n (lift j)) s h_inj_hyp_90

end SchemesCurvesNs936

end
