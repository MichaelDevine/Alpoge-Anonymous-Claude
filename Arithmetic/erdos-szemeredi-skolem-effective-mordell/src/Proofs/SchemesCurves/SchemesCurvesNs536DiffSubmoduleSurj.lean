import Proofs.SchemesCurves.SchemesCurvesNs92MvpolyPolyStruct8
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

namespace SchemesCurvesNs36.SchemesCurvesNs536

open ArtinGaloisNs790 Filter Topology CategoryTheory AlgebraicGeometry SchemesCurvesNs456 SchemesCurvesNs92 MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem diff_submodule_surj_eventually_lem_2 {F : Type} [Field F] {n : ℕ} {A : SchemesCurvesNs602 F} (C : SchemesCurvesNs856 A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ ArtinGaloisNs1088 A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
        ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).artinGaloisDef_16 ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => ev (u x).artinGaloisDef_16 W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, sumZmodDef_10⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = mvpoly_poly_eq_lem_4 o ≫ C.θ := by rw [sumZmodDef_10, computable_eq_lem_446, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := mvpoly_poly_mem_lem_230 (n := n) o
  have matrix_linear_eq_lem_4104 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have mvpoly_poly_eq_lem_1986 : e₀.symm 0 = o := by rw [← matrix_linear_eq_lem_4104, e₀.left_inv a1]
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ e : OpenPartialHomeomorph (schemesCurvesDef_228 F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (mvpoly_poly_eq_lem_4 w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = mvpoly_poly_eq_lem_4 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (schemes_curves_eq_lem_2496 C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (schemes_curves_eq_lem_2496 C.θ), fun _ => rfl⟩
  have matrix_linear_eq_lem_6810 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : schemesCurvesDef_228 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      mvpoly_poly_eq_lem_4 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (mvpoly_poly_eq_lem_4 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z IsConvexMeasureExistsPred82 h1
    obtain ⟨f, g, k, h0, -, h2⟩ := core_arithmetic_eq_lem_236 C.θ h (congrArg mvpoly_poly_le_of_submodule_lem (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((IsConvexMeasureExistsPred82 (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div ((IsConvexMeasureExistsPred82 f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))).congr ?_
    filter_upwards [(IsConvexMeasureExistsPred82 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsChart e := ⟨e1, by rw [ho, e2, matrix_linear_eq_lem_4104], by
    simp only [matrix_linear_eq_lem_9940, schemes_curves_eq_lem_152]
    refine matrix_linear_eq_lem_6810 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← schemes_curves_eq_lem_152, Prod.fst_zero, Prod.snd_zero, mvpoly_poly_eq_lem_1986, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := linear_recurrence_exists_lem (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := SchemesCurvesNs92.ideal_exists_of_prime_lem A
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, -⟩ := submodule_surj_eventually_lem hc hd
  have IsHasSumEqPred : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [linear_recurrence_eq_lem_500]; exact (a3 a).differentiableAt)
      linear_recurrence_eq_lem_320.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ mvpoly_poly_le_of_submodule_lem (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ mvpoly_poly_le_of_submodule_lem (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (mvpoly_poly_le_of_submodule_lem (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := polynomial_rings_exists_lem_144 (u z).toMul
    have matrix_linear_prop_of_mvpoly_poly_lem_276 : ∀ᶠ x in 𝓝 0, mvpoly_poly_le_of_submodule_lem (u (z + x)).toMul = coreArithmeticDef_62 (productMap w (e₀.symm (k x))).toRingHom ≫
        mvpoly_poly_le_of_submodule_lem ((mvpoly_poly_eq_lem_4 includeLeft ≫ κ) * (mvpoly_poly_eq_lem_4 includeRight ≫ C.θ)) := linear_recurrence_eq_lem_486.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, matrix_linear_eq_lem_9940, schemes_curves_eq_lem_152]; rfl
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := diff_eventually_lem_8 (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (IsHasSumEqPred b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← matrix_linear_prop_of_mvpoly_poly_lem_276.self_of_nhds, add_zero]; exact hz) s
    have MatrixLinearSizeNs : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(MatrixLinearSizeNs.eventually (matrix_linear_prop_of_mvpoly_poly_lem_276.and witt_subspace_eq_lem_336)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ core_arithmetic_exists_lem_182)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((MatrixLinearSizeNs.eventually matrix_linear_prop_of_mvpoly_poly_lem_276).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  exact ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, key⟩

end SchemesCurvesNs36.SchemesCurvesNs536
