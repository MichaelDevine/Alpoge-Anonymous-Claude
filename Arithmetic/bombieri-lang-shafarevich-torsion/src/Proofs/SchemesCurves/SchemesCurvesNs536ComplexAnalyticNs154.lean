import Proofs.SchemesCurves.SchemesCurvesNs92MvpolyPolyStruct8
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

namespace SchemesCurvesNs36.SchemesCurvesNs536

open ArtinGaloisNs790 Filter Topology CategoryTheory AlgebraicGeometry SchemesCurvesNs456 SchemesCurvesNs92 MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : AlgClosureLoc10} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {A : SchemesCurvesNs602 F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure ComplexAnalyticNs154 (u : E → ArtinGaloisNs1088 A σ) : Prop where
  zero : u 0 = 0
  artin_galois_prop_lem_1672 : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).artinGaloisDef_16 ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z => ev (u z).artinGaloisDef_16 V s) 0

theorem schemes_curves_prop_lem_94 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ ArtinGaloisNs1088 A σ}
    (h : SchemesCurvesStruct78 t u) : ComplexAnalyticNs154 u :=
  ⟨u.map_zero, fun W s hs => have := (h.artin_galois_prop_lem_1672 W s).1.mem_nhds hs
    ⟨this, (h.artin_galois_prop_lem_1672 W s).2.differentiableAt this⟩⟩

theorem ComplexAnalyticNs154.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E → ArtinGaloisNs1088 A σ}
    (h : ComplexAnalyticNs154 u) (L : E' →L[ℂ] E) : ComplexAnalyticNs154 fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.artin_galois_prop_lem_1672 W s hs).1,
      DifferentiableAt.comp (g := fun z => ev (u z).artinGaloisDef_16 W s) 0 (L.map_zero ▸ (h.artin_galois_prop_lem_1672 W s hs).2)
        L.differentiableAt⟩⟩

namespace SchemesCurvesNs856

variable (C : SchemesCurvesNs856 A n)

noncomputable def t (l : Fin n) : C.S := algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def s (l : Fin n) : Γ(A.X.left, C.U) := (C.sec (C.t l)).choose

theorem schemes_curves_eq_lem_1672 {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    ev (coreArithmeticDef_62 w ≫ mvpoly_poly_le_of_submodule_lem C.θ) C.U (C.s l) = w (C.t l) :=
  ((computable_eq_lem_1182 C.le w).2 _).trans (congrArg w (C.sec (C.t l)).choose_spec)

theorem exp_norm_eq_lem {R : Type} [CommRing R] [Algebra F R] :
    (1 : schemesCurvesDef_228 F R ⟶ A.X) = mvpoly_poly_eq_lem_4 ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [computable_eq_lem_446, Category.assoc, ← C.one, MonObj.comp_one]

theorem schemes_curves_eq_lem_1054 (σ : F →+* ℂ) : (0 : ArtinGaloisNs1088 A σ).artinGaloisDef_16 = coreArithmeticDef_62 (σ.comp C.o.toRingHom) ≫ mvpoly_poly_le_of_submodule_lem C.θ :=
  letI := σ.toAlgebra
  congrArg mvpoly_poly_le_of_submodule_lem C.exp_norm_eq_lem

theorem schemes_curves_iff_lem_2 : ⊤ ≤ (0 : ArtinGaloisNs1088 A σ).artinGaloisDef_16 ⁻¹ᵁ V ↔ ⊤ ≤ (coreArithmeticDef_62 C.o.toRingHom ≫ mvpoly_poly_le_of_submodule_lem C.θ) ⁻¹ᵁ V := by
  rw [C.schemes_curves_eq_lem_1054]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := schemes_curves_ne_zero_lem_78 _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [schemes_curves_eq_lem_3266, Category.assoc] using (computable_eq_lem_1182 h σ).1

theorem diff_eventually_lem_4 {u : E → ArtinGaloisNs1088 A σ} (h : ComplexAnalyticNs154 u) : ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0, (u x).artinGaloisDef_16 = coreArithmeticDef_62 (Z x) ≫ mvpoly_poly_le_of_submodule_lem C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).artinGaloisDef_16 ⁻¹ᵁ C.U → (u x).artinGaloisDef_16 = coreArithmeticDef_62 w ≫ mvpoly_poly_le_of_submodule_lem C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).artinGaloisDef_16 ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ := core_arithmetic_exists_of_abs_lem (mvpoly_poly_le_of_submodule_lem C.θ) (u x).artinGaloisDef_16 (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := schemes_curves_eq_lem_3796 C.θ (P := (u x).hom) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).artinGaloisDef_16 ⁻¹ᵁ C.U := h.zero ▸ C.schemes_curves_eq_lem_1054 σ ▸ (computable_eq_lem_1182 C.le _).1
  have h3 := (h.artin_galois_prop_lem_1672 _ 0 h0).1.mono h2
  refine ⟨Z, schemes_curves_exists_lem_272 (mvpoly_poly_le_of_submodule_lem C.θ) ((h2 0 h0).symm.trans (h.zero ▸ C.schemes_curves_eq_lem_1054 σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.artin_galois_prop_lem_1672 _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (computable_eq_lem_1182 C.le _).2])

theorem matrix_linear_eq_lem_128 {I : Type} [Fintype I] (h0 : ⊤ ≤ (coreArithmeticDef_62 C.o.toRingHom ≫ mvpoly_poly_le_of_submodule_lem C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → ArtinGaloisNs1088 A σ), ComplexAnalyticNs154 u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => ev (u z).artinGaloisDef_16 C.U (C.s l)) L 0 ∧
        HasFDerivAt (fun z i => ev (u z).artinGaloisDef_16 V (t i)) M 0 ∧ ∀ v, M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => diff_deriv_sum_eq_lem_2 (fun a => mvpoly_poly_eq_lem_2042 (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := C.diff_eventually_lem_4 h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((matrix_linear_ne_zero_lem_38 (C.t l)).hasFDerivAt).congr_of_eventuallyEq
    (matrix_linear_mem_lem_616.mono fun x hx => by simp only [hx, schemes_curves_eq_lem_1672]), hasFDerivAt_pi.2 fun i =>
    ((diff_eventually_lem_8 _ matrix_linear_ne_zero_lem_38 (by simpa only [z0, schemes_curves_eq_lem_3266, Category.assoc] using (computable_eq_lem_1182 h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (matrix_linear_mem_lem_616.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38, mulVec, dotProduct, SchemesCurvesNs856.t]

theorem submodule_eq_lem_354 (σ : F →+* ℂ) : ∃ u : (Fin n → ℂ) →+ ArtinGaloisNs1088 A σ, SchemesCurvesStruct78 C.s u ∧ DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ ArtinGaloisNs1088 A σ)
      (L : E →L[ℂ] Fin n → ℂ), ComplexAnalyticNs154 w → HasFDerivAt (fun z l => ev (w z).artinGaloisDef_16 C.U (C.s l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, sumZmodDef_10⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = mvpoly_poly_eq_lem_4 o ≫ C.θ := sumZmodDef_10 ▸ C.exp_norm_eq_lem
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
    refine analyticAt_pi_iff.2 fun l => ((((IsConvexMeasureExistsPred82 (g (C.t l))).div ((IsConvexMeasureExistsPred82 f).pow (k (C.t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.t l)))).congr ?_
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
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, u4⟩ := submodule_surj_eventually_lem hc hd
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
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : ArtinGaloisNs1088 A σ => ⊤ ≤ P.artinGaloisDef_16 ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.schemes_curves_eq_lem_1054 σ ▸ (computable_eq_lem_1182 C.le _).1)
  · refine (linear_recurrence_eq_lem_320.add_const fun l => o (C.t l)).congr_of_eventuallyEq ?_
    filter_upwards [linear_recurrence_eq_lem_486, (linear_recurrence_eq_lem_500 ▸ linear_recurrence_eq_lem_320.continuousAt.tendsto :).eventually
      (matrix_linear_eq_lem_4104 ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [matrix_linear_eq_lem_9940] at h1
    refine (congrArg (fun P => ev (mvpoly_poly_le_of_submodule_lem P) C.U (C.s l)) h1).trans ((C.schemes_curves_eq_lem_1672 _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := C.diff_eventually_lem_4 hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, matrix_linear_mem_lem_1776 x⟩
    have polynomialRingsDef_754 : ∀ᶠ x in 𝓝 0, (w x).hom = mvpoly_poly_eq_lem_4 (Z' x) ≫ C.θ :=
      matrix_linear_mem_lem_616.mono fun x hx => Over.OverMorphism.ext hx
    have h_step_hyp_15942 : Z' 0 = o := sumZmodDef_10 ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (polynomialRingsDef_754.mono fun x hx => hx.symm) ?_
      rw [ho, ← h_step_hyp_15942]
      exact ((cont_eq_lem_330 C.θ).tendsto _).comp (tendsto_iff_lem_6.2 fun a => (matrix_linear_ne_zero_lem_38 a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.t l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [matrix_linear_mem_lem_616, polynomialRingsDef_754] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, schemes_curves_eq_lem_1672]
      rfl

end SchemesCurvesNs856

theorem val_mem_lem_76 {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem ideal_exists_of_prime_lem {t : Fin (dim A) → Γ(A.X.left, V)} {u : (Fin (dim A) → ℂ) →+ ArtinGaloisNs1088 A σ}
    (h : SchemesCurvesStruct78 t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (dim A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (dim A) → ℂ) →+ ArtinGaloisNs1088 A τ, SchemesCurvesStruct78 t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ ArtinGaloisNs1088 A σ)
      (M : E →L[ℂ] Fin (dim A) → ℂ), ComplexAnalyticNs154 w → HasFDerivAt (fun z i => ev (w z).artinGaloisDef_16 V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := schemes_curves_eq_lem_954 A
  have h0 := C.schemes_curves_iff_lem_2.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.matrix_linear_eq_lem_128 h0 t
  obtain ⟨L, M, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := hc σ _ u (schemes_curves_prop_lem_94 h)
  obtain rfl := h.deriv.unique sqrtNormIntegralDef
  obtain ⟨c1, c2⟩ := val_mem_lem_76 core_arithmetic_le_lem_1308
  obtain ⟨u₀, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := C.submodule_eq_lem_354 σ
  have e := linear_recurrence_eq_lem_844 _ u L (schemes_curves_prop_lem_94 h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((core_arithmetic_le_lem_1308 _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (core_arithmetic_le_lem_1308 _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (linear_recurrence_eq_lem_320.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (core_arithmetic_le_lem_1308 v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.submodule_eq_lem_354 τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := hc τ _ _ ((schemes_curves_prop_lem_94 v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l => ev (v z).artinGaloisDef_16 C.U (C.s l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.artin_galois_prop_lem_1672 W s).1.preimage N.continuous,
        (v1.artin_galois_prop_lem_1672 W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.schemes_curves_iff_lem_2.2 h0, log_sum_prod_exists_lem.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)⟩
    rw [abelian_heights_eq_lem_2914, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := hc σ _ w hw
    rw [linear_recurrence_eq_lem_844 E w L' hw m1, e, hM.unique log_sum_prod_exists_lem, c2, abelian_heights_eq_lem_2914, (inv σ _).1]

end SchemesCurvesNs36.SchemesCurvesNs536
