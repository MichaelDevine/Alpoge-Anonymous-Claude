import Proofs.SchemesCurves.AbelianVarietySchemesCurvesEq
import Proofs.ArtinGalois.ArtinGaloisNs2366SubmoduleSumExists
import Proofs.SchemesCurves.ArtinGaloisNs2366SchemesCurvesEq
import Proofs.WittSubspace.WittSubspaceNs492WittSubspace748

section

open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : artinGaloisDef_1604}
  {e : artinGaloisDef_782 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (MatrixStruct42 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × MatrixStruct42 (Fin g))}

structure PolynomialRingsNs570 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g →
    ℂ))
    (K : AddSubgroup (MatrixStruct42 (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × MatrixStruct42 (Fin g))) :
      Prop where
  sg : ComplexAnalyticNs12 Ω
  polynomial_rings_ne_zero_of_matrix_abs_lem : IsSubmoduleEqPred10 Λ
  le : K ≤ wittSubspaceDef_940 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ wittSubspaceDef_940 g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  artin_galois_prop_lem_1672 : ∀ x, ∃ q : (Fin g → ℂ) → CoreArithmeticStruct10 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (combinatoricsGraphDef_348 4 Ω a b)) = c • q z

def IsMatrixPropPred6 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : MatrixStruct42 (Fin g) →+ A)
    (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → CoreArithmeticStruct10 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → matrixDef_640 Ω a' = z → ∃ c : ℂ,
      (fun b => σ (combinatoricsGraphDef_348 4 Ω a b)) = c • q z

structure MatrixLinearNs1320 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : MatrixStruct42 (Fin g) →+ A)
    (φ : artinGaloisDef_994 (e '' M) →* Module.End ℤ A) : Prop where
  sg : ComplexAnalyticNs12 Ω
  ker : j.ker ≤ wittSubspaceDef_940 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ wittSubspaceDef_940 g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset artinGaloisDef_782, ∀ σ : artinGaloisDef_994 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  artin_galois_prop_lem_1672 : ∀ σ, IsMatrixPropPred6 Ω j σ.1 (φ σ)

structure ArtinGaloisStruct510 {n : Type} [Fintype n] [DecidableEq n] (E : ℚ →
    artinGaloisDef_782) (θ : WittSubspaceStruct296 n → artinGaloisDef_782)
    (Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, IsWittSubspacePropPred48 E θ g.1 N U ∧ ∀ a : WittSubspaceStruct296 n,
    N • a ∈ submoduleMatrixPrimeDef n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset artinGaloisDef_782, ∀ g : primeDef_158 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

end

section

section
open ExplicitBounds.AbelianVariety
namespace ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

open Filter Topology CategoryTheory AlgebraicGeometry ExplicitBounds.AbelianVariety.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem diff_submodule_surj_eventually_lem {F : Type} [Field F] {n : ℕ} {A : SchemesCurvesPointsNs F}
    (C : SchemesCurvesNs632 A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ SchemesCurvesPointsNs2 A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left,
        W)),
        ⊤ ≤ (u z).schemesCurvesDef ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).schemesCurvesDef ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => sectionValue (u x).schemesCurvesDef W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, sumZmodDef_10⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = AbelianVariety.Complex.schemesCurvesDef_564 o ≫ C.θ := by
    rw [sumZmodDef_10, AbelianVariety.Complex.schemes_curves_eq_lem_96, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := mvpoly_poly_mem_lem_224 (n := n) o
  have matrix_linear_eq_lem_4104 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have mvpoly_poly_eq_lem_1986 : e₀.symm 0 = o := by rw [← matrix_linear_eq_lem_4104, e₀.left_inv a1]
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ :
    ∃ e : OpenPartialHomeomorph (AbelianVariety.Complex.specOver F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (AbelianVariety.Complex.schemesCurvesDef_564 w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = AbelianVariety.Complex.schemesCurvesDef_564 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (AbelianVariety.Complex.schemes_curves_eq_lem_2394 C.θ),
      ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (AbelianVariety.Complex.schemes_curves_eq_lem_2394
        C.θ), fun _ => rfl⟩
  have matrix_linear_eq_lem_6810 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : AbelianVariety.Complex.specOver F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ),
        (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      AbelianVariety.Complex.schemesCurvesDef_564 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (AbelianVariety.Complex.schemesCurvesDef_564 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z IsConvexMeasureExistsPred82 h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      AbelianVariety.Complex.schemes_curves_exists_lem_126 C.θ h
      (congrArg AbelianVariety.Complex.IsSchemesCurvesExistsPred136 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((IsConvexMeasureExistsPred82 (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div
        ((IsConvexMeasureExistsPred82 f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S
        (.X l))))).congr ?_
    filter_upwards [(IsConvexMeasureExistsPred82 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : SchemesCurvesStruct62 e := ⟨e1, by rw [ho, e2, matrix_linear_eq_lem_4104], by
    simp only [matrix_linear_eq_lem_9940, AbelianVariety.Complex.schemes_curves_eq_lem_2756]
    refine matrix_linear_eq_lem_6810 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← AbelianVariety.Complex.schemes_curves_eq_lem_2756, Prod.fst_zero, Prod.snd_zero, mvpoly_poly_eq_lem_1986, ← ho,
          _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := AbelianVariety.Complex.schemes_curves_eq_lem_1758 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := AbelianVariety.Complex.diff_cont_eq_of_surj_lem A
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, -⟩ := submodule_surj_eventually_lem_2 hc hd
  have IsHasSumEqPred : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [linear_recurrence_eq_lem_500]; exact (a3 a).differentiableAt)
      linear_recurrence_eq_lem_320.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ AbelianVariety.Complex.IsSchemesCurvesExistsPred136 (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ AbelianVariety.Complex.IsSchemesCurvesExistsPred136 (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x =>
          sectionValue (AbelianVariety.Complex.IsSchemesCurvesExistsPred136 (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := AbelianVariety.Complex.SchemesCurvesStruct254 (u z).toMul
    have matrix_linear_prop_of_mvpoly_poly_lem_276 : ∀ᶠ x in 𝓝 0, AbelianVariety.Complex.IsSchemesCurvesExistsPred136 (u (z + x)).toMul = Affine.schemesCurvesDef_170
      (productMap w (e₀.symm (k x))).toRingHom ≫
        AbelianVariety.Complex.IsSchemesCurvesExistsPred136 ((AbelianVariety.Complex.schemesCurvesDef_564 includeLeft ≫ κ) *
          (AbelianVariety.Complex.schemesCurvesDef_564 includeRight ≫ C.θ)) := linear_recurrence_eq_lem_486.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, matrix_linear_eq_lem_9940, AbelianVariety.Complex.schemes_curves_eq_lem_2756]; rfl
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ :=
      diff_eventually_lem_6 (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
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
    exact congrArg (sectionValue · W s) hx
  exact ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, key⟩

end ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

end

section
open ExplicitBounds.AbelianVariety ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ArtinGaloisNs2366
namespace ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : artinGaloisDef_1604}
  {e : artinGaloisDef_782 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (MatrixStruct42 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × MatrixStruct42 (Fin g))}

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj in
theorem artin_galois_exists_lem_336 {F k G J : Type} [Field F] [Field k] [IsAlgClosed k]
    [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : MvpolyPolyMvpolyStruct16 x) (ρ : artinGaloisDef_994 (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : IsSchemesCurvesPropPred28
      (RingHom.id k) x) :
    ∃ (A : SchemesCurvesPointsNs F) (c : SchemesCurvesNs208 A.X J) (Θ : SchemesCurvesPointsNs2 A i ≃+ G), ∀ P,
      c.SchemesCurvesNs540 P.schemesCurvesDef (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → artinGaloisDef_994 (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have matrix_linear_le_lem_2338 : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have core_arithmetic_iff_lem_206 : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := matrix_linear_le_lem_2338 (f g.symm) a
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := matrix_linear_le_lem_2338 (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← core_arithmetic_eq_lem_15176]
    exact (g.apply_symm_apply _).symm.trans this
  have schemesCurvesDef_666 : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := matrix_linear_le_lem_2338 (f g) (ρ (f g.symm) a)
      rwa [core_arithmetic_iff_lem_206] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ :=
    mvpoly_poly_iff_lem_14 (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := schemes_curves_finite_lem_42 X X
  obtain ⟨_, _⟩ := schemes_curves_finite_lem_42 (X ⊗ X) X
  have mvpolyPolySumDef_62 : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      IsMvpolyPolyClosedExistsPred ((·.left) '' (Set.univ : Set (schemesCurvesDef_462 i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact schemes_curves_eq_lem_2776 _ T
  have matrix_linear_le_lem_2468 := artin_galois_prop_of_galois_lem_44 (k := F) law fun g a =>
    ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact schemesCurvesDef_666 g a.1
    · exact schemesCurvesDef_666 g a.2, by
    simpa only [← map_sub] using (schemesCurvesDef_666 g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := schemes_curves_eq_lem_2216 c (mvpolyPolySumDef_62 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (schemes_curves_le_lem_416 h₁ ![fst X X, snd X X] matrix_linear_le_lem_2468 P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l =>
      IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := matrix_linear_le_lem_2338 (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ :=
      SchemesCurvesNs208.SchemesCurvesNs540.core_arithmetic_prop_lem_28 c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.schemes_curves_eq_lem_2854.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := schemes_curves_eq_lem_1002 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => schemes_curves_eq_lem_1340 (mvpolyPolySumDef_62 X) fun P _ => e P) fun f g e =>
      schemes_curves_eq_lem_1340 (mvpolyPolySumDef_62 _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem surj_exists_lem_14 {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : ArtinGaloisNs2972 (RingHom.id ℂ) Λ X) :
    ∃ (A : SchemesCurvesPointsNs ℂ) (c : SchemesCurvesNs208 A.X J) (u : E →+ SchemesCurvesPointsNs2 A (RingHom.id ℂ)),
      Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.SchemesCurvesNs540 (u z).schemesCurvesDef (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ :=
    artin_galois_exists_lem_336 (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.artin_galois_exists_of_mvpoly_poly_lem_26 hy fun p d hp k => H p fun a c =>
        (schemes_curves_eq_of_mvpoly_poly_lem_150 hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, linear_recurrence_eq_lem_486⟩, b, d, linear_recurrence_eq_lem_500⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.artin_galois_exists_of_mvpoly_poly_lem_44 ⟨_, c, linear_recurrence_eq_lem_486⟩ ⟨_, d, linear_recurrence_eq_lem_500⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h.witt_subspace_eq_of_mvpoly_poly_lem_350 (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := core_arithmetic_ne_zero_lem_70 fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.schemes_curves_eq_lem_2854.2 ⟨Units.mk0 d d0, e⟩

theorem artin_galois_prop_lem_192 (h : ComplexAnalyticNs12 Ω) (k : ∀ a, matrixDef_640 Ω a ∈ Λ ↔
    a ∈ wittSubspaceDef_940 g) : IsSubmoduleEqPred10 Λ := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by
        simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := witt_subspace_iff_lem_134.1 ((k a).1 hz)
    have e' : ‖wittSubspaceDef_170 l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (witt_subspace_iff_lem_134.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [wittSubspaceDef_170, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [wittSubspaceDef_170, Pi.single_apply]⟩

open CategoryTheory in
theorem artin_galois_exists_lem_632 (h : ComplexAnalyticNs12 Ω) (σ : RingAut ℂ) :
    ∃ Λ G, PolynomialRingsNs570 Ω σ Λ (wittSubspaceDef_940 g) G := by
  obtain ⟨Λ, k, idealDef_134⟩ := witt_subspace_iff_lem_132 h
  obtain ⟨A, c, u₀, u1, rfl, wittMvpolyPolyDef_84⟩ := surj_exists_lem_14 idealDef_134
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  obtain ⟨n, ⟨C⟩⟩ := schemes_curves_exists_of_scheme_lem_12 A
  obtain ⟨u, hu, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := diff_submodule_surj_eventually_lem C (σ : ℂ →+* ℂ)
  let m := SchemesCurvesPointsNs2.schemesCurvesDef_528 A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := inj_prop_lem_244 A _ rfl
  have log_sum_prod_exists_lem : Function.Surjective m := fun Q =>
    ⟨SchemesCurvesPointsNs2.schemesCurvesDef_528 A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q,
      SchemesCurvesPointsNs2.ext (by
      change schemesCurvesDef_794 _ ≫ schemesCurvesDef_794 _ ≫ Q.schemesCurvesDef = Q.schemesCurvesDef
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (surj_prop_of_submodule_lem_2 hu linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 two_ne_zero).2
    have b := (surj_prop_of_submodule_lem_2 (u := m.comp u₀) (log_sum_prod_exists_lem.comp u1)
      (km ▸ (artin_galois_prop_lem_192 h k).1)
      (km ▸ (artin_galois_prop_lem_192 h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : MatrixStruct42 (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((log_sum_prod_exists_lem.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.matrix_linear_exists_lem_1376 (u x).schemesCurvesDef
  refine ⟨fun z b => sectionValue (u z).schemesCurvesDef (c.U j) (c.t j b), ?_⟩
  filter_upwards [(linear_recurrence_eq_lem_320 x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (linear_recurrence_eq_lem_320 z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).schemesCurvesDef = schemesCurvesDef_794 (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).schemesCurvesDef :=
    congrArg SchemesCurvesPointsNs2.schemesCurvesDef e
  have := (e' ▸ (wittMvpolyPolyDef_84 (P a)).map c (σ : ℂ →+* ℂ)).artin_galois_eq_lem_7100 c j
  rw [h.complex_analytic_eq_lem_366, ← hP]
  generalize wittSubspaceDef_304 _ = t
  refine ⟨σ t * σ (matrixDef_642 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

end

end
