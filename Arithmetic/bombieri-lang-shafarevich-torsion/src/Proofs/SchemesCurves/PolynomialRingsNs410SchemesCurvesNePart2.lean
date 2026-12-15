import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNs44
import Proofs.ArtinGalois.PolynomialRingsNs410Congr
import Proofs.WittSubspace.PolynomialRingsNs410MatrixLinearEq
import Proofs.SchemesCurves.PolynomialRingsNs410AbelianHeights758
import Proofs.WittSubspace.PolynomialRingsNs410TensorLiouville6
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs34SchemesCurvesEq
import Proofs.ArtinGalois.SchemesCurvesNs36ArtinGaloisEq

namespace PolynomialRingsNs410

open CategoryTheory AlgebraicGeometry Limits MvPolynomial ArtinGaloisNs790 SchemesCurvesNs36
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : AlgebraicNumbers →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {c : SchemesCurvesNs6 A.X ι} {c' : SchemesCurvesNs6 B.X κ}
  {u : E →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))} {u' : E' →+ ArtinGaloisNs1088 B (e.comp (algebraMap F AlgebraicNumbers))}
set_option linter.unusedSectionVars false
namespace CoreArithmeticNs1252

open Filter Topology

theorem schemes_curves_ne_zero_lem_146 {σ : K →+* ℂ} {P : ArtinGaloisNs1088 A σ} {x : ι → ℂ} (h : c.ArtinGaloisNs1958 P.artinGaloisDef_16 x) : x ≠ 0 := by
  obtain ⟨j, -, h, -⟩ := h
  rintro rfl
  exact h.ne_zero rfl

theorem schemes_curves_eq_lem_3040 {σ : K →+* ℂ} {P Q : ArtinGaloisNs1088 A σ} {x y : ι → ℂ} (h : c.ArtinGaloisNs1958 P.artinGaloisDef_16 x) (k : c.ArtinGaloisNs1958 Q.artinGaloisDef_16 y) :
    P = Q ↔ ∃ a : ℂ, x = a • y := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := (SchemesCurvesNs6.ArtinGaloisNs1958.smul c k).1 (e ▸ h)
    exact ⟨a, ha⟩
  · have a0 : a ≠ 0 := fun z => schemes_curves_ne_zero_lem_146 h (by rw [e, z, zero_smul])
    exact ArtinGaloisNs1088.ext (congrArg (·.left) (SchemesCurvesNs6.ArtinGaloisNs1958.ext c (P := P.hom) (Q := Q.hom) h
      ((SchemesCurvesNs6.ArtinGaloisNs1958.smul c k).2 ⟨Units.mk0 a a0, e⟩)))

theorem mvpolyPolyDef_6 {R : Type} [CommRing R] {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) : ∃ Z : Γ(Y, U) →+* R,
      (∀ s, Z s = ev P U s) ∧ P = specMap Z ≫ hU.fromSpec := by
  refine ⟨(P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun s => by
    rw [ev, dif_pos h]; rfl, ?_⟩
  change P = Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp]
  simp

theorem artin_galois_prop_lem_1672 (h : WittSubspaceNs24 e Λ f) (k : SchemesCurvesNs866 e A c Λ f u) : SchemesCurvesNs536.ComplexAnalyticNs154 u := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
  have d : ∀ i, DifferentiableAt ℂ (fun z => f z i) 0 := differentiableAt_pi.1 (h.diff 0)
  have n : ∀ᶠ z in 𝓝 0, f z j ≠ 0 := (d j).continuousAt.eventually_ne hj
  have m : ∀ z, f z j ≠ 0 → ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ c.U j := fun z hz =>
    (SchemesCurvesNs6.ArtinGaloisNs1958.artin_galois_eq_lem_7100 c (k.co z) j).1.2 hz.isUnit
  choose Z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using fun z hz => mvpolyPolyDef_6 (c.mvpolyPolyIdealDef_66 j) (m z hz)
  let Z' : E → Γ(A.X.left, c.U j) →+* ℂ := fun z => if hz : f z j ≠ 0 then Z z hz else Z 0 hj
  have e1 : ∀ᶠ z in 𝓝 0, (∀ s, Z' z s = ev (u z).artinGaloisDef_16 (c.U j) s) ∧
      (u z).artinGaloisDef_16 = specMap (Z' z) ≫ (c.mvpolyPolyIdealDef_66 j).fromSpec := n.mono fun z hz => by
    simp only [Z', dif_pos hz]
    exact ⟨matrix_linear_mem_lem_1776 z hz, matrix_linear_ne_zero_lem_38 z hz⟩
  have e2 : ∀ s, DifferentiableAt ℂ (fun z => Z' z s) 0 := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun z => eval₂ (e.comp (algebraMap K AlgebraicNumbers))
      (fun i => f z i / f z j) p) ?_ ((n.and e1).mono fun z hz => ?_)
    · clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
      | mul_X p i hp =>
        simpa only [eval₂_mul, eval₂_X] using hp.fun_mul (SchemesCurvesNs536.diff_eq_lem_58 (d i) (d j) hj)
    · refine (hz.2.1 s).trans ((hp ℂ _ (u z).hom (m z hz.1)).trans ?_)
      congr 1
      funext i
      rw [(SchemesCurvesNs6.ArtinGaloisNs1958.artin_galois_eq_lem_7100 c (k.co z) j).2 hz.1.isUnit i, mul_div_cancel_left₀ _ hz.1]
      rfl
  refine ⟨u.map_zero, fun W s hs => ?_⟩
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := SchemesCurvesNs536.diff_eventually_lem_8 (c.mvpolyPolyIdealDef_66 j).fromSpec e2 (e1.self_of_nhds.2 ▸ hs) s
  exact ⟨(linear_recurrence_eq_lem_486.and e1).mono fun x hx => hx.2.2 ▸ hx.1,
    linear_recurrence_eq_lem_500.congr_of_eventuallyEq (e1.mono fun x hx => congrArg (ev · W s) hx.2)⟩

theorem card_le_of_mvpoly_poly_lem_20 {X : Type} [Countable X] (g : ℂ → X) : ∃ s t, s ≠ t ∧ g s = g t := by
  by_contra! h
  exact not_injective_uncountable_countable (fun x : ℝ => g x) fun s t e =>
    by_contra fun n => h s t (fun k => n (Complex.ofReal_injective k)) e

theorem combinatorics_graph_eq_lem_462 {G : Type} [AddCommGroup G] {v : E' →+ G} (core_arithmetic_eq_lem_15176 : Countable v.ker) {M : E →L[ℂ] E'}
    (h : ∀ y, ∃ z, v (M z) = v y) : Function.Surjective M := fun y => by
  choose z hz using h
  obtain ⟨s, t, ne, k⟩ := card_le_of_mvpoly_poly_lem_20 (fun s : ℂ =>
    (⟨M (z (s • y)) - s • y, by rw [AddMonoidHom.mem_ker, map_sub, hz, sub_self]⟩ : v.ker))
  refine ⟨(s - t)⁻¹ • (z (s • y) - z (t • y)), ?_⟩
  rw [map_smul, map_sub, sub_eq_sub_iff_sub_eq_sub.1 (congrArg Subtype.val k), ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 ne)]

theorem artin_galois_eq_lem_132 (h : WittSubspaceNs24 e Λ f) : Countable Λ := by
  obtain ⟨b, rfl⟩ := h.MatrixLinearStruct10
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

theorem surj_eq_lem_24 {σ : K →+* ℂ} {V : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ ArtinGaloisNs1088 A σ} (core_arithmetic_eq_lem_15176 : SchemesCurvesStruct78 t v) {w : E →+ ArtinGaloisNs1088 A σ} (hw : SchemesCurvesNs536.ComplexAnalyticNs154 w)
    (s : Function.Surjective w) : ∃ M : E →L[ℂ] (Fin (dim A) → ℂ), Function.Surjective M ∧
      ∀ z, w z = v (M z) := by
  have k := (SchemesCurvesNs536.ideal_exists_of_prime_lem core_arithmetic_eq_lem_15176).2.2 _ w _ hw (hasFDerivAt_pi.2 fun i => (hw.artin_galois_prop_lem_1672 _ (t i) (by
    rw [map_zero, ← v.map_zero]; exact core_arithmetic_eq_lem_15176.mem)).2.hasFDerivAt)
  have := (SchemesCurvesNs536.ideal_exists_of_prime_lem core_arithmetic_eq_lem_15176).1.1
  exact ⟨_, combinatorics_graph_eq_lem_462 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance) fun y =>
    (s (v y)).imp fun z hz => (k z).symm.trans hz, k⟩

theorem polynomial_rings_prop_lem_1754 (h : WittSubspaceNs24 e Λ f) (k : SchemesCurvesNs866 e A c Λ f u) {V : A.X.left.Opens}
    {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))} (core_arithmetic_eq_lem_15176 : SchemesCurvesStruct78 t v) :
    ∃ M : E ≃L[ℂ] (Fin (dim A) → ℂ), ∀ z, u z = v (M z) := by
  obtain ⟨M, h1, h2⟩ := surj_eq_lem_24 core_arithmetic_eq_lem_15176 (artin_galois_prop_lem_1672 h k) k.surj
  have := artin_galois_eq_lem_132 h
  refine ⟨(LinearEquiv.ofBijective M.toLinearMap ⟨(injective_iff_map_eq_zero M).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv, h2⟩
  obtain ⟨s, t, ne, e⟩ := card_le_of_mvpoly_poly_lem_20 (fun s : ℂ => (⟨s • z, by
    rw [← k.ker, AddMonoidHom.mem_ker, h2, map_smul, hz, smul_zero, map_zero]⟩ : Λ))
  exact by_contra fun z0 => ne (smul_left_injective ℂ z0 (congrArg Subtype.val e))

end CoreArithmeticNs1252

open CoreArithmeticNs1252

theorem inj_prop_lem_2 (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) :
    Function.Injective fun P : CoreArithmeticNs1034 A => ArtinGaloisNs1088.map A e rfl P :=
  inj_prop_lem_106 A e rfl

theorem SchemesCurvesNs866.polynomial_rings_eq_lem_2166 (k : SchemesCurvesNs866 e A c Λ f u) (z : E) : (∃ P : CoreArithmeticNs1034 A, ArtinGaloisNs1088.map A e rfl P = u z) ↔
    ∃ (c : ℂ) (y : ι → AlgebraicNumbers), f z = c • fun i => e (y i) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨y, hy⟩ := c.schemes_curves_exists_lem_120 P.artinGaloisDef_16
    obtain ⟨a, ha⟩ := (schemes_curves_eq_lem_3040 (k.co z) (Q := ArtinGaloisNs1088.map A e rfl P) (SchemesCurvesNs6.ArtinGaloisNs1958.map c e hy)).1 hP.symm
    exact ⟨a, y, ha⟩
  · rintro ⟨a, y, h⟩
    have a0 : a ≠ 0 := fun z0 => schemes_curves_ne_zero_lem_146 (k.co z) (by rw [h, z0, zero_smul])
    obtain ⟨Q, -, h2⟩ := SchemesCurvesNs6.ArtinGaloisNs1958.core_arithmetic_prop_lem_28 c (algebraMap K AlgebraicNumbers) e (P := (u z).hom) (x := y)
      ((SchemesCurvesNs6.ArtinGaloisNs1958.smul c (k.co z)).2 ⟨(Units.mk0 a a0)⁻¹, by
        rw [h, eq_inv_smul_iff]; rfl⟩)
    exact ⟨Additive.ofMul Q, ArtinGaloisNs1088.ext h2⟩

theorem SchemesCurvesNs866.galois_mem_lem_4 (k : SchemesCurvesNs866 e A c Λ f u) {g : CoreArithmeticNs92 K} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g.1 x))
    {P : CoreArithmeticNs1034 A} {z : E} (hP : ArtinGaloisNs1088.map A e rfl P = u z) (w : E) :
    ArtinGaloisNs1088.map A e rfl (g • P) = u w ↔ ∃ c : ℂ, (fun i => σ (f z i)) = c • f w := by
  refine schemes_curves_eq_lem_3040 ?_ (k.co w)
  have := SchemesCurvesNs6.ArtinGaloisNs1958.map c (σ : ℂ →+* ℂ) (k.co z)
  rw [← hP, artin_galois_eq_lem_4408, ← Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962,
    show (σ : ℂ →+* ℂ).comp e = e.comp (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) from RingHom.ext hσ, ← SchemesCurvesNs34.schemes_curves_eq_lem_1962,
    Category.assoc] at this
  exact this

theorem SchemesCurvesNs866.dim (h : WittSubspaceNs24 e Λ f) (k : SchemesCurvesNs866 e A c Λ f u) : dim A = Module.finrank ℂ E := by
  obtain ⟨a⟩ := schemes_curves_eq_lem_2772 K A
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := a.exp (e.comp (algebraMap K AlgebraicNumbers))
  obtain ⟨M, -⟩ := polynomial_rings_prop_lem_1754 h k core_arithmetic_eq_lem_15176
  simpa using M.toLinearEquiv.finrank_eq.symm

theorem SchemesCurvesNs866.exp (h : WittSubspaceNs24 e Λ f) (k : SchemesCurvesNs866 e A c Λ f u) {I : Type} [Fintype I]
    {U : A.X.left.Opens} {t : I → Γ(A.X.left, U)}
    {w : (I → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))} (hw : SchemesCurvesStruct78 t w) :
    ∃ T : (I → ℂ) ≃L[ℂ] E, ∀ z, w z = u (T z) := by
  obtain ⟨a⟩ := schemes_curves_eq_lem_2772 K A
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := a.exp (e.comp (algebraMap K AlgebraicNumbers))
  obtain ⟨M, hM⟩ := polynomial_rings_prop_lem_1754 h k core_arithmetic_eq_lem_15176
  obtain ⟨N, h1, h2⟩ := surj_eq_lem_24 core_arithmetic_eq_lem_15176 (SchemesCurvesNs536.schemes_curves_prop_lem_94 hw) hw.surj
  refine ⟨(LinearEquiv.ofBijective N.toLinearMap ⟨(injective_iff_map_eq_zero N).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv.trans M.symm, fun z => (h2 z).trans ?_⟩
  · have d := hw.deriv.comp_hasDerivAt_of_eq (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).smul_const z)
      (by simp)
    have e0 : ∀ s : ℂ, w (s • z) = 0 := fun s => by
      rw [h2, map_smul, hz, smul_zero, map_zero]
    simp only [Function.comp_def, e0] at d
    simpa using d.unique (hasDerivAt_const _ _)
  · rw [hM, ContinuousLinearEquiv.trans_apply, M.apply_symm_apply]
    rfl

end PolynomialRingsNs410
