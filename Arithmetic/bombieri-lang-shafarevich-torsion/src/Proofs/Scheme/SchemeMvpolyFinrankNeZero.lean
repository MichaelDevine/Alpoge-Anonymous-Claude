import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom12
import Proofs.MvPolynomial.MvpolyPolyFinrank11
import Proofs.Scheme.SchemeMvpolyIdeal3
import Proofs.MvPolynomial.MvpolyLinearMapRingHomEq
import Proofs.Matrix.MatrixFilter2
import Proofs.Scheme.SchemeRingHomEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHomEq

namespace aux_sym_1701

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AuxNs1944 AuxNs372
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : aux_sym_4014 →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F} {c : AuxStruct9 A.X ι} {c' : AuxStruct9 B.X κ}
  {u : E →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))} {u' : E' →+ aux_sym_3628 B (e.comp (algebraMap F aux_sym_4014))}
set_option linter.unusedSectionVars false
namespace aux_sym_3254

open Filter Topology

theorem ne_zero_of_ring_hom_complex_lem_4 {σ : K →+* ℂ} {P : aux_sym_3628 A σ} {x : ι → ℂ} (h : c.aux_sym_6738 P.aux_decl_92 x) : x ≠ 0 := by
  obtain ⟨j, -, h, -⟩ := h
  rintro rfl
  exact h.ne_zero rfl

theorem aux_iff_lem_1585 {σ : K →+* ℂ} {P Q : aux_sym_3628 A σ} {x y : ι → ℂ} (h : c.aux_sym_6738 P.aux_decl_92 x) (k : c.aux_sym_6738 Q.aux_decl_92 y) :
    P = Q ↔ ∃ a : ℂ, x = a • y := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := (AuxStruct9.aux_sym_6738.smul c k).1 (e ▸ h)
    exact ⟨a, ha⟩
  · have a0 : a ≠ 0 := fun z => ne_zero_of_ring_hom_complex_lem_4 h (by rw [e, z, zero_smul])
    exact aux_sym_3628.ext (congrArg (·.left) (AuxStruct9.aux_sym_6738.ext c (P := P.hom) (Q := Q.hom) h
      ((AuxStruct9.aux_sym_6738.smul c k).2 ⟨Units.mk0 a a0, e⟩)))

theorem aux_sym_37 {R : Type} [CommRing R] {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) : ∃ Z : Γ(Y, U) →+* R,
      (∀ s, Z s = ev P U s) ∧ P = schemeRingHomDef_27 Z ≫ hU.fromSpec := by
  refine ⟨(P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun s => by
    rw [ev, dif_pos h]; rfl, ?_⟩
  change P = Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp]
  simp

theorem aux_sym_5811 (h : AuxNs104 e Λ f) (k : AuxNs6098 e A c Λ f u) : aux_sym_5868.aux_sym_8435 u := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
  have d : ∀ i, DifferentiableAt ℂ (fun z => f z i) 0 := differentiableAt_pi.1 (h.diff 0)
  have n : ∀ᶠ z in 𝓝 0, f z j ≠ 0 := (d j).continuousAt.eventually_ne hj
  have m : ∀ z, f z j ≠ 0 → ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ c.U j := fun z hz =>
    (AuxStruct9.aux_sym_6738.aux_sym_7565 c (k.co z) j).1.2 hz.isUnit
  choose Z aux_sym_7014 aux_sym_619 using fun z hz => aux_sym_37 (c.aux_sym_3151 j) (m z hz)
  let Z' : E → Γ(A.X.left, c.U j) →+* ℂ := fun z => if hz : f z j ≠ 0 then Z z hz else Z 0 hj
  have e1 : ∀ᶠ z in 𝓝 0, (∀ s, Z' z s = ev (u z).aux_decl_92 (c.U j) s) ∧
      (u z).aux_decl_92 = schemeRingHomDef_27 (Z' z) ≫ (c.aux_sym_3151 j).fromSpec := n.mono fun z hz => by
    simp only [Z', dif_pos hz]
    exact ⟨aux_sym_7014 z hz, aux_sym_619 z hz⟩
  have e2 : ∀ s, DifferentiableAt ℂ (fun z => Z' z s) 0 := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun z => eval₂ (e.comp (algebraMap K aux_sym_4014))
      (fun i => f z i / f z j) p) ?_ ((n.and e1).mono fun z hz => ?_)
    · clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
      | mul_X p i hp =>
        simpa only [eval₂_mul, eval₂_X] using hp.fun_mul (aux_sym_5868.complex_deriv_lem_118 (d i) (d j) hj)
    · refine (hz.2.1 s).trans ((hp ℂ _ (u z).hom (m z hz.1)).trans ?_)
      congr 1
      funext i
      rw [(AuxStruct9.aux_sym_6738.aux_sym_7565 c (k.co z) j).2 hz.1.isUnit i, mul_div_cancel_left₀ _ hz.1]
      rfl
  refine ⟨u.map_zero, fun W s hs => ?_⟩
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_5868.of_complex_lem_481 (c.aux_sym_3151 j).fromSpec e2 (e1.self_of_nhds.2 ▸ hs) s
  exact ⟨(aux_sym_5336.and e1).mono fun x hx => hx.2.2 ▸ hx.1,
    aux_sym_5555.congr_of_eventuallyEq (e1.mono fun x hx => congrArg (ev · W s) hx.2)⟩

theorem aux_sym_4293 {X : Type} [Countable X] (g : ℂ → X) : ∃ s t, s ≠ t ∧ g s = g t := by
  by_contra! h
  exact not_injective_uncountable_countable (fun x : ℝ => g x) fun s t e =>
    by_contra fun n => h s t (fun k => n (Complex.ofReal_injective k)) e

theorem aux_sym_1139 {G : Type} [AddCommGroup G] {v : E' →+ G} (aux_sym_6589 : Countable v.ker) {M : E →L[ℂ] E'}
    (h : ∀ y, ∃ z, v (M z) = v y) : Function.Surjective M := fun y => by
  choose z hz using h
  obtain ⟨s, t, ne, k⟩ := aux_sym_4293 (fun s : ℂ =>
    (⟨M (z (s • y)) - s • y, by rw [AddMonoidHom.mem_ker, map_sub, hz, sub_self]⟩ : v.ker))
  refine ⟨(s - t)⁻¹ • (z (s • y) - z (t • y)), ?_⟩
  rw [map_smul, map_sub, sub_eq_sub_iff_sub_eq_sub.1 (congrArg Subtype.val k), ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 ne)]

theorem aux_lem_601 (h : AuxNs104 e Λ f) : Countable Λ := by
  obtain ⟨b, rfl⟩ := h.aux_decl_210
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

theorem complex_eq_of_ring_hom_lem_7 {σ : K →+* ℂ} {V : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ aux_sym_3628 A σ} (aux_sym_6589 : RingHomComplexDerivStruct t v) {w : E →+ aux_sym_3628 A σ} (hw : aux_sym_5868.aux_sym_8435 w)
    (s : Function.Surjective w) : ∃ M : E →L[ℂ] (Fin (dim A) → ℂ), Function.Surjective M ∧
      ∀ z, w z = v (M z) := by
  have k := (aux_sym_5868.aux_decl_21 aux_sym_6589).2.2 _ w _ hw (hasFDerivAt_pi.2 fun i => (hw.aux_sym_5811 _ (t i) (by
    rw [map_zero, ← v.map_zero]; exact aux_sym_6589.mem)).2.hasFDerivAt)
  have := (aux_sym_5868.aux_decl_21 aux_sym_6589).1.1
  exact ⟨_, aux_sym_1139 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance) fun y =>
    (s (v y)).imp fun z hz => (k z).symm.trans hz, k⟩

theorem aux_lem_29120 (h : AuxNs104 e Λ f) (k : AuxNs6098 e A c Λ f u) {V : A.X.left.Opens}
    {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))} (aux_sym_6589 : RingHomComplexDerivStruct t v) :
    ∃ M : E ≃L[ℂ] (Fin (dim A) → ℂ), ∀ z, u z = v (M z) := by
  obtain ⟨M, h1, h2⟩ := complex_eq_of_ring_hom_lem_7 aux_sym_6589 (aux_sym_5811 h k) k.surj
  have := aux_lem_601 h
  refine ⟨(LinearEquiv.ofBijective M.toLinearMap ⟨(injective_iff_map_eq_zero M).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv, h2⟩
  obtain ⟨s, t, ne, e⟩ := aux_sym_4293 (fun s : ℂ => (⟨s • z, by
    rw [← k.ker, AddMonoidHom.mem_ker, h2, map_smul, hz, smul_zero, map_zero]⟩ : Λ))
  exact by_contra fun z0 => ne (smul_left_injective ℂ z0 (congrArg Subtype.val e))

end aux_sym_3254

open aux_sym_3254

theorem aux_lem_462 (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) :
    Function.Injective fun P : AuxStruct92 A => aux_sym_3628.map A e rfl P :=
  injective_of_ring_hom_lem_3 A e rfl

theorem AuxNs6098.aux_sym_3431 (k : AuxNs6098 e A c Λ f u) (z : E) : (∃ P : AuxStruct92 A, aux_sym_3628.map A e rfl P = u z) ↔
    ∃ (c : ℂ) (y : ι → aux_sym_4014), f z = c • fun i => e (y i) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨y, hy⟩ := c.aux_sym_4273 P.aux_decl_92
    obtain ⟨a, ha⟩ := (aux_iff_lem_1585 (k.co z) (Q := aux_sym_3628.map A e rfl P) (AuxStruct9.aux_sym_6738.map c e hy)).1 hP.symm
    exact ⟨a, y, ha⟩
  · rintro ⟨a, y, h⟩
    have a0 : a ≠ 0 := fun z0 => ne_zero_of_ring_hom_complex_lem_4 (k.co z) (by rw [h, z0, zero_smul])
    obtain ⟨Q, -, h2⟩ := AuxStruct9.aux_sym_6738.aux_sym_188 c (algebraMap K aux_sym_4014) e (P := (u z).hom) (x := y)
      ((AuxStruct9.aux_sym_6738.smul c (k.co z)).2 ⟨(Units.mk0 a a0)⁻¹, by
        rw [h, eq_inv_smul_iff]; rfl⟩)
    exact ⟨Additive.ofMul Q, aux_sym_3628.ext h2⟩

theorem AuxNs6098.aux_sym_7594 (k : AuxNs6098 e A c Λ f u) {g : AuxNs181 K} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g.1 x))
    {P : AuxStruct92 A} {z : E} (hP : aux_sym_3628.map A e rfl P = u z) (w : E) :
    aux_sym_3628.map A e rfl (g • P) = u w ↔ ∃ c : ℂ, (fun i => σ (f z i)) = c • f w := by
  refine aux_iff_lem_1585 ?_ (k.co w)
  have := AuxStruct9.aux_sym_6738.map c (σ : ℂ →+* ℂ) (k.co z)
  rw [← hP, eq_of_ring_hom_lem_208, ← Category.assoc, AuxNs335.aux_eq_lem_7905,
    show (σ : ℂ →+* ℂ).comp e = e.comp (g.1 : aux_sym_4014 →+* aux_sym_4014) from RingHom.ext hσ, ← AuxNs335.aux_eq_lem_7905,
    Category.assoc] at this
  exact this

theorem AuxNs6098.dim (h : AuxNs104 e Λ f) (k : AuxNs6098 e A c Λ f u) : dim A = Module.finrank ℂ E := by
  obtain ⟨a⟩ := aux_lem_22947 K A
  obtain ⟨v, aux_sym_6589⟩ := a.exp (e.comp (algebraMap K aux_sym_4014))
  obtain ⟨M, -⟩ := aux_lem_29120 h k aux_sym_6589
  simpa using M.toLinearEquiv.finrank_eq.symm

theorem AuxNs6098.exp (h : AuxNs104 e Λ f) (k : AuxNs6098 e A c Λ f u) {I : Type} [Fintype I]
    {U : A.X.left.Opens} {t : I → Γ(A.X.left, U)}
    {w : (I → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))} (hw : RingHomComplexDerivStruct t w) :
    ∃ T : (I → ℂ) ≃L[ℂ] E, ∀ z, w z = u (T z) := by
  obtain ⟨a⟩ := aux_lem_22947 K A
  obtain ⟨v, aux_sym_6589⟩ := a.exp (e.comp (algebraMap K aux_sym_4014))
  obtain ⟨M, hM⟩ := aux_lem_29120 h k aux_sym_6589
  obtain ⟨N, h1, h2⟩ := complex_eq_of_ring_hom_lem_7 aux_sym_6589 (aux_sym_5868.aux_lem_1969 hw) hw.surj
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

end aux_sym_1701
