module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Sets.Opens

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxStruct51

open scoped ContDiff
open TopologicalSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def AuxNs6910 (U : Opens (ι → ℂ)) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ F : (ι → ℂ) → ℂ, ContDiffOn ℂ ∞ F U ∧ ∀ x : U, f x = F x}
  mul_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x * F' x, hF.mul hF', fun x => by simp [h, h']⟩
  add_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x + F' x, hF.add hF', fun x => by simp [h, h']⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiffOn_const, fun _ => rfl⟩

variable {U : Opens (ι → ℂ)} {V : Opens (κ → ℂ)}

def AuxNs6910.complexDef_222 (F : (ι → ℂ) → ℂ) (hF : ContDiffOn ℂ ∞ F U) : AuxNs6910 U :=
  ⟨fun x => F x, F, hF, fun _ => rfl⟩

def AuxNs6910.aux_sym_383 (f : AuxNs6910 U) : (ι → ℂ) → ℂ := Function.extend Subtype.val f.1 0

@[simp]
theorem AuxNs6910.aux_eq_lem_12587 (f : AuxNs6910 U) (x : U) : AuxNs6910.aux_sym_383 f x = f.1 x :=
  Subtype.val_injective.extend_apply _ _ x

theorem AuxNs6910.complex_lem_50 (f : AuxNs6910 U) : ContDiffOn ℂ ∞ (AuxNs6910.aux_sym_383 f) U := by
  obtain ⟨F, hF, h⟩ := f.2
  exact hF.congr fun x hx => (AuxNs6910.aux_eq_lem_12587 f ⟨x, hx⟩).trans (h ⟨x, hx⟩)

theorem AuxNs6910.complex_deriv_lem_153 (f : AuxNs6910 U) {x : ι → ℂ} (hx : x ∈ U) :
    DifferentiableAt ℂ (AuxNs6910.aux_sym_383 f) x :=
  ((AuxNs6910.complex_lem_50 f).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem AuxNs6910.continuous_lem_6 (f : AuxNs6910 U) : Continuous f.1 := by
  have h := (AuxNs6910.complex_lem_50 f).continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at h
  convert h using 1
  funext x
  simp

theorem AuxNs6910.complex_deriv_eq_lem_16 (f : AuxNs6910 U) {F : (ι → ℂ) → ℂ} (h : ∀ x : U, f.1 x = F x) (x : U) :
    fderiv ℂ (AuxNs6910.aux_sym_383 f) x = fderiv ℂ F x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (AuxNs6910.aux_eq_lem_12587 f ⟨y, hy⟩).trans (h ⟨y, hy⟩)

theorem AuxNs6910.complex_deriv_lem_42 (f : AuxNs6910 U) (v : ι → ℂ) :
    ContDiffOn ℂ ∞ (fun x => fderiv ℂ (AuxNs6910.aux_sym_383 f) x v) U := by
  exact ((AuxNs6910.complex_lem_50 f).fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const

def AuxNs6910.derivation_aux_2 (U : Opens (ι → ℂ)) (v : ι → ℂ) : Derivation ℂ (AuxNs6910 U) (AuxNs6910 U) where
  toFun f := AuxNs6910.complexDef_222 _ (AuxNs6910.complex_deriv_lem_42 f v)
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (AuxNs6910.aux_sym_383 (f + g)) x v =
      fderiv ℂ (AuxNs6910.aux_sym_383 f) x v + fderiv ℂ (AuxNs6910.aux_sym_383 g) x v
    rw [AuxNs6910.complex_deriv_eq_lem_16 (f + g) (F := AuxNs6910.aux_sym_383 f + AuxNs6910.aux_sym_383 g)
      (fun y => by simp) x, ((AuxNs6910.complex_deriv_lem_153 f x.2).hasFDerivAt.add
      (AuxNs6910.complex_deriv_lem_153 g x.2).hasFDerivAt).fderiv]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (AuxNs6910.aux_sym_383 (c • f)) x v = c * fderiv ℂ (AuxNs6910.aux_sym_383 f) x v
    rw [AuxNs6910.complex_deriv_eq_lem_16 (c • f) (F := fun y => c * AuxNs6910.aux_sym_383 f y) (fun y => by simp) x,
      ((AuxNs6910.complex_deriv_lem_153 f x.2).hasFDerivAt.const_mul c).fderiv]
    rfl
  map_one_eq_zero' := Subtype.ext <| funext fun x => show fderiv ℂ (AuxNs6910.aux_sym_383 1) x v = 0 by
    rw [AuxNs6910.complex_deriv_eq_lem_16 1 (F := fun _ => 1) (fun y => rfl) x, (hasFDerivAt_const (1 : ℂ) _).fderiv]
    rfl
  leibniz' f g := Subtype.ext <| funext fun x => show fderiv ℂ (AuxNs6910.aux_sym_383 (f * g)) x v =
      f.1 x * fderiv ℂ (AuxNs6910.aux_sym_383 g) x v + g.1 x * fderiv ℂ (AuxNs6910.aux_sym_383 f) x v by
    rw [AuxNs6910.complex_deriv_eq_lem_16 (f * g) (F := AuxNs6910.aux_sym_383 f * AuxNs6910.aux_sym_383 g)
      (fun y => by simp) x, ((AuxNs6910.complex_deriv_lem_153 f x.2).hasFDerivAt.mul
      (AuxNs6910.complex_deriv_lem_153 g x.2).hasFDerivAt).fderiv]
    simp

theorem AuxNs6910.aux_eq_lem_3718 (v : ι → ℂ) (f : AuxNs6910 U) (x : U) :
    (AuxNs6910.derivation_aux_2 U v f).1 x = fderiv ℂ (AuxNs6910.aux_sym_383 f) x v := rfl

theorem AuxNs6910.eq_of_complex_deriv_lem_18 (v : ι → ℂ) (f : AuxNs6910 U) {F : (ι → ℂ) → ℂ}
    (h : ∀ x : U, f.1 x = F x) (x : U) {d : ℂ} (hd : HasDerivAt (fun t : ℂ => F (x.1 + t • v)) d 0) :
    (AuxNs6910.derivation_aux_2 U v f).1 x = d := by
  rw [AuxNs6910.aux_eq_lem_3718, AuxNs6910.complex_deriv_eq_lem_16 f h]
  have hF : DifferentiableAt ℂ F x := by
    refine (AuxNs6910.complex_deriv_lem_153 f x.2).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (h ⟨y, hy⟩).symm.trans (AuxNs6910.aux_eq_lem_12587 f ⟨y, hy⟩).symm
  have hl : HasDerivAt (fun t : ℂ => x.1 + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x.1
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x.1 + (0 : ℂ) • v) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).unique hd

def AuxNs6910.aux_sym_42 (x : U) : AuxNs6910 U →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : U => ℂ) x).comp (AuxNs6910 U).val

def AuxNs6910.aux_decl_258 (Φ : (ι → ℂ) → κ → ℂ) (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U V) :
    AuxNs6910 V →ₐ[ℂ] AuxNs6910 U where
  toFun f := ⟨fun x => f.1 ⟨Φ x, hm x.2⟩, fun x => AuxNs6910.aux_sym_383 f (Φ x),
    (AuxNs6910.complex_lem_50 f).comp hΦ hm, fun x => (AuxNs6910.aux_eq_lem_12587 f ⟨Φ x, hm x.2⟩).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def AuxNs6910.aux_sym_343 [DecidableEq ι] (f : ι → AuxNs6910 U) : AuxNs6910 U :=
  (Matrix.of fun s t : ι => AuxNs6910.derivation_aux_2 U (Pi.single t 1) (f s)).det

theorem AuxNs6910.matrix_det_lem_21 [DecidableEq ι] (f : ι → AuxNs6910 U) (x : U) :
    (AuxNs6910.aux_sym_343 f).1 x =
      (Matrix.of fun s t : ι => fderiv ℂ (AuxNs6910.aux_sym_383 (f s)) x (Pi.single t 1)).det :=
  AlgHom.map_det (AuxNs6910.aux_sym_42 x) (Matrix.of fun s t : ι => AuxNs6910.derivation_aux_2 U (Pi.single t 1) (f s))

theorem AuxNs6910.det_linear_map_lem [DecidableEq ι] {U' : Opens (ι → ℂ)} (Φ : (ι → ℂ) → ι → ℂ)
    (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U U') (f : ι → AuxNs6910 U') (x : U) :
    (AuxNs6910.aux_sym_343 fun s => AuxNs6910.aux_decl_258 Φ hΦ hm (f s)).1 x =
      (AuxNs6910.aux_sym_343 f).1 ⟨Φ x, hm x.2⟩ * LinearMap.det (fderiv ℂ Φ x : (ι → ℂ) →ₗ[ℂ] ι → ℂ) := by
  set L : (ι → ℂ) →ₗ[ℂ] ι → ℂ :=
    LinearMap.pi fun s => (fderiv ℂ (AuxNs6910.aux_sym_383 (f s)) (Φ x) : (ι → ℂ) →ₗ[ℂ] ℂ) with hL
  have h_step_34320 : DifferentiableAt ℂ Φ x :=
    (hΦ.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hA : (Matrix.of fun s t : ι => fderiv ℂ (AuxNs6910.aux_sym_383 (f s)) (Φ x) (Pi.single t 1)) =
      LinearMap.toMatrix' L := by
    ext s t
    simp [LinearMap.toMatrix'_apply, L]
  rw [AuxNs6910.matrix_det_lem_21, AuxNs6910.matrix_det_lem_21, ← LinearMap.det_toMatrix', hA, ← Matrix.det_mul,
    ← LinearMap.toMatrix'_comp]
  congr 1
  ext s t
  have aux_sym_6822 : ∀ y : U, (AuxNs6910.aux_decl_258 Φ hΦ hm (f s)).1 y = (AuxNs6910.aux_sym_383 (f s) ∘ Φ) y :=
    fun y => (AuxNs6910.aux_eq_lem_12587 (f s) ⟨Φ y, hm y.2⟩).symm
  rw [Matrix.of_apply, AuxNs6910.complex_deriv_eq_lem_16 _ aux_sym_6822 x,
    fderiv_comp (x : ι → ℂ) (AuxNs6910.complex_deriv_lem_153 (f s) (hm x.2)) h_step_34320]
  simp [LinearMap.toMatrix'_apply, L]

theorem AuxNs6910.eq_zero_of_convex_complex_lem_2 (hU : Convex ℝ (U : Set (ι → ℂ))) (f : AuxNs6910 U) (x : U)
    (h : ∀ᶠ y in nhds x, f.1 y = 0) : f = 0 := by
  apply Subtype.ext
  funext y
  change f.1 y = 0
  set ℓ : ℂ → ι → ℂ := fun t => x.1 + t • (y.1 - x.1) with hℓ
  have h_step_1867 : Continuous ℓ := by fun_prop
  set S : Set ℂ := ℓ ⁻¹' U with hS
  have hSo : IsOpen S := U.isOpen.preimage h_step_1867
  have hSc : Convex ℝ S := by
    intro a ha b hb θ μ hθ hμ h_step_55868
    have h_step_15815 : (θ : ℂ) + μ = 1 := by exact_mod_cast h_step_55868
    have key : ℓ (θ • a + μ • b) = θ • ℓ a + μ • ℓ b := by
      funext i
      simp only [hℓ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (x.1 i) * h_step_15815.symm
    change ℓ (θ • a + μ • b) ∈ (U : Set (ι → ℂ))
    rw [key]
    exact hU ha hb hθ hμ h_step_55868
  have h0 : (0 : ℂ) ∈ S := by simp [hS, hℓ]
  have h1 : (1 : ℂ) ∈ S := by simp [hS, hℓ]
  have hd : DifferentiableOn ℂ (fun t => AuxNs6910.aux_sym_383 f (ℓ t)) S := fun t ht =>
    ((AuxNs6910.complex_deriv_lem_153 f ht).comp t (by fun_prop : DifferentiableAt ℂ ℓ t)).differentiableWithinAt
  have hx : ∀ᶠ z in nhds x.1, AuxNs6910.aux_sym_383 f z = 0 := by
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h
    filter_upwards [h, U.isOpen.mem_nhds x.2] with z hz h_step_25586
    rw [show z = (⟨z, h_step_25586⟩ : U).1 from rfl, AuxNs6910.aux_eq_lem_12587]
    exact hz _ rfl
  have ht : Filter.Tendsto ℓ (nhds 0) (nhds x.1) := by
    simpa [hℓ] using h_step_1867.tendsto 0
  have hz := (hd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0
    (ht.eventually hx) h1
  simpa [hℓ] using hz

theorem AuxNs6910.aux_lem_594 (hU : Convex ℝ (U : Set (ι → ℂ))) (aux_sym_8036 : (U : Set (ι → ℂ)).Nonempty) :
    IsDomain (AuxNs6910 U) := by
  obtain ⟨x₀, hx₀⟩ := aux_sym_8036
  have : Nontrivial (AuxNs6910 U) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : AuxNs6910 U => f.1 ⟨x₀, hx₀⟩) h
    simp at this⟩⟩
  have : NoZeroDivisors (AuxNs6910 U) := ⟨fun {f g} hfg => by
    by_contra hc
    obtain ⟨x, hx⟩ : ∃ x : U, f.1 x ≠ 0 := by
      by_contra hf
      exact hc (Or.inl (Subtype.ext (funext fun y => not_not.1 fun hy => hf ⟨y, hy⟩)))
    refine hc (Or.inr ?_)
    refine (AuxNs6910.eq_zero_of_convex_complex_lem_2 hU g x ?_)
    filter_upwards [(AuxNs6910.continuous_lem_6 f).continuousAt.eventually_ne hx] with y hy
    have : f.1 y * g.1 y = 0 := congrArg (fun k : AuxNs6910 U => k.1 y) hfg
    exact (mul_eq_zero.1 this).resolve_left hy⟩
  exact NoZeroDivisors.to_isDomain _

end aux_sym_5167.AuxStruct51
