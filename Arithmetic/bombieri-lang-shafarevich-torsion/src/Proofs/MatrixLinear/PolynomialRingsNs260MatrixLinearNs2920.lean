module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Sets.Opens

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs260

open scoped ContDiff
open TopologicalSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def MatrixLinearNs2920 (U : Opens (ι → ℂ)) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ F : (ι → ℂ) → ℂ, ContDiffOn ℂ ∞ F U ∧ ∀ x : U, f x = F x}
  mul_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x * F' x, hF.mul hF', fun x => by simp [h, h']⟩
  add_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x + F' x, hF.add hF', fun x => by simp [h, h']⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiffOn_const, fun _ => rfl⟩

variable {U : Opens (ι → ℂ)} {V : Opens (κ → ℂ)}

def MatrixLinearNs2920.matrixLinearDef_578 (F : (ι → ℂ) → ℂ) (hF : ContDiffOn ℂ ∞ F U) : MatrixLinearNs2920 U :=
  ⟨fun x => F x, F, hF, fun _ => rfl⟩

def MatrixLinearNs2920.extend_2 (f : MatrixLinearNs2920 U) : (ι → ℂ) → ℂ := Function.extend Subtype.val f.1 0

@[simp]
theorem MatrixLinearNs2920.matrix_linear_eq_lem_10724 (f : MatrixLinearNs2920 U) (x : U) : MatrixLinearNs2920.extend_2 f x = f.1 x :=
  Subtype.val_injective.extend_apply _ _ x

theorem MatrixLinearNs2920.matrix_linear_eq_lem_1984 (f : MatrixLinearNs2920 U) : ContDiffOn ℂ ∞ (MatrixLinearNs2920.extend_2 f) U := by
  obtain ⟨F, hF, h⟩ := f.2
  exact hF.congr fun x hx => (MatrixLinearNs2920.matrix_linear_eq_lem_10724 f ⟨x, hx⟩).trans (h ⟨x, hx⟩)

theorem MatrixLinearNs2920.diff_prop_lem_32 (f : MatrixLinearNs2920 U) {x : ι → ℂ} (hx : x ∈ U) :
    DifferentiableAt ℂ (MatrixLinearNs2920.extend_2 f) x :=
  ((MatrixLinearNs2920.matrix_linear_eq_lem_1984 f).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem MatrixLinearNs2920.cont_eq_lem_16 (f : MatrixLinearNs2920 U) : Continuous f.1 := by
  have h := (MatrixLinearNs2920.matrix_linear_eq_lem_1984 f).continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at h
  convert h using 1
  funext x
  simp

theorem MatrixLinearNs2920.deriv_eq_lem_232 (f : MatrixLinearNs2920 U) {F : (ι → ℂ) → ℂ} (h : ∀ x : U, f.1 x = F x) (x : U) :
    fderiv ℂ (MatrixLinearNs2920.extend_2 f) x = fderiv ℂ F x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (MatrixLinearNs2920.matrix_linear_eq_lem_10724 f ⟨y, hy⟩).trans (h ⟨y, hy⟩)

theorem MatrixLinearNs2920.deriv_eq_lem_190 (f : MatrixLinearNs2920 U) (v : ι → ℂ) :
    ContDiffOn ℂ ∞ (fun x => fderiv ℂ (MatrixLinearNs2920.extend_2 f) x v) U := by
  exact ((MatrixLinearNs2920.matrix_linear_eq_lem_1984 f).fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const

def MatrixLinearNs2920.matrixLinearDef_750 (U : Opens (ι → ℂ)) (v : ι → ℂ) : Derivation ℂ (MatrixLinearNs2920 U) (MatrixLinearNs2920 U) where
  toFun f := MatrixLinearNs2920.matrixLinearDef_578 _ (MatrixLinearNs2920.deriv_eq_lem_190 f v)
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (MatrixLinearNs2920.extend_2 (f + g)) x v =
      fderiv ℂ (MatrixLinearNs2920.extend_2 f) x v + fderiv ℂ (MatrixLinearNs2920.extend_2 g) x v
    rw [MatrixLinearNs2920.deriv_eq_lem_232 (f + g) (F := MatrixLinearNs2920.extend_2 f + MatrixLinearNs2920.extend_2 g)
      (fun y => by simp) x, ((MatrixLinearNs2920.diff_prop_lem_32 f x.2).hasFDerivAt.add
      (MatrixLinearNs2920.diff_prop_lem_32 g x.2).hasFDerivAt).fderiv]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (MatrixLinearNs2920.extend_2 (c • f)) x v = c * fderiv ℂ (MatrixLinearNs2920.extend_2 f) x v
    rw [MatrixLinearNs2920.deriv_eq_lem_232 (c • f) (F := fun y => c * MatrixLinearNs2920.extend_2 f y) (fun y => by simp) x,
      ((MatrixLinearNs2920.diff_prop_lem_32 f x.2).hasFDerivAt.const_mul c).fderiv]
    rfl
  map_one_eq_zero' := Subtype.ext <| funext fun x => show fderiv ℂ (MatrixLinearNs2920.extend_2 1) x v = 0 by
    rw [MatrixLinearNs2920.deriv_eq_lem_232 1 (F := fun _ => 1) (fun y => rfl) x, (hasFDerivAt_const (1 : ℂ) _).fderiv]
    rfl
  leibniz' f g := Subtype.ext <| funext fun x => show fderiv ℂ (MatrixLinearNs2920.extend_2 (f * g)) x v =
      f.1 x * fderiv ℂ (MatrixLinearNs2920.extend_2 g) x v + g.1 x * fderiv ℂ (MatrixLinearNs2920.extend_2 f) x v by
    rw [MatrixLinearNs2920.deriv_eq_lem_232 (f * g) (F := MatrixLinearNs2920.extend_2 f * MatrixLinearNs2920.extend_2 g)
      (fun y => by simp) x, ((MatrixLinearNs2920.diff_prop_lem_32 f x.2).hasFDerivAt.mul
      (MatrixLinearNs2920.diff_prop_lem_32 g x.2).hasFDerivAt).fderiv]
    simp

theorem MatrixLinearNs2920.matrix_linear_eq_lem_3016 (v : ι → ℂ) (f : MatrixLinearNs2920 U) (x : U) :
    (MatrixLinearNs2920.matrixLinearDef_750 U v f).1 x = fderiv ℂ (MatrixLinearNs2920.extend_2 f) x v := rfl

theorem MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 (v : ι → ℂ) (f : MatrixLinearNs2920 U) {F : (ι → ℂ) → ℂ}
    (h : ∀ x : U, f.1 x = F x) (x : U) {d : ℂ} (hd : HasDerivAt (fun t : ℂ => F (x.1 + t • v)) d 0) :
    (MatrixLinearNs2920.matrixLinearDef_750 U v f).1 x = d := by
  rw [MatrixLinearNs2920.matrix_linear_eq_lem_3016, MatrixLinearNs2920.deriv_eq_lem_232 f h]
  have hF : DifferentiableAt ℂ F x := by
    refine (MatrixLinearNs2920.diff_prop_lem_32 f x.2).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (h ⟨y, hy⟩).symm.trans (MatrixLinearNs2920.matrix_linear_eq_lem_10724 f ⟨y, hy⟩).symm
  have hl : HasDerivAt (fun t : ℂ => x.1 + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x.1
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x.1 + (0 : ℂ) • v) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).unique hd

def MatrixLinearNs2920.value_2 (x : U) : MatrixLinearNs2920 U →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : U => ℂ) x).comp (MatrixLinearNs2920 U).val

def MatrixLinearNs2920.matrixLinearDef_40 (Φ : (ι → ℂ) → κ → ℂ) (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U V) :
    MatrixLinearNs2920 V →ₐ[ℂ] MatrixLinearNs2920 U where
  toFun f := ⟨fun x => f.1 ⟨Φ x, hm x.2⟩, fun x => MatrixLinearNs2920.extend_2 f (Φ x),
    (MatrixLinearNs2920.matrix_linear_eq_lem_1984 f).comp hΦ hm, fun x => (MatrixLinearNs2920.matrix_linear_eq_lem_10724 f ⟨Φ x, hm x.2⟩).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def MatrixLinearNs2920.matrixDetDerivDef [DecidableEq ι] (f : ι → MatrixLinearNs2920 U) : MatrixLinearNs2920 U :=
  (Matrix.of fun s t : ι => MatrixLinearNs2920.matrixLinearDef_750 U (Pi.single t 1) (f s)).det

theorem MatrixLinearNs2920.matrix_det_deriv_eq_lem_14 [DecidableEq ι] (f : ι → MatrixLinearNs2920 U) (x : U) :
    (MatrixLinearNs2920.matrixDetDerivDef f).1 x =
      (Matrix.of fun s t : ι => fderiv ℂ (MatrixLinearNs2920.extend_2 (f s)) x (Pi.single t 1)).det :=
  AlgHom.map_det (MatrixLinearNs2920.value_2 x) (Matrix.of fun s t : ι => MatrixLinearNs2920.matrixLinearDef_750 U (Pi.single t 1) (f s))

theorem MatrixLinearNs2920.det_deriv_eq_lem [DecidableEq ι] {U' : Opens (ι → ℂ)} (Φ : (ι → ℂ) → ι → ℂ)
    (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U U') (f : ι → MatrixLinearNs2920 U') (x : U) :
    (MatrixLinearNs2920.matrixDetDerivDef fun s => MatrixLinearNs2920.matrixLinearDef_40 Φ hΦ hm (f s)).1 x =
      (MatrixLinearNs2920.matrixDetDerivDef f).1 ⟨Φ x, hm x.2⟩ * LinearMap.det (fderiv ℂ Φ x : (ι → ℂ) →ₗ[ℂ] ι → ℂ) := by
  set L : (ι → ℂ) →ₗ[ℂ] ι → ℂ :=
    LinearMap.pi fun s => (fderiv ℂ (MatrixLinearNs2920.extend_2 (f s)) (Φ x) : (ι → ℂ) →ₗ[ℂ] ℂ) with hL
  have h_diff_hyp_60 : DifferentiableAt ℂ Φ x :=
    (hΦ.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hA : (Matrix.of fun s t : ι => fderiv ℂ (MatrixLinearNs2920.extend_2 (f s)) (Φ x) (Pi.single t 1)) =
      LinearMap.toMatrix' L := by
    ext s t
    simp [LinearMap.toMatrix'_apply, L]
  rw [MatrixLinearNs2920.matrix_det_deriv_eq_lem_14, MatrixLinearNs2920.matrix_det_deriv_eq_lem_14, ← LinearMap.det_toMatrix', hA, ← Matrix.det_mul,
    ← LinearMap.toMatrix'_comp]
  congr 1
  ext s t
  have matrix_eq_lem_1888 : ∀ y : U, (MatrixLinearNs2920.matrixLinearDef_40 Φ hΦ hm (f s)).1 y = (MatrixLinearNs2920.extend_2 (f s) ∘ Φ) y :=
    fun y => (MatrixLinearNs2920.matrix_linear_eq_lem_10724 (f s) ⟨Φ y, hm y.2⟩).symm
  rw [Matrix.of_apply, MatrixLinearNs2920.deriv_eq_lem_232 _ matrix_eq_lem_1888 x,
    fderiv_comp (x : ι → ℂ) (MatrixLinearNs2920.diff_prop_lem_32 (f s) (hm x.2)) h_diff_hyp_60]
  simp [LinearMap.toMatrix'_apply, L]

theorem MatrixLinearNs2920.matrix_linear_eq_zero_of_convex_lem (hU : Convex ℝ (U : Set (ι → ℂ))) (f : MatrixLinearNs2920 U) (x : U)
    (h : ∀ᶠ y in nhds x, f.1 y = 0) : f = 0 := by
  apply Subtype.ext
  funext y
  change f.1 y = 0
  set ℓ : ℂ → ι → ℂ := fun t => x.1 + t • (y.1 - x.1) with hℓ
  have h_cont_hyp_6 : Continuous ℓ := by fun_prop
  set S : Set ℂ := ℓ ⁻¹' U with hS
  have hSo : IsOpen S := U.isOpen.preimage h_cont_hyp_6
  have hSc : Convex ℝ S := by
    intro a ha b hb θ μ hθ hμ h_le_hyp_15394
    have h_eq_hyp_2752 : (θ : ℂ) + μ = 1 := by exact_mod_cast h_le_hyp_15394
    have key : ℓ (θ • a + μ • b) = θ • ℓ a + μ • ℓ b := by
      funext i
      simp only [hℓ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (x.1 i) * h_eq_hyp_2752.symm
    change ℓ (θ • a + μ • b) ∈ (U : Set (ι → ℂ))
    rw [key]
    exact hU ha hb hθ hμ h_le_hyp_15394
  have h0 : (0 : ℂ) ∈ S := by simp [hS, hℓ]
  have h1 : (1 : ℂ) ∈ S := by simp [hS, hℓ]
  have hd : DifferentiableOn ℂ (fun t => MatrixLinearNs2920.extend_2 f (ℓ t)) S := fun t ht =>
    ((MatrixLinearNs2920.diff_prop_lem_32 f ht).comp t (by fun_prop : DifferentiableAt ℂ ℓ t)).differentiableWithinAt
  have hx : ∀ᶠ z in nhds x.1, MatrixLinearNs2920.extend_2 f z = 0 := by
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h
    filter_upwards [h, U.isOpen.mem_nhds x.2] with z hz h_mem_hyp_1992
    rw [show z = (⟨z, h_mem_hyp_1992⟩ : U).1 from rfl, MatrixLinearNs2920.matrix_linear_eq_lem_10724]
    exact hz _ rfl
  have ht : Filter.Tendsto ℓ (nhds 0) (nhds x.1) := by
    simpa [hℓ] using h_cont_hyp_6.tendsto 0
  have hz := (hd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0
    (ht.eventually hx) h1
  simpa [hℓ] using hz

theorem MatrixLinearNs2920.matrix_linear_prop_of_convex_lem (hU : Convex ℝ (U : Set (ι → ℂ))) (coeff_ne_zero_of_val_lem : (U : Set (ι → ℂ)).Nonempty) :
    IsDomain (MatrixLinearNs2920 U) := by
  obtain ⟨x₀, hx₀⟩ := coeff_ne_zero_of_val_lem
  have : Nontrivial (MatrixLinearNs2920 U) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : MatrixLinearNs2920 U => f.1 ⟨x₀, hx₀⟩) h
    simp at this⟩⟩
  have : NoZeroDivisors (MatrixLinearNs2920 U) := ⟨fun {f g} hfg => by
    by_contra hc
    obtain ⟨x, hx⟩ : ∃ x : U, f.1 x ≠ 0 := by
      by_contra hf
      exact hc (Or.inl (Subtype.ext (funext fun y => not_not.1 fun hy => hf ⟨y, hy⟩)))
    refine hc (Or.inr ?_)
    refine (MatrixLinearNs2920.matrix_linear_eq_zero_of_convex_lem hU g x ?_)
    filter_upwards [(MatrixLinearNs2920.cont_eq_lem_16 f).continuousAt.eventually_ne hx] with y hy
    have : f.1 y * g.1 y = 0 := congrArg (fun k : MatrixLinearNs2920 U => k.1 y) hfg
    exact (mul_eq_zero.1 this).resolve_left hy⟩
  exact NoZeroDivisors.to_isDomain _

end Arithmetic2.PolynomialRingsNs260
