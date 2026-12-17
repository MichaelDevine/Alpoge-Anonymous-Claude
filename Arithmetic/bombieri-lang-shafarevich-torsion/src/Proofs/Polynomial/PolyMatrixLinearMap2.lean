import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.Scheme.SchemeMatrixSubmoduleEq
import Proofs.Polynomial.PolyMatrixComplexDefs
import Proofs.Measure.MeasureIntegralFinrank2

namespace aux_sym_3715.AuxNs3923

open AuxNs372 Matrix Complex Filter Topology Polynomial
open aux_sym_4191 (complexDef_566)
variable {ν ν' ι A A' : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [AddCommGroup A] [AddCommGroup A']
  {π : (ν → ℂ) →+ A} {π' : (ν' → ℂ) →+ A'} {f : (ν → ℂ) → ι → ℂ} {P : ℂ × ℂ} {ψ α : ℂ × ℂ → A}
  {σ : RingAut ℂ}

omit [Fintype ι] in
theorem of_complex_lem_256 {x y : ι → ℂ} (h : complexDef_566 x y) : complexDef_566 y x := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

omit [Fintype ι] in
theorem of_complex_lem_781 {x y z : ι → ℂ} (h : complexDef_566 x y) (k : complexDef_566 y z) : complexDef_566 x z := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := k
  exact ⟨c * d, mul_ne_zero c0 d0, by rw [smul_smul]⟩

omit [Fintype ι] in
theorem eq_of_complex_lem_442 {x y : ι → ℂ} (h : complexDef_566 x y) (i : ι) : (x i)⁻¹ • x = (y i)⁻¹ • y := by
  obtain ⟨c, c0, rfl⟩ := h
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ c0, mul_one]

theorem complex_analytic_ne_zero_lem_7 (h : AuxNs79 π f) (z₀ : ν → ℂ) : ∃ (i : ι) (G : (ι → ℂ) → ν → ℂ), f z₀ i ≠ 0 ∧
    AnalyticAt ℂ G ((f z₀ i)⁻¹ • f z₀) ∧ ∀ᶠ z in 𝓝 z₀, G ((f z i)⁻¹ • f z) = z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne z₀)
  replace hi : f z₀ i ≠ 0 := hi
  have aux_sym_10778 : AnalyticAt ℂ f z₀ :=
    AuxNs2092.K.complex_of_deriv_lem_4 isOpen_univ h.diff.differentiableOn z₀ trivial
  have aux_sym_5436 : AnalyticAt ℂ (fun z => f z i) z₀ := analyticAt_pi_iff.1 aux_sym_10778 i
  obtain ⟨ch, hch⟩ : ∃ ch : (ν → ℂ) → ι → ℂ, ch = fun z => (f z i)⁻¹ • f z := ⟨_, rfl⟩
  have ac : AnalyticAt ℂ ch z₀ := hch ▸ (aux_sym_5436.inv hi).smul aux_sym_10778
  have ev : f =ᶠ[𝓝 z₀] fun z => f z i • ch z := by
    filter_upwards [aux_sym_5436.continuousAt.eventually_ne hi] with z hz
    rw [hch, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have d := (aux_sym_5436.differentiableAt.hasFDerivAt.fun_smul ac.differentiableAt.hasFDerivAt).congr_of_eventuallyEq ev
  have inj : LinearMap.ker (fderiv ℂ ch z₀ : (ν → ℂ) →ₗ[ℂ] ι → ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    replace ht : fderiv ℂ ch z₀ t = 0 := ht
    refine h.aux_sym_8220 z₀ t (fderiv ℂ (fun z => f z i) z₀ t * (f z₀ i)⁻¹) ?_
    rw [d.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ht, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply]
    rw [hch, smul_smul]
  obtain ⟨L₀, hL⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  let L := LinearMap.toContinuousLinearMap L₀
  have aux_sym_10696 : AnalyticAt ℂ (L ∘ ch) z₀ := (L.analyticAt _).comp ac
  have aux_sym_5214 : HasFDerivAt (L ∘ ch) (ContinuousLinearEquiv.refl ℂ (ν → ℂ) : (ν → ℂ) →L[ℂ] ν → ℂ) z₀ := by
    refine (L.hasFDerivAt.comp z₀ ac.differentiableAt.hasFDerivAt).congr_fderiv ?_
    ext1 t
    exact LinearMap.congr_fun hL t
  have aux_sym_9065 : ContDiffAt ℂ ⊤ (L ∘ ch) z₀ := aux_sym_10696.contDiffAt
  have n0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨i, aux_sym_9065.localInverse aux_sym_5214 n0 ∘ L, hi, ?_, ?_⟩
  · have := (aux_sym_9065.to_localInverse aux_sym_5214 n0).analyticAt
    refine AnalyticAt.comp ?_ (L.analyticAt _)
    convert this using 1
    rw [hch]; rfl
  · have := (aux_sym_9065.hasStrictFDerivAt' aux_sym_5214 n0).eventually_left_inverse
    subst hch
    exact this

theorem AuxNs79.aux_sym_2866 (h : AuxNs79 π f) : auxDef_13567 π := by
  obtain ⟨i, G, -, -, e⟩ := complex_analytic_ne_zero_lem_7 h 0
  refine eventually_nhdsWithin_iff.2 (e.mono fun z hz z0 p => z0 ?_)
  rw [eq_of_complex_lem_442 ((h.inj z 0).2 (by rw [p, map_zero])) i, e.self_of_nhds] at hz
  exact hz.symm

end aux_sym_3715.AuxNs3923
