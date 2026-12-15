import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.SchemesCurves.CoreArithmeticNs3002RelSumExists6
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3002
open MatrixLinearNs2160.MatrixLinearNs718.J

theorem rel (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred) : UniformBounds.MvpolyPolyStruct108 := by
  intro k F L _ _ _ _ _ _ _ _ σ τ _ _ _ _ z D D' e f f' hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have complex_analytic_eq_lem_432 := core_arithmetic_eq_of_disjoint_lem f.tb f.dual f'.dual hF
  refine ⟨complex_analytic_eq_lem_432, fun O o m g γ => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, h⟩
    have key : ∃ w : τ → L, (∀ i, w i ∈ O) ∧ O.valuation (IsDerivExistsPred14 D u) ≤ O.valuation (IsDerivExistsPred14 D' w) := by
      rcases val_iff_lem_404 F L f'.fg τ (z ∘ e) D' f' O o with a | ⟨w, i, val_iff_lem_160, un⟩
      · obtain ⟨w, hw, q⟩ := a (IsDerivExistsPred14 D u)
        exact ⟨w, hw, by rwa [one_mul, pow_one] at q⟩
      · refine ⟨w, (val_abs_ne_zero_lem_4 F L f'.fg τ O w i val_iff_lem_160).2.1, witt_subspace_eq_lem_578 f.tb f'.tb f.dual complex_analytic_eq_lem_432 hF O o.2 w val_iff_lem_160.1 (fun δ p q a ha => ?_) u hu⟩
        refine deriv_sum_eq_of_coeff_lem F L f'.fg τ O w i (δ.restrictScalars ℤ) val_iff_lem_160 un ?_ a trivial ha
        rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) _
        · exact p c
        · exact q j
    obtain ⟨w, hw, q⟩ := key
    exact ⟨w, hw, h.trans (mul_le_mul_right (pow_le_pow_left' q m) γ)⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨convexMeasureDef_370 e z u, fun i => ?_, by rwa [schemes_curves_eq_lem_72 f.dual complex_analytic_eq_lem_432]⟩
    obtain ⟨x, rfl⟩ := (expDef_4 e).surjective i
    rw [schemes_curves_mem_lem_254]
    rcases x with j | b
    · exact hu j
    · obtain ⟨c, hc⟩ := hF b.1 b.2
      show z b.1 ∈ O
      rw [← hc]
      exact o.2 c

end UniformBounds.CoreArithmeticNs3002
