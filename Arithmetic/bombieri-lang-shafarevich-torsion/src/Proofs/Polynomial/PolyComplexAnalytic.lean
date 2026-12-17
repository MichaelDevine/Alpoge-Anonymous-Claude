import Mathlib
import Proofs.Polynomial.PolyMatrixRingHom5
import Proofs.Analytic.ComplexAnalyticEventuallyEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology Polynomial
open scoped ContDiff

namespace aux_sym_1422.P.AuxNs3087

open aux_sym_1422.P

theorem complex_lem_240 {c : ℂ} (hc : c ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹) ?_ ?_ <;>
  · apply ContinuousLinearMap.ext_ring
    simp [hc]

theorem eq_of_poly_complex_lem_11 (F : Polynomial AuxStruct4) (aux_sym_3129 : ℂ) (hF : (F.map ev).rootMultiplicity aux_sym_3129 = 1) :
    ∃ y : AuxStruct4, ev y = aux_sym_3129 ∧ F.IsRoot y := by
  set p := F.map ev with h_step_12248
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at hF
    exact absurd hF (by norm_num)
  have aux_sym_5102 : p.IsRoot aux_sym_3129 := (rootMultiplicity_pos hp0).mp (by omega)
  have aux_sym_2511 : (derivative p).eval aux_sym_3129 ≠ 0 := fun h => by
    have := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨aux_sym_5102, h⟩
    omega
  choose g hg aux_sym_3576 using fun j => (F.coeff j).2
  set d := F.natDegree
  set G : ℂ × ℂ → ℂ := fun v => ∑ j ∈ Finset.range (d + 1), g j v.1 * v.2 ^ j with h_step_15761
  have h_step_16401 : AnalyticAt ℂ G (0, aux_sym_3129) := by
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := ((0 : ℂ), aux_sym_3129))
      (f := fun j (v : ℂ × ℂ) => g j v.1 * v.2 ^ j) (Finset.range (d + 1))
      (fun j _ => by
        have hfst : AnalyticAt ℂ (fun v : ℂ × ℂ => v.1) ((0 : ℂ), aux_sym_3129) := analyticAt_fst
        exact ((hg j).comp_of_eq hfst rfl).mul (analyticAt_snd.pow j))
    convert h using 1
    funext v
    simp [G, Finset.sum_apply]
  have h_step_13826 : ∀ j, g j 0 = ev (F.coeff j) := fun j => by
    have aux_sym_6589 : ev (F.coeff j) = Germ.valueRingHom ((F.coeff j : AuxStruct4) : aux_sym_4746) := rfl
    rw [aux_sym_6589, ← aux_sym_3576 j]
    rfl
  have h_step_41509 : ∀ y, G (0, y) = p.eval y := by
    intro y
    rw [eval_eq_sum_range' (n := d + 1)
      (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_map, h_step_13826 j]
  have h_step_43943 : HasFDerivAt G (fderiv ℂ G (0, aux_sym_3129)) (0, aux_sym_3129) := h_step_16401.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => G (0, y))
      (fderiv ℂ G (0, aux_sym_3129) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) aux_sym_3129 :=
    h_step_43943.comp aux_sym_3129 (hasFDerivAt_prodMk_right (0 : ℂ) aux_sym_3129)
  have hpd : HasFDerivAt (fun y => G (0, y))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((derivative p).eval aux_sym_3129)) aux_sym_3129 := by
    have h_step_55675 : (fun y => G (0, y)) = fun y => p.eval y := funext h_step_41509
    rw [h_step_55675]
    exact (p.hasDerivAt aux_sym_3129).hasFDerivAt
  have hinv : (fderiv ℂ G (0, aux_sym_3129) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hcomp.unique hpd]
    exact complex_lem_240 aux_sym_2511
  have hc : ContDiffAt ℂ ω G (0, aux_sym_3129) := h_step_16401.contDiffAt
  have aux_sym_2030 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction aux_sym_2030 hinv
  have h_step_16479 : AnalyticAt ℂ ψ 0 := (hc.contDiffAt_implicitFunction aux_sym_2030 hinv).analyticAt
  have h_step_43690 : ψ 0 = aux_sym_3129 := hc.implicitFunction_apply_self aux_sym_2030 hinv
  have h_step_18716 : ∀ᶠ x in 𝓝 (0 : ℂ), G (x, ψ x) = G (0, aux_sym_3129) :=
    hc.eventually_apply_implicitFunction aux_sym_2030 hinv
  have h_step_7652 : G (0, aux_sym_3129) = 0 := by rw [h_step_41509]; exact aux_sym_5102
  refine ⟨mk ψ h_step_16479, h_step_43690, ?_⟩
  have key : ((fun x => G (x, ψ x) : ℂ → ℂ) : aux_sym_4746) = 0 := by
    refine Germ.coe_eq.mpr ?_
    filter_upwards [h_step_18716] with x hx
    rw [hx, h_step_7652]
  have aux_sym_4200 : ((fun x => G (x, ψ x) : ℂ → ℂ) : aux_sym_4746) =
      ∑ j ∈ Finset.range (d + 1), ((g j : ℂ → ℂ) : aux_sym_4746) * ((ψ : ℂ → ℂ) : aux_sym_4746) ^ j := by
    have h := map_sum (Germ.coeRingHom (𝓝 (0 : ℂ))) (fun j => g j * ψ ^ j) (Finset.range (d + 1))
    simp only [map_mul, map_pow] at h
    refine Eq.trans ?_ h
    show ((fun x => G (x, ψ x) : ℂ → ℂ) : aux_sym_4746) = (((∑ j ∈ Finset.range (d + 1), g j * ψ ^ j) : ℂ → ℂ) : aux_sym_4746)
    congr 1
    funext x
    simp [G, Finset.sum_apply]
  show eval (mk ψ h_step_16479) F = 0
  rw [eval_eq_sum_range]
  apply Subtype.ext
  show AuxStruct4.subtype (∑ j ∈ Finset.range (d + 1), F.coeff j * mk ψ h_step_16479 ^ j) = AuxStruct4.subtype 0
  rw [map_sum, map_zero, ← key, aux_sym_4200]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, aux_sym_3576 j]
  rfl

end aux_sym_1422.P.AuxNs3087

namespace aux_sym_1422.P

theorem aux_lem_13358 : aux_sym_918 := AuxNs3087.eq_of_poly_complex_lem_11

end aux_sym_1422.P
