import Proofs.Measure.MeasurableMeasureIntegral13
import Proofs.Measure.MeasureMvpolyMatrixEq10
import Proofs.MvPolynomial.MvpolyMatrixLinearMap7
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace AuxNs1971
theorem aux_decl_213 {Ψ h_step_17131 : ℂ → ℝ} {t₀ : ℂ} {κ : ℝ} (h : complexAnalyticEventuallyDef_2 Ψ t₀ κ) (e : ∀ᶠ t in 𝓝 t₀, Ψ t = h_step_17131 t) : complexAnalyticEventuallyDef_2 h_step_17131 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  exact ⟨g, C, a, b.trans e.self_of_nhds, (c.and e).mono fun _ h => h.1.trans_eq h.2⟩
theorem aux_sym_1573 {k m : ℕ} (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] complexDef_525) (u : Fin m → EuclideanSpace ℂ (Fin k)) :
    matrixDetComplexDef_69 (fun a => ι (u a)) = matrixDetComplexDef_69 u :=
  congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M.det.re) (Matrix.ext fun _ _ => ι.inner_map_map _ _)
end AuxNs1971

open AuxNs2739 AuxNs1971 in
theorem aux_lem_24968 : AuxStruct109 → auxDef_5036 fun _ J _ _ _ D => aux_sym_995.aux_decl_348 J D.ϑ ∧ aux_sym_995.first J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy j m v z pos w => ?_, fun p U G G' P hc y hy n0 w => ?_⟩
  all_goals
    obtain ⟨k, O, θ, x, aux_sym_10865, hi, h⟩ := o.AuxNs2366 σ J J' D hD p U G G' P hc y hy
    obtain ⟨-, -, ι, hι⟩ := h y aux_sym_10865
  · have e0 : y + (0 : ℂ) • w = y := by simp
    simp only [hι, aux_sym_1573] at pos
    refine aux_decl_213 (o.aux_sym_2246 _ _ k O θ _ (o.C1 _ _ k O θ _ hi).1 m (fun t => y + t • w) 0
      (fun a t => (List.ofFn fun i => θ t (v a i)).prod *ᵥ x t) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (by simpa only [e0] using aux_sym_10865) (fun a => ⟨AuxNs2739.gen θ x _ j (v a), fun v₀ => ?_⟩) (by simpa only [e0] using pos))
      ((AuxNs3741.aux_sym_3679 hi.isOpen aux_sym_10865 w).mono fun t ht => ?_)
    · have q := z a v₀
      rw [hι, aux_decl_289] at q
      simp only [e0]
      exact congrArg WithLp.ofLp (ι.injective (q.trans (map_zero ι).symm))
    · obtain ⟨-, -, ι, hι⟩ := h _ ht
      simp only [hι, aux_sym_1573]
  · have x0 : x y ≠ 0 := fun e => n0 (by
      rw [hι, aux_sym_256, e]
      exact map_zero ι)
    have s := o.aux_sym_9033 _ _ k O θ _ hi y aux_sym_10865 x rfl x0 w
    rw [hι, hι, aux_decl_289, aux_sym_256, aux_sym_256, LinearIsometry.norm_map, LinearIsometry.norm_map, ← aux_sym_8639, ← aux_sym_8639]
    refine aux_decl_213 s ((AuxNs3741.aux_sym_3679 hi.isOpen aux_sym_10865 w).mono fun t ht => ?_)
    obtain ⟨-, -, ι, hι⟩ := h _ ht
    simp only [hι, aux_sym_256, LinearIsometry.norm_map, aux_sym_8639]

end aux_sym_7646.aux_sym_8701
