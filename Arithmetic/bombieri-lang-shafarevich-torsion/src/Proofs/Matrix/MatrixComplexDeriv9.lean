import Proofs.Matrix.MatrixDetComplexEq6
import Proofs.Matrix.MatrixDetComplex16
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_9690
variable {n : ℕ}

theorem aux_sym_1035 (A : E n →L[ℝ] E n) {g : aux_sym_5046 n} (h : g.PosSemidef) : (pull A g).PosSemidef := by
  have e : (aux_sym_211 A)ᵀ = ((aux_sym_211 A).map (starRingEnd ℂ))ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [pull, e]
  exact h.conjTranspose_mul_mul_same _

theorem aux_lem_19831 {g g' : aux_sym_5046 n} (h : g.PosSemidef) (h' : g'.PosDef) {ε : ℝ} (hε : 0 < ε) : (g + (ε : ℂ) • g').PosDef :=
  Matrix.PosDef.posSemidef_add h (h'.smul (by exact_mod_cast hε))

theorem aux_sym_378 {φ ψ : E n → ℂ} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (a : ℂ) (k : Fin n) :
    aux_decl_11 k (fun z => φ z + a * ψ z) y = aux_decl_11 k φ y + a * aux_decl_11 k ψ y ∧
      aux_sym_874 k (fun z => φ z + a * ψ z) y = aux_sym_874 k φ y + a * aux_sym_874 k ψ y := by
  have e : fderiv ℝ (fun z => φ z + a * ψ z) y = fderiv ℝ φ y + a • fderiv ℝ ψ y :=
    (hφ.hasFDerivAt.add (hψ.hasFDerivAt.const_mul a)).fderiv
  simp only [aux_decl_11, aux_sym_874, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  constructor <;> ring

theorem of_complex_lem_824 {g g' : E n → aux_sym_5046 n} {θ θ' : E n → Fin n → ℂ} {y : E n} (p : complexEventuallyNhdsDef_26 g θ y) (p' : complexEventuallyNhdsDef_26 g' θ' y) (a : ℂ) :
    complexEventuallyNhdsDef_26 (fun z => g z + a • g' z) (fun z => θ z + a • θ' z) y := by
  filter_upwards [p, p'] with z q q'
  have d := fun j k => aux_sym_378 (((contDiffAt_pi.1 q.1) j).differentiableAt (by simp))
    (((contDiffAt_pi.1 q'.1) j).differentiableAt (by simp)) a k
  refine ⟨q.1.add (q'.1.const_smul a), fun j k => ⟨(d j k).1.trans ?_, (d j k).2.trans (Eq.trans ?_ (d k j).2.symm)⟩⟩
  · rw [(q.2 j k).1, (q'.2 j k).1]
    rfl
  · rw [(q.2 j k).2, (q'.2 j k).2]

theorem aux_lem_21170 {g g' : E n → aux_sym_5046 n} {θ : E n → Fin n → ℂ} {y : E n} (p : complexEventuallyNhdsDef_26 g θ y) (e : g =ᶠ[𝓝 y] g') :
    complexEventuallyNhdsDef_26 g' θ y := by
  filter_upwards [p, e] with z q h
  rw [← h]
  exact q

theorem continuous_of_complex_lem_9 (L : AuxStruct51) {g : E n → aux_sym_5046 n} {θ : E n → Fin n → ℂ} {y : E n} (p : complexEventuallyNhdsDef_26 g θ y) : ContinuousAt g y := by
  obtain ⟨m, ⟨G⟩⟩ := L.aux_sym_10825 n
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 g θ y p).self_of_nhds.1 j k).continuousAt

variable {Z X : AuxNs6851 n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c : AuxStruct121 n Z.M} {c' : AuxStruct121 n X.M} {z : Z.M}

theorem rep (C : AuxStruct12) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) :
    pull (fderiv ℝ (aux_decl_367 ψ c c') (c z)) (auxDef_9352 X.g c' (aux_decl_367 ψ c c' (c z))) =
      auxDef_9352 (fun z => pull (aux_decl_361 ψ z) (X.g (ψ z))) c (c z) := by
  rw [AuxNs459.aux_decl_951 h.2.2.1, auxDef_9352, auxDef_9352, c.left_inv h.2.2.1, c'.left_inv h.2.2.2,
    ← (((C.aux_sym_4746 n).1 _ (AuxNs459.aux_lem_14517 C h.2.1 h.2.2.2)).2.2.2.2.2 _).1, ← (((C.aux_sym_4746 n).1 _ (AuxNs459.aux_lem_9258 C hψ z)).2.2.2.2.2 _).1,
    AuxNs459.aux_sym_110 C hψ h]

theorem aux_sym_3103 (C : AuxStruct12) (P : complexDerivDef_38) (hψ : aux_decl_277 ψ F) (hc : complexDerivDef_28 c) (hz : z ∈ c.source) :
    ∃ θ, complexEventuallyNhdsDef_26 (auxDef_9352 (fun z => pull (aux_decl_361 ψ z) (X.g (ψ z))) c) θ (c z) := by
  obtain ⟨c', θ, h1, h2, h3⟩ := X.aux_sym_3103 (ψ z)
  have h : Pair ψ c c' z := ⟨hc, h1, hz, h2⟩
  rw [← AuxNs459.aux_decl_951 (c := c) hz] at h3
  exact ⟨_, aux_lem_21170 (P n _ θ _ _ (AuxNs459.aux_sym_5811 C hψ h) h3) (AuxNs459.nhds_of_eventually_lem hz ((AuxNs459.aux_decl_609 hψ.1 h).mono fun _ q => rep C hψ q))⟩

end aux_sym_9690

theorem aux_lem_2569 : AuxStruct12 → detComplexDerivDef_9 → complexDerivDef_38 → detComplexContinuousDef_3 → detComplexContinuousDef := fun C _ P D n Z X ψ F hψ => by
  refine ⟨fun ε hε => ⟨fun z => aux_sym_9690.aux_lem_19831 (aux_sym_9690.aux_sym_1035 _ (X.pos _).posSemidef) (Z.pos z) hε, fun z => ?_⟩,
    D n Z (fun z => pull (aux_decl_361 ψ z) (X.g (ψ z))) fun z => ?_⟩
  · obtain ⟨c, θ, h1, h2, h3⟩ := Z.aux_sym_3103 z
    obtain ⟨θ', h4⟩ := aux_sym_9690.aux_sym_3103 C P hψ h1 h2
    exact ⟨c, _, h1, h2, aux_sym_9690.aux_lem_21170 (aux_sym_9690.of_complex_lem_824 h4 h3 ε) (Eventually.of_forall fun y => (AuxNs4502.aux_lem_10383 _ _ _ c y).symm)⟩
  · obtain ⟨θ, h⟩ := aux_sym_9690.aux_sym_3103 C P hψ (Z.aux_sym_5811 z) (mem_chart_source _ z)
    exact ⟨_, Z.aux_sym_5811 z, mem_chart_source _ z, aux_sym_9690.continuous_of_complex_lem_9 C.toAuxStruct51 h⟩

end aux_sym_7646.aux_sym_8701
