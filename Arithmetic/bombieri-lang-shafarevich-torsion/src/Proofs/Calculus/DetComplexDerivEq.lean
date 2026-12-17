import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.Polynomial.PolyComplexEventuallyEq

set_option autoImplicit false

open Filter Topology Set

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_4170
variable {n a : ℕ} {Z : AuxNs6851 n} {Γ : Z.M → ℂ}

theorem nz (hP : detComplexEventuallyDef_2) (h : auxDef_2363 a Z Γ) {c : AuxStruct121 n Z.M} (hc : complexDerivDef_28 c) {x : Z.M} (hx : x ∈ c.source) :
    (aux_sym_211 (toP c (c x))).det ≠ 0 := fun h0 =>
  ((hP n a Z Γ h).1 c x hc hx).2.1 (by rw [aux_sym_4476, h0, zero_pow h.1.ne', zero_mul])

theorem aux_decl_367 (hP : detComplexEventuallyDef_2) (h : auxDef_2363 a Z Γ) {c : AuxStruct121 n Z.M} (hc : complexDerivDef_28 c) {x : Z.M} (hx : x ∈ c.source) {ζ : ℂ}
    (hζ : ζ ^ a = Γ x) : ∃ (V : Set Z.M) (s : Z.M → ℂ), IsOpen V ∧ x ∈ V ∧ s x = ζ ∧ (∀ x', s x' ^ a = Γ x') ∧
      (∀ x' ∈ V, ContinuousAt (fun x'' => (aux_sym_211 (toP (chartAt (E n) x') (chartAt (E n) x' x''))).det * s x'') x') ∧
      complexEventuallyNhdsDef_25 (detComplexDef_3 s c) (c x) := by
  classical
  have L := (hP n a Z Γ h).1
  obtain ⟨r, aux_sym_6612, aux_sym_2058, aux_sym_5381⟩ := (L c x hc hx).2.2.2 ((aux_sym_211 (toP c (c x))).det * ζ)
    (by rw [mul_pow, hζ, aux_sym_4476, c.left_inv hx])
  have rh' : ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ r z := aux_sym_2058
  have hsrc : ∀ᶠ x' in 𝓝 x, x' ∈ c.source := c.open_source.mem_nhds hx
  have aux_sym_398 : ∀ᶠ x' in 𝓝 x, x' ∈ c.source ∧ DifferentiableAt ℂ r (c x') ∧ r (c x') ^ a = aux_sym_4476 a Γ c (c x') :=
    hsrc.and ((c.continuousAt hx).eventually (rh'.and aux_sym_5381))
  obtain ⟨V, hV, hVo, hVx⟩ := eventually_nhds_iff.1 aux_sym_398
  choose ρ hρ using fun x' => IsAlgClosed.exists_pow_nat_eq (Γ x') h.1
  obtain ⟨s, hs1, aux_sym_4074⟩ : ∃ s : Z.M → ℂ, (∀ x' ∈ V, s x' = r (c x') / (aux_sym_211 (toP c (c x'))).det) ∧
      ∀ x', x' ∉ V → s x' = ρ x' :=
    ⟨fun x' => if x' ∈ V then r (c x') / (aux_sym_211 (toP c (c x'))).det else ρ x', fun x' h' => if_pos h',
      fun x' h' => if_neg h'⟩
  have hs : ∀ x' ∈ V, (aux_sym_211 (toP c (c x'))).det * s x' = r (c x') := fun x' h' => by
    rw [hs1 x' h', mul_comm]; exact div_mul_cancel₀ _ (nz hP h hc (hV x' h').1)
  refine ⟨V, s, hVo, hVx, mul_left_cancel₀ (nz hP h hc hx) ((hs x hVx).trans aux_sym_6612), fun x' => ?_, fun x' h' => ?_, ?_⟩
  · by_cases h' : x' ∈ V
    · refine mul_left_cancel₀ (pow_ne_zero a (nz hP h hc (hV x' h').1)) ?_
      rw [← mul_pow, hs x' h', (hV x' h').2.2, aux_sym_4476, c.left_inv (hV x' h').1]
    · rw [aux_sym_4074 x' h', hρ]
  · obtain ⟨c', hc', hx', e⟩ : ∃ c' : AuxStruct121 n Z.M, complexDerivDef_28 c' ∧ x' ∈ c'.source ∧ chartAt (E n) x' = c' :=
      ⟨_, Z.aux_sym_5811 x', mem_chart_source _ x', rfl⟩
    rw [e]
    have h0 : ∀ᶠ z in 𝓝 (c' x'), DifferentiableAt ℂ (fun y => (aux_sym_211 (aux_sym_79 c' c y)).det) z :=
      ((L c' x' hc' hx').2.2.1 c hc (hV x' h').1).2
    have h1 : ContinuousAt (fun x'' => r (c x'')) x' :=
      ContinuousAt.comp (g := r) (hV x' h').2.1.continuousAt (c.continuousAt (hV x' h').1)
    have h2 : ContinuousAt (fun x'' => (aux_sym_211 (aux_sym_79 c' c (c' x''))).det) x' :=
      ContinuousAt.comp (g := fun y => (aux_sym_211 (aux_sym_79 c' c y)).det) h0.self_of_nhds.continuousAt (c'.continuousAt hx')
    have h3 : ContinuousAt (fun x'' => r (c x'') * (aux_sym_211 (aux_sym_79 c' c (c' x''))).det) x' := h1.mul h2
    refine h3.congr ?_
    filter_upwards [hVo.mem_nhds h', c'.open_source.mem_nhds hx'] with x'' h4 h5
    rw [((L c' x'' hc' h5).2.2.1 c hc (hV x'' h4).1).1, ← hs x'' h4]; ring
  · have h1 : ∀ᶠ z in 𝓝 (c x), detComplexDef_3 s c z = r z := by
      have h0 : V ∈ 𝓝 (c.symm (c x)) := by rw [c.left_inv hx]; exact hVo.mem_nhds hVx
      have h2 : ∀ᶠ z in 𝓝 (c x), c.symm z ∈ V := (c.continuousAt_symm (c.map_source hx)).preimage_mem_nhds h0
      filter_upwards [h2, c.open_target.mem_nhds (c.map_source hx)] with z h3 h4
      have h5 := hs _ h3
      rw [c.right_inv h4] at h5
      exact h5
    show ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ (detComplexDef_3 s c) z
    filter_upwards [rh', h1.eventually_nhds] with z h2 h3
    exact h2.congr_of_eventuallyEq h3

theorem aux_decl_447 {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (E n) Y] (π : Y → Z.M)
    (Ω : Y → ℂ) (e : Y → OpenPartialHomeomorph Y Z.M) (e1 : ∀ y, ⇑(e y) = π) (e2 : ∀ y, y ∈ (e y).source)
    (aux_sym_7858 : ∀ y x, π ((e y).symm x) = x)
    (aux_sym_755 : ∀ y, complexEventuallyNhdsDef_25 (detComplexDef_3 (Ω ∘ (e y).symm) (chartAt (E n) (π y))) (chartAt (E n) (π y) (π y)))
    (hch : ∀ y : Y, chartAt (E n) y = (e y).trans (chartAt (E n) (π y))) (h : auxDef_2363 a Z Γ)
    (aux_sym_5406 : ∀ y, Ω y ^ a = Γ (π y)) (hbij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ) :
    ∃ (Y : AuxNs6851 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), AuxNs151 a Z Γ Y π Ω := by
  have hap : ∀ y (c : AuxStruct121 n Z.M) y', (e y).trans c y' = c (π y') := fun y c y' => by
    show c (e y y') = c (π y')
    rw [e1]
  have hsrc : ∀ y (c : AuxStruct121 n Z.M) y', y' ∈ ((e y).trans c).source ↔ y' ∈ (e y).source ∧ π y' ∈ c.source :=
    fun y c y' => by rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
  have hsy : ∀ y (c : AuxStruct121 n Z.M) z, π (((e y).trans c).symm z) = c.symm z := fun y c z => aux_sym_7858 y (c.symm z)
  have hcomp : ∀ y y' (c c' : AuxStruct121 n Z.M), ⇑((e y').trans c') ∘ ⇑((e y).trans c).symm = ⇑c' ∘ ⇑c.symm :=
    fun y y' c c' => funext fun z => by rw [Function.comp_apply, hap, hsy, Function.comp_apply]
  have h_step_52710 : ∀ y (c : AuxStruct121 n Z.M) z, toP ((e y).trans c : AuxStruct121 n Y) z = toP c z := fun y c z => by
    unfold toP aux_sym_79
    rw [hch, hcomp, hsy]
  have h_step_52819 : ∀ y (c : AuxStruct121 n Z.M), complexDerivDef_28 c → complexDerivDef_28 ((e y).trans c : AuxStruct121 n Y) := fun y c hc aux_sym_3129 y' hy' => by
    rw [hch] at hy' ⊢
    rw [hcomp, hcomp, hap, hap]
    exact hc (π aux_sym_3129) (π y') ⟨((hsrc _ _ _).1 hy'.1).2, ((hsrc _ _ _).1 hy'.2).2⟩
  have aux_sym_5811 : ∀ y : Y, complexDerivDef_28 (chartAt (E n) y) := fun y => by rw [hch]; exact h_step_52819 y _ (Z.aux_sym_5811 (π y))
  have aux_sym_3103 : ∀ y : Y, ∃ (c : AuxStruct121 n Y) (θ : E n → Fin n → ℂ), complexDerivDef_28 c ∧ y ∈ c.source ∧
      complexEventuallyNhdsDef_26 (auxDef_9352 (fun y => Z.g (π y)) c) θ (c y) := fun y => by
    obtain ⟨c, θ, h1, h2, h3⟩ := Z.aux_sym_3103 (π y)
    refine ⟨(e y).trans c, θ, h_step_52819 y c h1, (hsrc _ _ _).2 ⟨e2 y, h2⟩, ?_⟩
    have h4 : auxDef_9352 (fun y => Z.g (π y)) ((e y).trans c : AuxStruct121 n Y) = auxDef_9352 Z.g c := funext fun z => by
      unfold auxDef_9352
      rw [h_step_52710]
      exact congrArg (fun x => pull (toP c z) (Z.g x)) (hsy y c z)
    rw [h4, hap]; exact h3
  have top : AuxNs103 (n := n) Ω := fun y => by
    refine ⟨(e y).trans (chartAt (E n) (π y)), h_step_52819 y _ (Z.aux_sym_5811 (π y)), (hsrc _ _ _).2 ⟨e2 y, mem_chart_source _ _⟩, ?_⟩
    have h4 : detComplexDef_3 Ω ((e y).trans (chartAt (E n) (π y)) : AuxStruct121 n Y) =
        detComplexDef_3 (Ω ∘ (e y).symm) (chartAt (E n) (π y)) := funext fun z => by
      unfold detComplexDef_3
      rw [h_step_52710]
      rfl
    rw [h4, hap]; exact aux_sym_755 y
  have up : ∀ y y' : Y, y' ∈ (chartAt (E n) y).source →
      π y' ∈ (chartAt (E n) (π y)).source ∧ chartAt (E n) y y' = chartAt (E n) (π y) (π y') := fun y y' hy' => by
    rw [hch] at hy' ⊢
    exact ⟨((hsrc _ _ _).1 hy').2, hap _ _ _⟩
  exact ⟨{ M := Y, aux_sym_5811 := aux_sym_5811, g := fun y => Z.g (π y), pos := fun y => Z.pos _, aux_sym_3103 := aux_sym_3103 }, π, Ω,
    ⟨h, up, fun _ => rfl, top, aux_sym_5406, hbij⟩⟩

end aux_sym_4170

theorem aux_lem_2626 : AuxStruct12 → detComplexEventuallyDef_2 → auxDef_868 := by
  intro _ hP n a Z Γ h
  obtain ⟨Y, t, π, Ω, h2, hc, aux_sym_5406, hbij, he⟩ := aux_sym_4170.aux_decl_388 h.1 Γ (fun x => (h.2 x).1)
    (fun x x' => (aux_sym_211 (toP (chartAt (E n) x) (chartAt (E n) x x'))).det)
    (fun x => Eventually.mono (chart_source_mem_nhds (E n) x) fun x' hx' => aux_sym_4170.nz hP h (Z.aux_sym_5811 x) hx')
    (fun x s => complexEventuallyNhdsDef_25 (detComplexDef_3 s (chartAt (E n) x)) (chartAt (E n) x x))
    (fun x ζ hζ => aux_sym_4170.aux_decl_367 hP h (Z.aux_sym_5811 x) (mem_chart_source _ x) hζ)
  choose e e1 e2 aux_sym_7858 aux_sym_755 using he
  letI ch : ChartedSpace (E n) Y :=
    { atlas := range fun y => (e y).trans (chartAt (E n) (π y))
      chartAt := fun y => (e y).trans (chartAt (E n) (π y))
      mem_chart_source := fun y => by
        rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
        exact ⟨e2 y, mem_chart_source _ _⟩
      chart_mem_atlas := fun y => mem_range_self y }
  exact aux_sym_4170.aux_decl_447 π Ω e e1 e2 aux_sym_7858 aux_sym_755 (fun _ => rfl) h aux_sym_5406 hbij

end aux_sym_7646.aux_sym_8701
