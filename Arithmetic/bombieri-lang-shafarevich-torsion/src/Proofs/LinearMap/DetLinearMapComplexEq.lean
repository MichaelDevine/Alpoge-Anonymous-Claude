import Proofs.Measure.MeasurableMeasureIntegral18

noncomputable section

open Filter Topology Complex Set
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701.DetLinearMapNs

variable {n : ℕ}

theorem aux_sym_9735 (y : E n) : aux_sym_5531 n y = I • y := by first | rfl | simp [aux_sym_5531]

theorem aux_eq_lem_6470 (X : E n →L[ℝ] E n) (y : E n) : aux_sym_19 X y = (1 / 2 : ℝ) • (X y + I • X (I • y)) := by
  show (1 / 2 : ℝ) • (X y + aux_sym_5531 n (X (aux_sym_5531 n y))) = _
  rw [aux_sym_9735, aux_sym_9735]

theorem aux_sym_3983 {P : E n →L[ℝ] E n} (h : auxDef_5531 P) (a : ℂ) (y : E n) : P (a • y) = a • P y := by
  have e : ∀ z : E n, a • z = a.re • z + a.im • (I • z) := fun z => by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(z i)) * Complex.re_add_im a
  rw [e y, map_add, map_smul, map_smul, h, e (P y)]

theorem aux_lem_17549 (a : ℂ) (X Y : E n →L[ℝ] E n) (y : E n) : aux_sym_19 (a • X + Y) y = a • aux_sym_19 X y + aux_sym_19 Y y := by
  rw [aux_eq_lem_6470, aux_eq_lem_6470, aux_eq_lem_6470]
  ext i
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  ring

theorem aux_lem_7641 {P Q M M₁ M₂ X₁ X₂ : E n →L[ℝ] E n} (hQ : auxDef_5531 Q) (id : Q ∘L P = .id ℝ _) {a : ℂ}
    (h : aux_sym_19 (a • X₁ + X₂) = aux_sym_19 (P ∘L M ∘L Q)) (h₁ : aux_sym_19 X₁ = aux_sym_19 (P ∘L M₁ ∘L Q)) (h₂ : aux_sym_19 X₂ = aux_sym_19 (P ∘L M₂ ∘L Q)) :
    aux_sym_19 M = a • aux_sym_19 M₁ + aux_sym_19 M₂ := by
  have i : ∀ y, Q (P y) = y := fun y => DFunLike.congr_fun id y
  have q : ∀ y, Q (I • y) = I • Q y := hQ
  have k : ∀ {X M : E n →L[ℝ] E n}, aux_sym_19 X = aux_sym_19 (P ∘L M ∘L Q) → ∀ y, aux_sym_19 M y = Q (aux_sym_19 X (P y)) := fun h y => by
    rw [h, aux_eq_lem_6470, aux_eq_lem_6470]
    simp only [ContinuousLinearMap.comp_apply, map_smul, map_add, q, i]
  ext1 y
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, k h, k h₁, k h₂, ← aux_sym_3983 hQ, ← map_add, aux_lem_17549]

theorem eq_of_det_lem_63 {A X Y : E n →L[ℝ] E n} (hA : A.det ≠ 0) (h : X ∘L A = Y ∘L A) : X = Y := by
  ext1 y
  obtain ⟨z, rfl⟩ := (A.toContinuousLinearEquivOfDetNeZero hA).surjective y
  exact DFunLike.congr_fun h z

theorem aux_decl_130 (e : OpenPartialHomeomorph (E n) (E n)) {f u : E n → E n} {U : Set (E n)} (hU : IsOpen U) (eq : EqOn e f U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ y ∈ U, (fderiv ℝ f y).det ≠ 0) (hu : ContDiffOn ℝ ∞ u U) {y₀ : E n} (h0 : y₀ ∈ U) (hs : y₀ ∈ e.source) :
    ∀ᶠ y in 𝓝 (e y₀), e.symm y ∈ U ∧ f (e.symm y) = y ∧ ContDiffAt ℝ ∞ (u ∘ e.symm) y ∧
      ∀ X, X ∘L fderiv ℝ f (e.symm y) = fderiv ℝ u (e.symm y) → fderiv ℝ (u ∘ e.symm) y = X := by
  filter_upwards [e.open_target.mem_nhds (e.map_source hs), (e.tendsto_symm hs).eventually (hU.mem_nhds h0)] with y ht m
  have aux_sym_10014 := hU.mem_nhds m
  have ev : e =ᶠ[𝓝 (e.symm y)] f := eventually_of_mem aux_sym_10014 eq
  have cf := hf.contDiffAt aux_sym_10014
  have aux_sym_1945 := hu.contDiffAt aux_sym_10014
  obtain ⟨A, hA⟩ : ∃ A : E n ≃L[ℝ] E n, (A : E n →L[ℝ] E n) = fderiv ℝ f (e.symm y) :=
    ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hd _ m)⟩
  have d : HasFDerivAt e (A : E n →L[ℝ] E n) (e.symm y) := by
    rw [hA]
    exact (cf.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq ev
  refine ⟨m, (eq m).symm.trans (e.right_inv ht), aux_sym_1945.comp y (e.contDiffAt_symm ht d (cf.congr_of_eventuallyEq ev)), fun X hX => ?_⟩
  rw [((aux_sym_1945.differentiableAt (by simp)).hasFDerivAt.comp y (e.hasFDerivAt_symm ht d)).fderiv, ← hX, ← hA]
  ext1 z
  simp

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {D : Set (E n × B)} {φ : E n × B → E n}

theorem aux_sym_10587 (hD : IsOpen D) (t : B) : IsOpen {y | (y, t) ∈ D} := hD.preimage (Continuous.prodMk_left t)

theorem aux_mem_lem_1401 (aux_sym_10448 : ContDiffOn ℝ ∞ φ D) (t : B) : ContDiffOn ℝ ∞ (fun y => φ (y, t)) {y | (y, t) ∈ D} :=
  aux_sym_10448.comp (contDiff_prodMk_left t).contDiffOn fun _ h => h

theorem deriv_mem_lem (hD : IsOpen D) (aux_sym_10448 : ContDiffOn ℝ ∞ φ D) (t v : B) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ (y, t) (0, v)) {y | (y, t) ∈ D} :=
  ((aux_sym_10448.fderiv_of_isOpen hD (m := ∞) (by simp)).comp (contDiff_prodMk_left t).contDiffOn fun _ h => h).clm_apply contDiffOn_const

theorem deriv_of_complex_lem_11 (hD : IsOpen D) (aux_sym_10448 : ContDiffOn ℝ ∞ φ D) (ho : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) {t : B} {y : E n} (hy : (y, t) ∈ D)
    (a : ℂ) (v w : B) : fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, a • v + w)) y =
      a • fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, v)) y + fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, w)) y := by
  have aux_sym_10014 := (aux_sym_10587 hD t).mem_nhds hy
  have d := fun v => (((deriv_mem_lem hD aux_sym_10448 t v).contDiffAt aux_sym_10014).differentiableAt (by simp)).hasFDerivAt
  refine ((((d v).const_smul a).add (d w)).congr_of_eventuallyEq (eventually_of_mem aux_sym_10014 fun z hz => ?_)).fderiv
  have h1 := ((aux_sym_10448.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right z t)
  have e := h1.unique ((ho _ hz).hasFDerivAt.restrictScalars ℝ)
  have k : ∀ v, fderiv ℝ φ (z, t) (0, v) = fderiv ℂ (fun s => φ (z, s)) t v := fun v => DFunLike.congr_fun e v
  show fderiv ℝ φ (z, t) (0, a • v + w) = a • fderiv ℝ φ (z, t) (0, v) + fderiv ℝ φ (z, t) (0, w)
  rw [k, k, k, map_add, map_smul]

theorem aux_decl_34 {Z₀ Z : AuxNs6851 n} (Ψ : Z₀.M ≃ₜ Z.M) (c : AuxStruct121 n Z.M) (x : Z₀.M) : x ∈ (aux_decl_16 Ψ c).source ↔ Ψ x ∈ c.source := by
  simp [aux_decl_16]

variable {O : Set B} {Z : B → AuxNs6851 n} {Z₀ : AuxNs6851 n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
  {𝓢 : Set (∀ t, (Z t).M → ℂ)} {c₀ : AuxStruct121 n Z₀.M} {c : ∀ t : O, AuxStruct121 n (Z t).M} (L : AuxNs245 O Z Z₀ Φ μ 𝓢 D c₀ c φ)
  (t : O) {x : Z₀.M} (hx : x ∈ c₀.source) (hD : (c₀ x, t.1) ∈ D)
include L hx hD

theorem aux_sym_7325 : Φ t x ∈ (c t).source ∧ c t (Φ t x) = φ (c₀ x, t) := by
  have := L.eq t _ hD
  rwa [c₀.left_inv hx] at this

theorem aux_decl_159 (v : B) : ∃ W, aux_sym_57 (μ t v) (c t) W (Φ t x) := by
  obtain ⟨p1, p2⟩ := aux_sym_7325 L t hx hD
  have h := aux_decl_130 (c₀.symm.trans (aux_decl_16 (Φ t) (c t))) (aux_sym_10587 L.isOpen t.1) (fun y hy => (L.eq t y hy).2) (aux_mem_lem_1401 L.smooth t.1)
    (fun y hy => (L.det _ hy).ne') (deriv_mem_lem L.isOpen L.smooth t.1 v) hD (by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨c₀.map_source hx, (aux_decl_34 _ _ _).2 (L.eq t _ hD).1⟩)
  rw [show (c₀.symm.trans (aux_decl_16 (Φ t) (c t))) (c₀ x) = c t (Φ t x) from (L.eq t _ hD).2.trans p2.symm] at h
  refine ⟨_, L.aux_sym_5811 t, p1, h.mono fun y hy => ⟨hy.2.2.1, ?_⟩⟩
  obtain ⟨X, x1, aux_sym_9368⟩ := L.aux_sym_2737 t _ v hy.1
  rw [hy.2.2.2 X aux_sym_9368, x1]
  exact congrArg (fun z => aux_sym_19 (auxDef_3530 (μ t v) (c t) z)) hy.2.1.symm

theorem aux_sym_378 (hQ : auxDef_5531 (toP (c t) (c t (Φ t x)))) (id : toP (c t) (c t (Φ t x)) ∘L auxDef_3953 (c t) (c t (Φ t x)) = .id ℝ _) (a : ℂ) (v w : B) :
    aux_sym_19 (μ t (a • v + w) (Φ t x)) = a • aux_sym_19 (μ t v (Φ t x)) + aux_sym_19 (μ t w (Φ t x)) := by
  obtain ⟨p1, p2⟩ := aux_sym_7325 L t hx hD
  choose X x1 aux_sym_9368 using fun v => L.aux_sym_2737 t _ v hD
  have k : ∀ v, aux_sym_19 (X v) = aux_sym_19 (auxDef_3953 (c t) (c t (Φ t x)) ∘L μ t v (Φ t x) ∘L toP (c t) (c t (Φ t x))) := fun v => by
    rw [x1, ← p2, auxDef_3530, (c t).left_inv p1]
  have e : X (a • v + w) = a • X v + X w := eq_of_det_lem_63 (L.det _ hD).ne' (by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, aux_sym_9368, aux_sym_9368, aux_sym_9368]
    exact deriv_of_complex_lem_11 L.isOpen L.smooth L.holo hD a v w)
  exact aux_lem_7641 hQ id (e ▸ k _) (k v) (k w)

theorem aux_sym_3635 {c' : AuxStruct121 n (Z t).M} (h1 : ContDiffAt ℝ ∞ (c' ∘ (c t).symm) (c t (Φ t x))) (h2 : 0 < (aux_sym_79 (c t) c' (c t (Φ t x))).det) :
    ContDiffAt ℝ ∞ (aux_decl_16 (Φ t) c' ∘ c₀.symm) (c₀ x) ∧ 0 < (aux_sym_79 c₀ (aux_decl_16 (Φ t) c') (c₀ x)).det := by
  rw [(aux_sym_7325 L t hx hD).2] at h1 h2
  have aux_sym_10014 := (aux_sym_10587 L.isOpen t.1).mem_nhds hD
  have cf := (aux_mem_lem_1401 L.smooth t.1).contDiffAt aux_sym_10014
  have ev : aux_decl_16 (Φ t) c' ∘ c₀.symm =ᶠ[𝓝 (c₀ x)] (c' ∘ (c t).symm) ∘ fun y => φ (y, t) := eventually_of_mem aux_sym_10014 fun y hy => by
    show c' (Φ t (c₀.symm y)) = c' ((c t).symm (φ (y, t)))
    rw [← (L.eq t y hy).2, (c t).left_inv (L.eq t y hy).1]
  refine ⟨(ContDiffAt.comp (f := fun y => φ (y, t.1)) (c₀ x) h1 cf).congr_of_eventuallyEq ev, ?_⟩
  rw [aux_sym_79, ev.fderiv_eq, fderiv_comp (f := fun y => φ (y, t.1)) (c₀ x) (h1.differentiableAt (by simp)) (cf.differentiableAt (by simp))]
  exact (mul_pos h2 (L.det _ hD)).trans_eq (LinearMap.det_comp _ _).symm

end aux_sym_7646.aux_sym_8701.DetLinearMapNs
