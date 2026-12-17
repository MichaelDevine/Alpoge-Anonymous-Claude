import Proofs.Measure.MeasureIntegralMatrix11
import Proofs.Calculus.ComplexDerivNhds
import Proofs.Matrix.MatrixDetComplexEq22
import Proofs.LinearMap.DetLinearMapComplex

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701
namespace AuxNs459
variable {n : ℕ} {Z X : AuxNs6851 n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c d : AuxStruct121 n Z.M} {c' d' : AuxStruct121 n X.M} {z : Z.M}

theorem hat {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} {y : E n} (h : complexEventuallyNhdsDef_25 f y) :
    DifferentiableAt ℂ f y := Eventually.self_of_nhds (p := fun t => DifferentiableAt ℂ f t) h

theorem of_complex_deriv_lem_17 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} (hc : z ∈ c.source)
    (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ f (c x)) : complexEventuallyNhdsDef_25 f (c z) :=
  (c.eventually_nhds (fun y => DifferentiableAt ℂ f y) hc).2 h

theorem nhds_of_eventually_lem {W : Type} {f g : E n → W} (hc : z ∈ c.source) (h : ∀ᶠ x in 𝓝 z, f (c x) = g (c x)) : f =ᶠ[𝓝 (c z)] g :=
  (c.eventually_nhds (fun y => f y = g y) hc).2 h

theorem aux_decl_951 (h : z ∈ c.source) : aux_decl_367 ψ c c' (c z) = c' (ψ z) := congrArg (fun x => c' (ψ x)) (c.left_inv h)

theorem aux_decl_609 (hψ : Continuous ψ) (h : Pair ψ c c' z) : ∀ᶠ x in 𝓝 z, Pair ψ c c' x := by
  filter_upwards [c.open_source.mem_nhds h.2.2.1,
    hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds h.2.2.2)] with x h1 h2
  exact ⟨h.1, h.2.1, h1, h2⟩

theorem aux_sym_6106 (ψ : Z.M → X.M) (z : Z.M) : Pair ψ (chartAt (E n) z) (chartAt (E n) (ψ z)) z :=
  ⟨Z.aux_sym_5811 z, X.aux_sym_5811 _, mem_chart_source _ _, mem_chart_source _ _⟩

theorem aux_sym_1756 (hc : z ∈ c.source) (hd : z ∈ d.source) : aux_decl_367 ψ c c' =ᶠ[𝓝 (c z)] aux_decl_367 ψ d c' ∘ (d ∘ c.symm) := by
  refine nhds_of_eventually_lem hc ?_
  filter_upwards [c.open_source.mem_nhds hc, d.open_source.mem_nhds hd] with x h1 h2
  show c' (ψ (c.symm (c x))) = c' (ψ (d.symm (d (c.symm (c x)))))
  rw [c.left_inv h1, d.left_inv h2]

theorem aux_sym_9892 (hψ : Continuous ψ) (hc : z ∈ c.source) (hd : ψ z ∈ c'.source) :
    aux_decl_367 ψ c d' =ᶠ[𝓝 (c z)] (d' ∘ c'.symm) ∘ aux_decl_367 ψ c c' := by
  refine nhds_of_eventually_lem hc ?_
  filter_upwards [c.open_source.mem_nhds hc, hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hd)] with x h1 h2
  have h3 : ψ x ∈ c'.source := h2
  show d' (ψ (c.symm (c x))) = d' (c'.symm (c' (ψ (c.symm (c x)))))
  rw [c.left_inv h1, c'.left_inv h3]

theorem aux_lem_14517 (C : AuxStruct12) (hc : complexDerivDef_28 c) (h : z ∈ c.source) : auxDef_5531 (toP c (c z)) :=
  (((C.D1 n Z).1 c hc).2 _ (c.map_source h)).1

theorem aux_sym_7737 (C : AuxStruct12) (hc : complexDerivDef_28 c) (hd : complexDerivDef_28 d) (h1 : z ∈ c.source) (h2 : z ∈ d.source) :
    DifferentiableAt ℂ (d ∘ c.symm) (c z) ∧
      (aux_sym_211 (toP c (c z))).det = (aux_sym_211 (toP d (d z))).det * (aux_sym_211 (aux_sym_79 c d (c z))).det := by
  obtain ⟨a1, -, -, aux_sym_6438, -⟩ := C.D1 n Z
  obtain ⟨-, -, aux_sym_5404, -, -, aux_sym_4226⟩ := aux_sym_6438 c d (a1 c hc).1 (a1 d hd).1 z ⟨h1, h2⟩
  refine ⟨(aux_sym_4226 hc hd).1, ?_⟩
  rw [aux_sym_5404, ((C.aux_sym_4746 n).1 _ (aux_lem_14517 C hd h2)).2.2.1, Matrix.det_mul]

theorem aux_sym_1335 (C : AuxStruct12) {f : E n → E n} {y : E n} (h : complexEventuallyNhdsDef_25 f y) :
    DifferentiableAt ℂ (fun y => (aux_sym_211 (fderiv ℝ f y)).det) y := by
  obtain ⟨O, h1, h2, h3⟩ := eventually_nhds_iff.1 (show ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ f t from h)
  exact AuxNs3873.aux_sym_1282 ((C.aux_sym_2105 _ _ f O h2 fun t ht => (h1 t ht).differentiableWithinAt).contDiffAt (h2.mem_nhds h3))

theorem aux_sym_3635 (C : AuxStruct12) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (aux_decl_367 ψ c c') (c z) := by
  obtain ⟨d, d', p, hd, -⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (aux_decl_367 ψ d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 : DifferentiableAt ℂ (aux_decl_367 ψ c d') (c z) :=
    (hd'.comp (c z) (aux_sym_7737 C h.1 p.1 h.2.2.1 p.2.2.1).1).congr_of_eventuallyEq (aux_sym_1756 h.2.2.1 p.2.2.1)
  have h2 : DifferentiableAt ℂ (c' ∘ d'.symm) (aux_decl_367 ψ c d' (c z)) := by
    rw [aux_decl_951 h.2.2.1]; exact (aux_sym_7737 C p.2.1 h.2.1 p.2.2.2 h.2.2.2).1
  exact (h2.comp (c z) h1).congr_of_eventuallyEq (aux_sym_9892 hψ.1 h.2.2.1 p.2.2.2)

theorem aux_sym_5811 (C : AuxStruct12) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) : complexEventuallyNhdsDef_25 (aux_decl_367 ψ c c') (c z) :=
  of_complex_deriv_lem_17 h.2.2.1 ((aux_decl_609 hψ.1 h).mono fun _ q => aux_sym_3635 C hψ q)

theorem aux_lem_9258 (C : AuxStruct12) (hψ : aux_decl_277 ψ F) (z : Z.M) : auxDef_5531 (aux_decl_361 ψ z) := fun v => DetLinearMapNs2.aux_sym_378 (aux_sym_3635 C hψ (aux_sym_6106 ψ z)) v

theorem aux_sym_5242 (C : AuxStruct12) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) (p : Pair ψ d d' z) :
    fderiv ℝ (aux_decl_367 ψ d d') (d z) ∘L aux_sym_79 c d (c z) = aux_sym_79 c' d' (c' (ψ z)) ∘L fderiv ℝ (aux_decl_367 ψ c c') (c z) := by
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have h1 : HasFDerivAt (aux_decl_367 ψ d d') (fderiv ℝ (aux_decl_367 ψ d d') (d z)) ((d ∘ c.symm) (c z)) := by
    rw [e1]; exact ((aux_sym_3635 C hψ p).restrictScalars ℝ).hasFDerivAt
  have h0 : HasFDerivAt (d ∘ c.symm) (aux_sym_79 c d (c z)) (c z) :=
    ((aux_sym_7737 C h.1 p.1 h.2.2.1 p.2.2.1).1.restrictScalars ℝ).hasFDerivAt
  have h2 := (h1.comp (c z) h0).congr_of_eventuallyEq (aux_sym_1756 h.2.2.1 p.2.2.1)
  have h3 : HasFDerivAt (d' ∘ c'.symm) (aux_sym_79 c' d' (c' (ψ z))) (aux_decl_367 ψ c c' (c z)) := by
    rw [aux_decl_951 h.2.2.1]; exact ((aux_sym_7737 C h.2.1 p.2.1 h.2.2.2 p.2.2.2).1.restrictScalars ℝ).hasFDerivAt
  have h5 : HasFDerivAt (aux_decl_367 ψ c c') (fderiv ℝ (aux_decl_367 ψ c c') (c z)) (c z) := ((aux_sym_3635 C hψ h).restrictScalars ℝ).hasFDerivAt
  have h4 := (h3.comp (c z) h5).congr_of_eventuallyEq (aux_sym_9892 hψ.1 h.2.2.1 h.2.2.2)
  exact h2.unique h4

theorem aux_eq_lem_3698 (h : z ∈ c.source) : toP c (c z) = aux_sym_79 c (chartAt (E n) z) (c z) := by
  unfold toP
  rw [c.left_inv h]

theorem aux_sym_110 (C : AuxStruct12) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) :
    aux_decl_361 ψ z ∘L toP c (c z) = toP c' (c' (ψ z)) ∘L fderiv ℝ (aux_decl_367 ψ c c') (c z) := by
  rw [aux_eq_lem_3698 h.2.2.1, aux_eq_lem_3698 h.2.2.2]
  exact aux_sym_5242 C hψ h (aux_sym_6106 ψ z)

def aux_sym_4184 (ψ : Z.M → X.M) (F : Z.M → ℂ) (c : AuxStruct121 n Z.M) (c' : AuxStruct121 n X.M) (y : E n) : ℂ :=
  (aux_sym_211 (toP c' (aux_decl_367 ψ c c' y))).det * F (c.symm y)

theorem det_eq_lem_48 (h : z ∈ c.source) : aux_sym_4184 ψ F c c' (c z) = (aux_sym_211 (toP c' (c' (ψ z)))).det * F z := by
  unfold aux_sym_4184
  rw [aux_decl_951 h, c.left_inv h]

theorem complex_deriv_lem_75 (C : AuxStruct12) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (aux_sym_4184 ψ F c c') (c z) := by
  obtain ⟨d, d', p, -, hd⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (aux_sym_4184 ψ F d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 := hd'.comp (c z) (aux_sym_7737 C h.1 p.1 h.2.2.1 p.2.2.1).1
  have h2 : complexEventuallyNhdsDef_25 (d' ∘ c'.symm) (c' (ψ z)) := of_complex_deriv_lem_17 h.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds h.2.2.2, d'.open_source.mem_nhds p.2.2.2] with x h3 h4
    exact (aux_sym_7737 C h.2.1 p.2.1 h3 h4).1)
  have h3 : DifferentiableAt ℂ (fun y => (aux_sym_211 (fderiv ℝ (d' ∘ c'.symm) y)).det) (aux_decl_367 ψ c c' (c z)) := by
    rw [aux_decl_951 h.2.2.1]; exact aux_sym_1335 C h2
  refine (h1.mul (h3.comp (c z) (aux_sym_3635 C hψ h))).congr_of_eventuallyEq (nhds_of_eventually_lem h.2.2.1 ?_)
  filter_upwards [aux_decl_609 hψ.1 h, aux_decl_609 hψ.1 p] with x q r
  show aux_sym_4184 ψ F c c' (c x) = aux_sym_4184 ψ F d d' (d (c.symm (c x))) * (aux_sym_211 (aux_sym_79 c' d' (aux_decl_367 ψ c c' (c x)))).det
  rw [c.left_inv q.2.2.1, det_eq_lem_48 q.2.2.1, det_eq_lem_48 r.2.2.1, aux_decl_951 q.2.2.1, (aux_sym_7737 C q.2.1 r.2.1 q.2.2.2 r.2.2.2).2]
  ring

theorem det_deriv_lem (C : AuxStruct12) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) : (aux_sym_211 (toP c (c z))).det * (F z * (aux_sym_211 (aux_decl_361 ψ z)).det) =
    aux_sym_4184 ψ F c c' (c z) * (aux_sym_211 (fderiv ℝ (aux_decl_367 ψ c c') (c z))).det := by
  have k : (aux_sym_211 (aux_decl_361 ψ z ∘L toP c (c z))).det = (aux_sym_211 (toP c' (c' (ψ z)) ∘L fderiv ℝ (aux_decl_367 ψ c c') (c z))).det := by
    rw [aux_sym_110 C hψ h]
  rw [((C.aux_sym_4746 n).1 _ (aux_lem_9258 C hψ z)).2.2.1, ((C.aux_sym_4746 n).1 _ (aux_lem_14517 C h.2.1 h.2.2.2)).2.2.1, Matrix.det_mul,
    Matrix.det_mul] at k
  rw [det_eq_lem_48 h.2.2.1]
  linear_combination F z * k

theorem top (C : AuxStruct12) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) :
    complexEventuallyNhdsDef_25 (detComplexDef_3 (fun z => F z * (aux_sym_211 (aux_decl_361 ψ z)).det) c) (c z) := by
  refine of_complex_deriv_lem_17 h.2.2.1 ((aux_decl_609 hψ.1 h).mono fun x q => ?_)
  refine ((complex_deriv_lem_75 C hψ q).mul (aux_sym_1335 C (aux_sym_5811 C hψ q))).congr_of_eventuallyEq (nhds_of_eventually_lem q.2.2.1 ((aux_decl_609 hψ.1 q).mono fun x' r => ?_))
  show (aux_sym_211 (toP c (c x'))).det * (F (c.symm (c x')) * (aux_sym_211 (aux_decl_361 ψ (c.symm (c x')))).det) =
    aux_sym_4184 ψ F c c' (c x') * (aux_sym_211 (fderiv ℝ (aux_decl_367 ψ c c') (c x'))).det
  rw [c.left_inv r.2.2.1]
  exact det_deriv_lem C hψ r

theorem aux_eq_lem_1904 : aux_sym_211 (ContinuousLinearMap.id ℝ (E n)) = 1 := by
  ext i j
  simp [aux_sym_211, Matrix.one_apply, Pi.single_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem aux_sym_387 {T : E n → V →L[ℂ] V} {y : E n} (u : V) (h : ContDiffAt ℝ ∞ T y) : ContDiffAt ℝ ∞ (fun y => T y u) y :=
  ((ContinuousLinearMap.apply ℂ V u).contDiff.restrict_scalars ℝ).contDiffAt.comp y h

variable [FiniteDimensional ℂ V]

theorem aux_decl_22 (C : AuxStruct12) (G : AuxNs3443 n V) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) :
    ContinuousAt (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) z := by
  obtain ⟨p, s, -⟩ := (C.aux_sym_753 n V G X).2.2.1 c' h.2.1 _ (c'.map_source h.2.2.2)
  have h1 : ContinuousAt (auxDef_9352 X.g c') (c' (ψ z)) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun x => c' (ψ x)) z :=
    ContinuousAt.comp (g := c') (c'.continuousAt h.2.2.2) hψ.1.continuousAt
  have h0 : Continuous fun g : aux_sym_5046 n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun x => (auxDef_9352 X.g c' (c' (ψ x))).det.re) z :=
    h0.continuousAt.comp (ContinuousAt.comp (g := auxDef_9352 X.g c') (f := fun x => c' (ψ x)) h1 h2)
  have h4 : ContinuousAt (fun x => aux_sym_4184 ψ F c c' (c x)) z :=
    ContinuousAt.comp (g := aux_sym_4184 ψ F c c') (complex_deriv_lem_75 C hψ h).continuousAt (c.continuousAt h.2.2.1)
  have h5 : ContinuousAt (fun x => ‖aux_sym_4184 ψ F c c' (c x)‖ ^ 2 / (auxDef_9352 X.g c' (c' (ψ x))).det.re) z :=
    (h4.norm.pow 2).div h3 ((C.aux_sym_4746 n).2.1 _ p).1.ne'
  refine h5.congr ?_
  filter_upwards [aux_decl_609 hψ.1 h] with x q
  obtain ⟨l1, -, -, -, -, aux_sym_6523⟩ := (C.aux_sym_4746 n).1 _ (aux_lem_14517 C q.2.1 q.2.2.2)
  have pos : 0 < (toP c' (c' (ψ x))).det :=
    ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' q.2.1).1 _ (c'.map_source q.2.2.2)).2.2
  rw [det_eq_lem_48 q.2.2.1, auxDef_9352, c'.left_inv q.2.2.2, (aux_sym_6523 _).2.2.1, Complex.re_ofReal_mul, norm_mul, mul_pow, ← l1,
    mul_div_mul_left _ _ pos.ne']

theorem rep (C : AuxStruct12) (G : AuxNs3443 n V) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) (a : Z.M → V →L[ℂ] V) :
    G.rep (G.over ψ F a) c (c z) = ((aux_sym_211 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (aux_decl_367 ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (auxDef_3953 c' (c' (ψ z)))) G.top) := by
  obtain ⟨-, g2, -, -, -, aux_sym_4651⟩ := C.G2 n V G
  have l := ((C.D1 n X).1 c' h.2.1).2 _ (c'.map_source h.2.2.2)
  have i := ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' h.2.1).1 _ (c'.map_source h.2.2.2)).1
  have one : (aux_sym_211 (toP c' (c' (ψ z)))).det * (aux_sym_211 (auxDef_3953 c' (c' (ψ z)))).det = 1 := by
    rw [← Matrix.det_mul, ← ((C.aux_sym_4746 n).1 _ l.1).2.2.1, i, aux_eq_lem_1904, Matrix.det_one]
  have k : G.Γ (toP c (c z)) * G.Γ (aux_decl_361 ψ z) = G.Γ (fderiv ℝ (aux_decl_367 ψ c c') (c z)) * G.Γ (toP c' (c' (ψ z))) := by
    rw [← g2, ← g2, aux_sym_110 C hψ h]
  have k' : G.Γ (toP c (c z)) (G.Γ (aux_decl_361 ψ z) (a z G.top)) =
      G.Γ (fderiv ℝ (aux_decl_367 ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z G.top)) :=
    congrArg (fun T : V →L[ℂ] V => T (a z G.top)) k
  show G.Γ (toP c (c z)) (G.over ψ F a (c.symm (c z))) = ((aux_sym_211 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (aux_decl_367 ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z (G.Γ (auxDef_3953 c' (c' (ψ z))) G.top)))
  have sc : (aux_sym_211 (toP c' (c' (ψ z)))).det * F z * (aux_sym_211 (auxDef_3953 c' (c' (ψ z)))).det = F z := by
    linear_combination F z * one
  rw [c.left_inv h.2.2.1, AuxNs3443.over, map_smul, k', (aux_sym_4651 _ l.2).1, map_smul, map_smul, map_smul, smul_smul, sc]

theorem aux_sym_6499 (C : AuxStruct12) (G : AuxNs3443 n V) (hc : complexDerivDef_28 c') (l : List (X.M → E n →L[ℝ] E n)) (hl : ∀ ν ∈ l, auxDef_9328 ν) :
    ∀ x ∈ c'.source, ContDiffAt ℝ ∞ (G.complexDef_488 (G.aux_sym_6364 l) c') (c' x) ∧
      G.auxDef_4781 (fun y => G.complexDef_488 (G.aux_sym_6364 l) c' y G.top) (c' x) = 0 := by
  obtain ⟨-, t2, aux_sym_9222, -⟩ := C.aux_sym_753 n V G X
  have aux_sym_10448 := ((C.D1 n X).1 c' hc).1
  induction l with
  | nil =>
    intro x hx
    have e : G.complexDef_488 (G.aux_sym_6364 []) c' =ᶠ[𝓝 (c' x)] fun _ => 1 := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx)] with y hy
      exact (t2 c' aux_sym_10448 y hy).2.1
    refine ⟨contDiffAt_const.congr_of_eventuallyEq e, (AuxNs249.aux_eq_lem_10742 G (f' := fun _ => G.top)
      (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    simp [AuxNs3443.auxDef_4781, aux_decl_11]
  | cons ν l ih =>
    intro x hx
    obtain ⟨aux_sym_7635, aux_sym_4725⟩ := ih (fun ν' h => hl ν' (List.mem_cons_of_mem _ h)) x hx
    obtain ⟨c0, aux_sym_5737, h0⟩ := hl ν (by simp) x
    obtain ⟨W, hW⟩ : ∃ W, aux_sym_57 ν c' W x := ⟨_, (C.AuxNs3873 n X c0 c' x h0.1 hc h0.2.1 hx).1 ν aux_sym_5737 h0⟩
    have w : ContDiffAt ℝ ∞ W (c' x) := hW.2.2.self_of_nhds.1
    have e0 : G.aux_sym_6364 (ν :: l) = (fun x => G.aux_sym_1211 (ν x)) * G.aux_sym_6364 l := funext fun x => by simp [AuxNs3443.aux_sym_6364]
    have e : G.complexDef_488 (G.aux_sym_6364 (ν :: l)) c' =ᶠ[𝓝 (c' x)] fun y => G.aux_sym_1211 (fderiv ℝ W y) * G.complexDef_488 (G.aux_sym_6364 l) c' y := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx), hW.2.2] with y hy hy'
      rw [e0, ((t2 c' aux_sym_10448 y hy).1 _).2.2, ((aux_sym_9222 c' hc y hy).2.2.2.2.2.2.1 ν).1, (AuxNs249.aux_eq_lem_5923 G hy'.2).1]
    have s1 : ContDiffAt ℝ ∞ (fun y => G.aux_sym_1211 (fderiv ℝ W y)) (c' x) := (AuxNs249.aux_lem_4575 G).contDiffAt.comp _ (AuxNs249.aux_decl_204 w)
    refine ⟨(s1.mul aux_sym_7635).congr_of_eventuallyEq e,
      (AuxNs249.aux_eq_lem_10742 G (f' := fun y => G.aux_sym_1211 (fderiv ℝ W y) (G.complexDef_488 (G.aux_sym_6364 l) c' y G.top))
        (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    exact ((C.aux_sym_10280 n V G _ _ (aux_sym_387 G.top aux_sym_7635)).2.2.2.2.2.2.2.2.2.2.2 W w).2.trans (by rw [aux_sym_4725, map_zero])

end AuxNs459

theorem aux_lem_20210 : AuxStruct12 → detComplexDerivDef_9 := by
  intro C n V _ _ _ G Z X ψ F hψ
  refine ⟨fun z => ⟨_, Z.aux_sym_5811 z, mem_chart_source _ z, AuxNs459.top C hψ (AuxNs459.aux_sym_6106 ψ z)⟩, AuxNs459.aux_lem_9258 C hψ,
    continuous_iff_continuousAt.2 fun z => AuxNs459.aux_decl_22 C G hψ (AuxNs459.aux_sym_6106 ψ z), fun c c' z h => ⟨AuxNs459.aux_sym_5811 C hψ h,
      AuxNs459.of_complex_deriv_lem_17 h.2.2.1 ((AuxNs459.aux_decl_609 hψ.1 h).mono fun x q => AuxNs459.complex_deriv_lem_75 C hψ q), AuxNs459.rep C G hψ h, fun l hl => ?_⟩⟩
  refine (c'.eventually_nhds _ h.2.2.2).2 ?_
  filter_upwards [c'.open_source.mem_nhds h.2.2.2] with x hx
  exact ⟨AuxNs459.aux_sym_387 G.top (AuxNs459.aux_sym_6499 C G h.2.1 l hl x hx).1, (AuxNs459.aux_sym_6499 C G h.2.1 l hl x hx).2⟩

end aux_sym_7646.aux_sym_8701
