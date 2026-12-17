import Proofs.Measure.MeasurableMeasureIntegral20
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701.AuxNs800
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)

theorem aux_sym_2998 : G.q G.top G.top = 1 := G.aux_sym_2998
theorem aux_eq_lem_10742 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.auxDef_4781 f y = G.auxDef_4781 f' y := by
  simp only [AuxNs3443.auxDef_4781, aux_decl_11, h.fderiv_eq]
theorem aux_eq_lem_5923 {X Y : E n →L[ℝ] E n} (h : aux_sym_19 X = aux_sym_19 Y) : G.aux_sym_1211 X = G.aux_sym_1211 Y := by
  simp only [AuxNs3443.aux_sym_1211, h]
theorem aux_eq_lem_13516 (X Y : E n →L[ℝ] E n) : aux_sym_19 (X - Y) = aux_sym_19 X - aux_sym_19 Y := by
  unfold aux_sym_19
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← smul_sub]
  congr 1
  abel
theorem aux_eq_lem_13591 (X Y : E n →L[ℝ] E n) : G.aux_sym_1211 (X - Y) = G.aux_sym_1211 X - G.aux_sym_1211 Y := by
  simp only [AuxNs3443.aux_sym_1211, aux_eq_lem_13516, ContinuousLinearMap.comp_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
theorem of_complex_lem_351 (A : V →L[ℂ] V) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem of_complex_lem_825 (A : V →L[ℂ] ℂ) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem of_sum_lem_27 (aux_sym_1814 : ∀ w, G.aux_sym_1850 w = ∑ j, w j • G.a' j) {W : E n → E n} {F : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y)
    (hF : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => G.aux_sym_1850 (W z) (F z)) y := by
  have : (fun z => G.aux_sym_1850 (W z) (F z)) = fun z => ∑ j, W z j • G.a' j (F z) := funext fun z => by
    rw [aux_sym_1814]
    simp
  rw [this]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (of_complex_lem_351 _ hF)
theorem eq_of_complex_sum_lem_2 (aux_sym_1814 : ∀ w, G.aux_sym_1850 w = ∑ j, w j • G.a' j) (c : ℂ) (w : E n) : G.aux_sym_1850 (c • w) = c • G.aux_sym_1850 w := by
  rw [aux_sym_1814, aux_sym_1814, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul c (w j) _

def aux_sym_68 (k : Fin n) : (E n →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun D := (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I))
  map_add' D D' := by
    change (1 / 2 : ℂ) * ((D _ + D' _) + I * (D _ + D' _)) = _
    ring
  map_smul' c D := by
    change (1 / 2 : ℂ) * (c * D _ + I * (c * D _)) = c * _
    ring
theorem aux_eq_lem_14426 {φ : E n → ℂ} {D : E n →L[ℝ] ℂ} {y : E n} (h : HasFDerivAt φ D y) (k : Fin n) : aux_decl_11 k φ y = aux_sym_68 k D := by
  rw [← h.fderiv]
  rfl
theorem eq_zero_of_complex_lem_10 (D : E n →L[ℂ] ℂ) (k : Fin n) : aux_sym_68 k (D.restrictScalars ℝ) = 0 := by
  have : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  change (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I)) = 0
  rw [this, map_smul, smul_eq_mul]
  linear_combination (1 / 2 * D (Pi.single k 1)) * I_mul_I
theorem sum_eq_of_complex_deriv_lem_2 {φ : E n → ℂ} {θ u : E n → E n} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hθ : DifferentiableAt ℝ θ y)
    (hu : DifferentiableAt ℂ u y) (k : Fin n) :
    aux_decl_11 k (fun z => φ z - ∑ j, θ z j * u z j) y = aux_decl_11 k φ y - ∑ j, u y j * aux_decl_11 k (fun z => θ z j) y := by
  have h1 := fun j => (differentiableAt_pi.1 hθ j).hasFDerivAt
  have h2 := fun j => (differentiableAt_pi.1 hu j).hasFDerivAt.restrictScalars ℝ
  have h3 := hφ.hasFDerivAt.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).mul (h2 j))
  refine (aux_eq_lem_14426 h3 k).trans ?_
  rw [map_sub, map_sum, aux_eq_lem_14426 hφ.hasFDerivAt]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, eq_zero_of_complex_lem_10, smul_zero, zero_add, aux_eq_lem_14426 (h1 j), smul_eq_mul]

variable [FiniteDimensional ℂ V]

theorem aux_sym_294 (H : complexSumDef_33) {u v : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0)
    (e : ∑ k, u k • G.b k (c • G.top) = ∑ k, v k • G.b k (c • G.top)) (l : Fin n) : u l = v l := by
  obtain ⟨aux_sym_1814, -, -, -, -, -, -, -, -, -, aux_sym_6150, -, -⟩ := H n V G
  have aux_sym_1749 : ∀ k, G.q G.top (G.b' l (G.b k G.top)) = if k = l then 1 else 0 := fun k => by
    have : G.b k (G.b' l G.top) + G.b' l (G.b k G.top) = ((1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single l 1 : E n) k) +
        I * starRingEnd ℂ (I * (Pi.single l 1 : E n) k))) • G.top :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (aux_sym_1814 (aux_sym_4629 (aux_sym_9322 k)) (Pi.single l 1)).2.1
    rw [(aux_sym_6150 l).2, map_zero, zero_add] at this
    rw [this, map_smul, aux_sym_2998, smul_eq_mul, mul_one, Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I]
      linear_combination (-1 / 2) * I_mul_I
    · simp
  have := congrArg (fun u => G.q G.top (G.b' l u)) e
  simp only [map_sum, map_smul, aux_sym_1749, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  exact mul_right_cancel₀ hc this
theorem complex_aux_2 (H : aux_decl_904) (g : aux_sym_5046 n) (w : E n) (c : ℂ) :
    I • G.L g (G.aux_sym_1850 w (c • G.top)) = ∑ k, (∑ j, w j * g j k) • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, -, h_step_28417⟩ := H n V G
  rw [map_smul, map_smul, h_step_28417, smul_smul, smul_smul, show I * c * -I = c by linear_combination (-c) * I_mul_I,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]
theorem sum_eq_of_complex_lem_47 (A1 : algHomComplexListDef) (H : complexSumDef_33) (H' : aux_decl_904) (u : Fin n → ℂ) (c : ℂ) :
    aux_sym_297 n 1 (G.N - G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) ∧
      aux_sym_297 n 0 (G.N + G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, wt, -, -, -, aux_sym_6150, -, -⟩ := H n V G
  obtain ⟨aux_sym_8744, -, p0, h_step_50053, -⟩ := H' n V G
  have aux_sym_9191 : ∀ k, aux_sym_297 n 1 (G.N - G.h) (G.b k G.top) = G.b k G.top := fun k => by
    have aux_sym_2416 : aux_sym_7418 (G.N - G.h) (G.b k) (-2) := by
      have h1 := (wt k).2.1
      have h2 := (wt k).2.2.2.2.2.1
      unfold aux_sym_7418 at h1 h2 ⊢
      rw [sub_mul, mul_sub, show (-2 : ℂ) = -1 - 1 by norm_num, sub_smul, ← h1, ← h2]
      abel
    have e : aux_sym_297 n 1 (G.N - G.h) (G.b k G.top) = G.b k (aux_sym_297 n 0 (G.N - G.h) G.top) :=
      congrArg (fun A : V →L[ℂ] V => A G.top) ((((A1 _ n (G.N - G.h)).2.2.1 aux_sym_8744).2.2.2.2.2.2.1 _ aux_sym_2416).2.1 0)
    rw [e, (p0 _).2 fun j => (aux_sym_6150 j).2]
  have aux_sym_1303 : ∀ j k, G.a j (G.b k G.top) = 0 := fun j k => by
    have : G.a j (G.b k G.top) + G.b k (G.a j G.top) = 0 :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (G.aux_sym_2758 (aux_sym_9322 j) (aux_sym_4629 (aux_sym_9322 k)))
    rwa [(aux_sym_6150 j).1, map_zero, add_zero] at this
  exact ⟨by simp only [map_sum, map_smul, aux_sym_9191],
    (h_step_50053 _).2 fun j => by simp only [map_sum, map_smul, aux_sym_1303, smul_zero, Finset.sum_const_zero]⟩

variable {G} {Z : AuxNs6851 n} (K : AuxNs400 G Z) (H : AuxStruct228) {c : AuxStruct121 n Z.M} (hc : complexDerivDef_28 c) {y : E n} (hy : y ∈ c.target)
include H hc hy

theorem aux_sym_10448 (s : K.S) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c hc).1 y hy).1
theorem aux_eq_lem_16513 (s : K.S) : G.auxDef_4781 (G.rep (K.ι s) c) y = G.rep (K.ι (K.P.aux_sym_2528 s)) c y :=
  ((H.AuxNs4719 n V G Z K).2.2.2.2.2.2.2.2 c s hc y hy).1.symm
theorem eq_of_complex_lem_171 {s s' : K.S} (a : Z.M → V →L[ℂ] V) (h : ∀ x, K.ι s' x = a x (K.ι s x)) :
    G.rep (K.ι s') c y = G.complexDef_488 a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι s' = fun x => a x (K.ι s x) from funext h]
  exact (((H.aux_sym_753 n V G Z).2.1 c ((H.D1 n Z).1 c hc).1 y hy).1 a).2.1 _
theorem ne_zero_of_complex_lem_80 {Ω : Z.M → ℂ} (h0 : ∀ x, Ω x ≠ 0) : detComplexDef_3 Ω c y ≠ 0 := by
  have d := ((H.D1 n Z).2.2.1 c ((H.D1 n Z).1 c hc).1 y hy).2.2
  rw [((H.aux_sym_4746 n).1 _ (((H.D1 n Z).1 c hc).2 y hy).1).1] at d
  exact mul_ne_zero (fun z => by simp [z] at d) (h0 _)
theorem aux_sym_9622 {Ω : Z.M → ℂ} {t : K.S} (h_step_18129 : K.ι t = fun x => Ω x • G.top) : G.rep (K.ι t) c y = detComplexDef_3 Ω c y • G.top := by
  rw [h_step_18129]
  exact ((H.aux_sym_753 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.2 Ω
theorem aux_decl_4 {Ω : Z.M → ℂ} {t : K.S} (h_step_18129 : K.ι t = fun x => Ω x • G.top) (h0 : ∀ x, Ω x ≠ 0) (A : V →L[ℂ] V) (s : K.S)
    {u : E n → ℂ} (h : ∀ z ∈ c.target, A (G.rep (K.ι s) c z) = u z • G.rep (K.ι t) c z) : ContDiffAt ℝ ∞ u y := by
  have q : ∀ z ∈ c.target, G.q G.top (G.rep (K.ι t) c z) ≠ 0 := fun z hz => by
    rw [aux_sym_9622 K H hc hz h_step_18129, map_smul, aux_sym_2998, smul_eq_mul, mul_one]
    exact ne_zero_of_complex_lem_80 H hc hz h0
  refine ((of_complex_lem_825 (G.q G.top) (of_complex_lem_351 A (aux_sym_10448 K H hc hy s))).mul
    ((of_complex_lem_825 (G.q G.top) (aux_sym_10448 K H hc hy t)).inv (q y hy))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  change u z = G.q G.top (A (G.rep (K.ι s) c z)) * (G.q G.top (G.rep (K.ι t) c z))⁻¹
  rw [h z hz, map_smul, smul_eq_mul, mul_inv_cancel_right₀ (q z hz)]
theorem aux_sym_7528 {t : K.S} (aux_sym_3823 : K.P.aux_sym_2528 t = 0) : G.auxDef_4781 (G.rep (K.ι t) c) y = 0 := by
  rw [aux_eq_lem_16513 K H hc hy, aux_sym_3823, map_zero]
  exact map_zero (G.Γ _)
theorem deriv_eq_lem_17 {t : K.S} (aux_sym_3823 : K.P.aux_sym_2528 t = 0) {W : E n → E n} (hW : ContDiffAt ℝ ∞ W y) :
    G.auxDef_4781 (fun z => G.aux_sym_1850 (W z) (G.rep (K.ι t) c z)) y = G.aux_sym_1211 (fderiv ℝ W y) (G.rep (K.ι t) c y) := by
  have := ((H.aux_sym_10280 n V G _ y (aux_sym_10448 K H hc hy t)).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rwa [aux_sym_7528 K H hc hy aux_sym_3823, map_zero, add_zero] at this
theorem sum_eq_of_complex_lem_66 {t : K.S} (aux_sym_3823 : K.P.aux_sym_2528 t = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) :
    G.auxDef_4781 (fun z => φ z • G.rep (K.ι t) c z) y = ∑ k, aux_decl_11 k φ y • G.b k (G.rep (K.ι t) c y) := by
  have := (H.aux_sym_10280 n V G _ y (aux_sym_10448 K H hc hy t)).2.2.2.2.2.2.2.2.2.2.1 φ hφ
  rwa [aux_sym_7528 K H hc hy aux_sym_3823, smul_zero, zero_add] at this

end aux_sym_7646.aux_sym_8701.AuxNs800
