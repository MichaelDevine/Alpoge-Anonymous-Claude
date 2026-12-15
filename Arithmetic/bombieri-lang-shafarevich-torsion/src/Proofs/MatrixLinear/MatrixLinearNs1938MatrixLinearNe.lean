import Proofs.ConvexMeasure.CoreArithmeticNs3214ComplexAnalyticNs64

noncomputable section

open Filter Topology Complex Set
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214.MatrixLinearNs1938

variable {n : ℕ}

theorem matrix_linear_ne_zero_lem_760 (y : E n) : MatrixLinearNs1444 n y = I • y := by first | rfl | simp [MatrixLinearNs1444]

theorem matrix_linear_eq_lem_5468 (X : E n →L[ℝ] E n) (y : E n) : norm_sum_le_lem X y = (1 / 2 : ℝ) • (X y + I • X (I • y)) := by
  show (1 / 2 : ℝ) • (X y + MatrixLinearNs1444 n (X (MatrixLinearNs1444 n y))) = _
  rw [matrix_linear_ne_zero_lem_760, matrix_linear_ne_zero_lem_760]

theorem matrix_linear_eq_lem_4900 {P : E n →L[ℝ] E n} (h : IsConvexMeasureEqPred100 P) (a : ℂ) (y : E n) : P (a • y) = a • P y := by
  have e : ∀ z : E n, a • z = a.re • z + a.im • (I • z) := fun z => by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(z i)) * Complex.re_add_im a
  rw [e y, map_add, map_smul, map_smul, h, e (P y)]

theorem cont_eq_zero_lem_4 (a : ℂ) (X Y : E n →L[ℝ] E n) (y : E n) : norm_sum_le_lem (a • X + Y) y = a • norm_sum_le_lem X y + norm_sum_le_lem Y y := by
  rw [matrix_linear_eq_lem_5468, matrix_linear_eq_lem_5468, matrix_linear_eq_lem_5468]
  ext i
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  ring

theorem matrix_linear_eq_lem_3186 {P Q M M₁ M₂ X₁ X₂ : E n →L[ℝ] E n} (hQ : IsConvexMeasureEqPred100 Q) (id : Q ∘L P = .id ℝ _) {a : ℂ}
    (h : norm_sum_le_lem (a • X₁ + X₂) = norm_sum_le_lem (P ∘L M ∘L Q)) (h₁ : norm_sum_le_lem X₁ = norm_sum_le_lem (P ∘L M₁ ∘L Q)) (h₂ : norm_sum_le_lem X₂ = norm_sum_le_lem (P ∘L M₂ ∘L Q)) :
    norm_sum_le_lem M = a • norm_sum_le_lem M₁ + norm_sum_le_lem M₂ := by
  have i : ∀ y, Q (P y) = y := fun y => DFunLike.congr_fun id y
  have q : ∀ y, Q (I • y) = I • Q y := hQ
  have k : ∀ {X M : E n →L[ℝ] E n}, norm_sum_le_lem X = norm_sum_le_lem (P ∘L M ∘L Q) → ∀ y, norm_sum_le_lem M y = Q (norm_sum_le_lem X (P y)) := fun h y => by
    rw [h, matrix_linear_eq_lem_5468, matrix_linear_eq_lem_5468]
    simp only [ContinuousLinearMap.comp_apply, map_smul, map_add, q, i]
  ext1 y
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, k h, k h₁, k h₂, ← matrix_linear_eq_lem_4900 hQ, ← map_add, cont_eq_zero_lem_4]

theorem matrix_linear_eq_of_det_lem_86 {A X Y : E n →L[ℝ] E n} (hA : A.det ≠ 0) (h : X ∘L A = Y ∘L A) : X = Y := by
  ext1 y
  obtain ⟨z, rfl⟩ := (A.toContinuousLinearEquivOfDetNeZero hA).surjective y
  exact DFunLike.congr_fun h z

theorem core_arithmetic_eq_lem_90 (e : OpenPartialHomeomorph (E n) (E n)) {f u : E n → E n} {U : Set (E n)} (hU : IsOpen U) (eq : EqOn e f U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ y ∈ U, (fderiv ℝ f y).det ≠ 0) (hu : ContDiffOn ℝ ∞ u U) {y₀ : E n} (h0 : y₀ ∈ U) (hs : y₀ ∈ e.source) :
    ∀ᶠ y in 𝓝 (e y₀), e.symm y ∈ U ∧ f (e.symm y) = y ∧ ContDiffAt ℝ ∞ (u ∘ e.symm) y ∧
      ∀ X, X ∘L fderiv ℝ f (e.symm y) = fderiv ℝ u (e.symm y) → fderiv ℝ (u ∘ e.symm) y = X := by
  filter_upwards [e.open_target.mem_nhds (e.map_source hs), (e.tendsto_symm hs).eventually (hU.mem_nhds h0)] with y ht m
  have combinatorics_graph_mem_lem_360 := hU.mem_nhds m
  have ev : e =ᶠ[𝓝 (e.symm y)] f := eventually_of_mem combinatorics_graph_mem_lem_360 eq
  have cf := hf.contDiffAt combinatorics_graph_mem_lem_360
  have matrix_linear_eq_lem_2250 := hu.contDiffAt combinatorics_graph_mem_lem_360
  obtain ⟨A, hA⟩ : ∃ A : E n ≃L[ℝ] E n, (A : E n →L[ℝ] E n) = fderiv ℝ f (e.symm y) :=
    ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hd _ m)⟩
  have d : HasFDerivAt e (A : E n →L[ℝ] E n) (e.symm y) := by
    rw [hA]
    exact (cf.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq ev
  refine ⟨m, (eq m).symm.trans (e.right_inv ht), matrix_linear_eq_lem_2250.comp y (e.contDiffAt_symm ht d (cf.congr_of_eventuallyEq ev)), fun X hX => ?_⟩
  rw [((matrix_linear_eq_lem_2250.differentiableAt (by simp)).hasFDerivAt.comp y (e.hasFDerivAt_symm ht d)).fderiv, ← hX, ← hA]
  ext1 z
  simp

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {D : Set (E n × B)} {φ : E n × B → E n}

theorem val_lt_lem_294 (hD : IsOpen D) (t : B) : IsOpen {y | (y, t) ∈ D} := hD.preimage (Continuous.prodMk_left t)

theorem deriv_abs_mem_lem_4 (matrix_linear_le_lem_2338 : ContDiffOn ℝ ∞ φ D) (t : B) : ContDiffOn ℝ ∞ (fun y => φ (y, t)) {y | (y, t) ∈ D} :=
  matrix_linear_le_lem_2338.comp (contDiff_prodMk_left t).contDiffOn fun _ h => h

theorem deriv_abs_mem_lem_2 (hD : IsOpen D) (matrix_linear_le_lem_2338 : ContDiffOn ℝ ∞ φ D) (t v : B) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ (y, t) (0, v)) {y | (y, t) ∈ D} :=
  ((matrix_linear_le_lem_2338.fderiv_of_isOpen hD (m := ∞) (by simp)).comp (contDiff_prodMk_left t).contDiffOn fun _ h => h).clm_apply contDiffOn_const

theorem deriv_eq_of_diff_lem_30 (hD : IsOpen D) (matrix_linear_le_lem_2338 : ContDiffOn ℝ ∞ φ D) (ho : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) {t : B} {y : E n} (hy : (y, t) ∈ D)
    (a : ℂ) (v w : B) : fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, a • v + w)) y =
      a • fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, v)) y + fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, w)) y := by
  have combinatorics_graph_mem_lem_360 := (val_lt_lem_294 hD t).mem_nhds hy
  have d := fun v => (((deriv_abs_mem_lem_2 hD matrix_linear_le_lem_2338 t v).contDiffAt combinatorics_graph_mem_lem_360).differentiableAt (by simp)).hasFDerivAt
  refine ((((d v).const_smul a).add (d w)).congr_of_eventuallyEq (eventually_of_mem combinatorics_graph_mem_lem_360 fun z hz => ?_)).fderiv
  have h1 := ((matrix_linear_le_lem_2338.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right z t)
  have e := h1.unique ((ho _ hz).hasFDerivAt.restrictScalars ℝ)
  have k : ∀ v, fderiv ℝ φ (z, t) (0, v) = fderiv ℂ (fun s => φ (z, s)) t v := fun v => DFunLike.congr_fun e v
  show fderiv ℝ φ (z, t) (0, a • v + w) = a • fderiv ℝ φ (z, t) (0, v) + fderiv ℝ φ (z, t) (0, w)
  rw [k, k, k, map_add, map_smul]

theorem core_arithmetic_mem_lem_2 {Z₀ Z : MatrixLinearNs2890 n} (Ψ : Z₀.M ≃ₜ Z.M) (c : ComplexAnalyticNs64 n Z.M) (x : Z₀.M) : x ∈ (abs_le_of_sum_lem Ψ c).source ↔ Ψ x ∈ c.source := by
  simp [abs_le_of_sum_lem]

variable {O : Set B} {Z : B → MatrixLinearNs2890 n} {Z₀ : MatrixLinearNs2890 n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
  {𝓢 : Set (∀ t, (Z t).M → ℂ)} {c₀ : ComplexAnalyticNs64 n Z₀.M} {c : ∀ t : O, ComplexAnalyticNs64 n (Z t).M} (L : MatrixLinearNs82 O Z Z₀ Φ μ 𝓢 D c₀ c φ)
  (t : O) {x : Z₀.M} (hx : x ∈ c₀.source) (hD : (c₀ x, t.1) ∈ D)
include L hx hD

theorem convexMeasureDef_606 : Φ t x ∈ (c t).source ∧ c t (Φ t x) = φ (c₀ x, t) := by
  have := L.eq t _ hD
  rwa [c₀.left_inv hx] at this

theorem matrix_linear_eq_lem_78 (v : B) : ∃ W, ConvexMeasureNs16 (μ t v) (c t) W (Φ t x) := by
  obtain ⟨p1, p2⟩ := convexMeasureDef_606 L t hx hD
  have h := core_arithmetic_eq_lem_90 (c₀.symm.trans (abs_le_of_sum_lem (Φ t) (c t))) (val_lt_lem_294 L.isOpen t.1) (fun y hy => (L.eq t y hy).2) (deriv_abs_mem_lem_4 L.smooth t.1)
    (fun y hy => (L.det _ hy).ne') (deriv_abs_mem_lem_2 L.isOpen L.smooth t.1 v) hD (by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨c₀.map_source hx, (core_arithmetic_mem_lem_2 _ _ _).2 (L.eq t _ hD).1⟩)
  rw [show (c₀.symm.trans (abs_le_of_sum_lem (Φ t) (c t))) (c₀ x) = c t (Φ t x) from (L.eq t _ hD).2.trans p2.symm] at h
  refine ⟨_, L.artin_galois_prop_lem_1672 t, p1, h.mono fun y hy => ⟨hy.2.2.1, ?_⟩⟩
  obtain ⟨X, x1, core_arithmetic_le_lem_5742⟩ := L.derivCoeffSumDef t _ v hy.1
  rw [hy.2.2.2 X core_arithmetic_le_lem_5742, x1]
  exact congrArg (fun z => norm_sum_le_lem (convexMeasureDef_224 (μ t v) (c t) z)) hy.2.1.symm

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (hQ : IsConvexMeasureEqPred100 (toP (c t) (c t (Φ t x)))) (id : toP (c t) (c t (Φ t x)) ∘L convexMeasureDef_260 (c t) (c t (Φ t x)) = .id ℝ _) (a : ℂ) (v w : B) :
    norm_sum_le_lem (μ t (a • v + w) (Φ t x)) = a • norm_sum_le_lem (μ t v (Φ t x)) + norm_sum_le_lem (μ t w (Φ t x)) := by
  obtain ⟨p1, p2⟩ := convexMeasureDef_606 L t hx hD
  choose X x1 core_arithmetic_le_lem_5742 using fun v => L.derivCoeffSumDef t _ v hD
  have k : ∀ v, norm_sum_le_lem (X v) = norm_sum_le_lem (convexMeasureDef_260 (c t) (c t (Φ t x)) ∘L μ t v (Φ t x) ∘L toP (c t) (c t (Φ t x))) := fun v => by
    rw [x1, ← p2, convexMeasureDef_224, (c t).left_inv p1]
  have e : X (a • v + w) = a • X v + X w := matrix_linear_eq_of_det_lem_86 (L.det _ hD).ne' (by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5742]
    exact deriv_eq_of_diff_lem_30 L.isOpen L.smooth L.holo hD a v w)
  exact matrix_linear_eq_lem_3186 hQ id (e ▸ k _) (k v) (k w)

theorem abelian_heights_lt_lem_46 {c' : ComplexAnalyticNs64 n (Z t).M} (h1 : ContDiffAt ℝ ∞ (c' ∘ (c t).symm) (c t (Φ t x))) (h2 : 0 < (mvpoly_poly_eq_lem_4 (c t) c' (c t (Φ t x))).det) :
    ContDiffAt ℝ ∞ (abs_le_of_sum_lem (Φ t) c' ∘ c₀.symm) (c₀ x) ∧ 0 < (mvpoly_poly_eq_lem_4 c₀ (abs_le_of_sum_lem (Φ t) c') (c₀ x)).det := by
  rw [(convexMeasureDef_606 L t hx hD).2] at h1 h2
  have combinatorics_graph_mem_lem_360 := (val_lt_lem_294 L.isOpen t.1).mem_nhds hD
  have cf := (deriv_abs_mem_lem_4 L.smooth t.1).contDiffAt combinatorics_graph_mem_lem_360
  have ev : abs_le_of_sum_lem (Φ t) c' ∘ c₀.symm =ᶠ[𝓝 (c₀ x)] (c' ∘ (c t).symm) ∘ fun y => φ (y, t) := eventually_of_mem combinatorics_graph_mem_lem_360 fun y hy => by
    show c' (Φ t (c₀.symm y)) = c' ((c t).symm (φ (y, t)))
    rw [← (L.eq t y hy).2, (c t).left_inv (L.eq t y hy).1]
  refine ⟨(ContDiffAt.comp (f := fun y => φ (y, t.1)) (c₀ x) h1 cf).congr_of_eventuallyEq ev, ?_⟩
  rw [mvpoly_poly_eq_lem_4, ev.fderiv_eq, fderiv_comp (f := fun y => φ (y, t.1)) (c₀ x) (h1.differentiableAt (by simp)) (cf.differentiableAt (by simp))]
  exact (mul_pos h2 (L.det _ hD)).trans_eq (LinearMap.det_comp _ _).symm

end ProjectiveVarieties.CoreArithmeticNs3214.MatrixLinearNs1938
