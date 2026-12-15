import Mathlib
import Proofs.CoreArithmetic.KCoreArithmeticNs812

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Set ContinuousLinearMap

namespace ConvexMeasureNs1344

section
variable {X Y : Type} {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} {d e : ℕ} {f g : X → ℂ}

theorem pull (φ : Y → X) (h1 : MapsTo φ D.U C.U) (h2 : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {f : X → ℝ}
    (h : MatrixLinearNs2040 C d f) : MatrixLinearNs2040 D d fun y => f (φ y) := by
  induction h with
  | const c => exact .const c
  | gen h => exact .gen (h2 _ h)
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | mono h _ h' => exact h'.mono h
  | congr h _ h' => exact h'.congr fun y hy => h _ (h1 hy)

theorem matrix_linear_eventually_lem_2 (r : X → ℂ) {f : X → ℝ} (h : MatrixLinearNs2040 C d f) : MatrixLinearNs2040 (C.matrix_linear_eventually_lem_2 r) d f :=
  pull (C := C) (D := C.matrix_linear_eventually_lem_2 r) id (fun _ h => h) (fun _ h => .inr (.inr h)) h

theorem ext {f : X → ℝ} (h : MatrixLinearNs2040 C d f) : MatrixLinearNs2040 (C.ext ℂ) d fun p => f p.1 :=
  pull (C := C) (D := C.ext ℂ) Prod.fst (fun _ h => h.1) (fun g h => .inl ⟨g, h, rfl⟩) h

theorem core_arithmetic_eq_lem_11782 (r : X → ℂ) (h : IsCoreArithmeticEqPred2632 C d f) : IsCoreArithmeticEqPred2632 (C.matrix_linear_eventually_lem_2 r) d f := fun l => matrix_linear_eventually_lem_2 r (h l)
theorem core_arithmetic_eq_lem_24842 (h : IsCoreArithmeticEqPred2632 C d f) : IsCoreArithmeticEqPred2632 (C.ext ℂ) d fun p => f p.1 := fun l => ext (h l)
theorem core_arithmetic_le_lem_5796 : IsCoreArithmeticEqPred2632 (C.ext ℂ) 1 fun p => p.2 := fun l => .gen (.inr ⟨l, rfl⟩)
theorem mono (h : IsCoreArithmeticEqPred2632 C d f) (h' : d ≤ e := by norm_num) : IsCoreArithmeticEqPred2632 C e f := fun l => (h l).mono h'
theorem IsAbelianHeightsLePred24 (c : ℂ) : IsCoreArithmeticEqPred2632 C d fun _ => c := fun _ => (MatrixLinearNs2040.const _).mono d.zero_le
theorem artin_galois_lt_lem_750 (h : IsCoreArithmeticEqPred2632 C d f) (h' : ∀ x ∈ C.U, g x = f x) : IsCoreArithmeticEqPred2632 C d g :=
  fun l => (h l).congr fun x hx => congrArg l (h' x hx)
theorem add (h : IsCoreArithmeticEqPred2632 C d f) (h' : IsCoreArithmeticEqPred2632 C d g) : IsCoreArithmeticEqPred2632 C d fun x => f x + g x :=
  fun l => ((h l).add (h' l)).congr fun _ _ => map_add l _ _
theorem matrix_det_eq_zero_lem_2 (h : IsCoreArithmeticEqPred2632 C d f) (c : ℂ) : IsCoreArithmeticEqPred2632 C d fun x => c * f x := fun l => h (l.comp (mul ℝ ℂ c))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem matrix_linear_le_lem_1358 (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (h : IsCoreArithmeticEqPred2632 C d f) (h' : IsCoreArithmeticEqPred2632 C e g) : IsCoreArithmeticEqPred2632 C (d + e) fun x => f x * g x :=
  (linear_recurrence_eq_lem_486 X C).2.2.2.2.2.2 d e f g h h'
theorem self (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (r : X → ℂ) : IsCoreArithmeticEqPred2632 (C.matrix_linear_eventually_lem_2 r) 1 r :=
  ((linear_recurrence_eq_lem_486 X _).2.2.2.1 1 r).2 ⟨.gen (.inl rfl), .gen (.inr (.inl rfl))⟩

end

variable {D : CoreArithmeticNs812 ℂ} {r r' : ℂ → ℂ}

theorem convex_measure_eq_of_bij_lem {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0) (h : ∀ e, L e = w * e) : Function.Bijective L :=
  (funext h : ⇑L = _) ▸ mulLeft_bijective₀ w hw

theorem diff_deriv_eq_lem {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, HasDerivAt r (r' z) z) : ContDiffOn ℝ 1 r U :=
  (DifferentiableOn.contDiffOn (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    hU).restrict_scalars ℝ

theorem deriv_sum_eq_of_coeff_lem (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (hs : ∀ z ∈ D.U, coreArithmeticDef_1614 * coreArithmeticDef_2286 z ≠ 0) (hN : MatrixLinearNs2216 D 10 contDef_64) (h : IsCoreArithmeticEqPred2632 D 2 r)
    (h' : DifferentiableOn ℂ r D.U) : ∃ r', IsCoreArithmeticEqPred2632 D 12 r' ∧ ∀ z ∈ D.U, HasDerivAt r (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * r' z) z :=
  have h1 := fun z hz => h'.hasDerivAt (hN.smooth.1.mem_nhds (x := z) hz)
  ⟨fun z => (coreArithmeticDef_1614 * coreArithmeticDef_2286 z)⁻¹ * deriv r z, fun l => ((linear_recurrence_eq_lem_486 ℂ D).2.1 10 contDef_64 2 _ hN (h l) 1).congr fun z hz => by
    rw [show fderiv ℝ (fun x => l (r x)) z = _ from (l.hasFDerivAt.comp z (h1 z hz).complexToReal_fderiv).fderiv]
    simp [contDef_64, mul_comm], fun z hz => (h1 z hz).congr_deriv (mul_inv_cancel_left₀ (hs z hz) _).symm⟩

theorem matrix_linear_eq_of_submodule_lem (linear_recurrence_eq_lem_500 : DerivStruct2) (hs : ∀ z ∈ D.U, coreArithmeticDef_1614 * coreArithmeticDef_2286 z ≠ 0) (hN : MatrixLinearNs2216 D 20 contDef_64)
    (h : ∀ z ∈ D.U, HasDerivAt r (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * r' z) z) (h' : IsCoreArithmeticEqPred2632 (D.matrix_linear_eventually_lem_2 r) 20 r') : MatrixLinearNs2216 (D.matrix_linear_eventually_lem_2 r) 20 contDef_64 :=
  (linear_recurrence_eq_lem_500.1 ℂ D 20 contDef_64).2.1 r hN (diff_deriv_eq_lem hN.smooth.1 h) fun e => artin_galois_lt_lem_750 (matrix_det_eq_zero_lem_2 h' e) fun z hz => by
    have := hs z hz
    rw [(h z hz).complexToReal_fderiv.fderiv]
    change _ * (_ * e) = _
    generalize coreArithmeticDef_1614 * coreArithmeticDef_2286 z = w at *
    field_simp

theorem matrix_linear_eq_lem_192 (IsNormNormLePred : CoreArithmeticStruct48) (det_le_lem_16 : DerivStruct2) (core_arithmetic_eq_lem_17608 : MonoAbsStruct) (hs : ∀ z ∈ D.U, coreArithmeticDef_1614 * coreArithmeticDef_2286 z ≠ 0) (hN : MatrixLinearNs2216 D 20 contDef_64)
    (hr : ContDiffOn ℝ 1 r D.U) {g : ℂ × ℂ → ℝ} (hg : MatrixLinearNs2040 (D.ext ℂ) 2 g) {c μ A B : ℂ × ℂ → ℂ}
    (hc : ContDiffOn ℝ 1 c {p | p.1 ∈ D.U ∧ 0 < g p}) (hA : IsCoreArithmeticEqPred2632 (D.ext ℂ) 30 A) (hB : IsCoreArithmeticEqPred2632 (D.ext ℂ) 30 B)
    {k : ℕ} (hk : k ≤ 30) {G : Fin k → ℂ × ℂ → ℝ} (hG : ∀ i, MatrixLinearNs2040 (D.ext ℂ) 2 (G i))
    (H : ∀ p : ℂ × ℂ, p.1 ∈ D.U → 0 < g p → μ p ≠ 0 ∧ B p ≠ 0 ∧ (∀ i, |G i p| ≤ 1) ∧ ∃ c' μ' : ℂ × ℂ →L[ℝ] ℂ,
      HasFDerivAt c c' p ∧ HasFDerivAt μ μ' p ∧ ∀ ζ, c' ζ = μ p * (A p * (coreArithmeticDef_1614 * coreArithmeticDef_2286 p.1) * ζ.1 + B p * ζ.2) ∧
        |(μ' ζ / μ p).im| ≤ ∑ i, |fderiv ℝ (G i) p ζ|) (h0 : ∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {C : CoreArithmeticNs812 X}
    {ξ : X → X →L[ℝ] X} {b : ℕ → ℕ} (hC : MatrixLinearNs2216 C 30 ξ) (h : Monotone b ∧ IsFinrankLePred52 (C.sum_prod_mem_of_mvpoly_poly_lem D) b) :
    (Monotone fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11)) ∧
      IsFinrankLePred52 (C.sum_prod_mem_of_mvpoly_poly_lem (D.matrix_linear_eventually_lem_2 r)) fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11) := by
  have h1 := (IsNormNormLePred ℂ ℂ D 20 contDef_64 (by norm_num) hN).2.1
  have h2 := (det_le_lem_16.1 _ _ _ _).2.2 2 g h1.smooth hg ((det_le_lem_16.1 _ _ _ _).1 30 (by norm_num)
    ((IsNormNormLePred _ ℂ _ 20 _ (by norm_num) h1).1 2 g hg).1)
  rw [show {x | x ∈ (D.ext ℂ).U ∧ 0 < g x} = {p | p.1 ∈ D.U ∧ 0 < g p} by simp [CoreArithmeticNs812.ext]] at h2
  have h3 : ∀ {d f}, MatrixLinearNs2040 (D.ext ℂ) d f → MatrixLinearNs2040 ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).core_arithmetic_eq_lem_236 g).G⟩ d f :=
    pull (C := D.ext ℂ) (D := ⟨_, ((D.ext ℂ).core_arithmetic_eq_lem_236 g).G⟩) id (fun _ h => ⟨And.left h, trivial⟩) fun _ h => .inr h
  choose h4 h5 core_arithmetic_eq_lem_23628 c' μ' h7 h_dvd_hyp_98 h_eq_hyp_32 using H
  refine ⟨fun M N e => Nat.mul_le_mul (by gcongr) (h.1 (by gcongr)), core_arithmetic_eq_lem_17608 X C D 1 b ξ _ r g c le_rfl h.1 hC
    hN.smooth hr hg h2 ⟨hc, μ, fun p => (A p * (coreArithmeticDef_1614 * coreArithmeticDef_2286 p.1)) • fst ℝ ℂ ℂ + B p • snd ℝ ℂ ℂ, k, G, hk,
      fun p hp => (h_dvd_hyp_98 p hp.1 hp.2).differentiableAt.differentiableWithinAt,
      fun p hp => ⟨h4 p hp.1 hp.2, fun ζ => (h7 p hp.1 hp.2).fderiv ▸ (h_eq_hyp_32 p hp.1 hp.2 ζ).1⟩,
      fun e => artin_galois_lt_lem_750 (fun l => h3 (add (matrix_det_eq_zero_lem_2 hA e.1) (matrix_det_eq_zero_lem_2 hB e.2) l)) fun p hp => ?_,
      fun i => ⟨h3 ((hG i).mono (by norm_num)), fun p hp => (core_arithmetic_eq_lem_23628 p hp.1 hp.2 i).trans_eq Nat.cast_one.symm⟩,
      fun p hp ζ => (h_dvd_hyp_98 p hp.1 hp.2).fderiv ▸ (h_eq_hyp_32 p hp.1 hp.2 ζ).2⟩ (fun z hz => ⟨(h0 z hz).1, (h0 z hz).2,
      convex_measure_eq_of_bij_lem (mul_ne_zero (h4 (z, _) hz (h0 z hz).1) (h5 (z, _) hz (h0 z hz).1)) fun e => ?_⟩) h.2⟩
  · change _ * (_ * e.1) + _ * e.2 = _
    rw [mul_assoc, mul_inv_cancel_left₀ (hs _ hp.1), mul_comm, mul_comm (B p)]
  · rw [show fderiv ℝ (fun y => c (z, y)) _ = _ from ((h7 (z, _) hz (h0 z hz).1).comp _
      (hasFDerivAt_prodMk_right z (r z))).fderiv]
    simp [(h_eq_hyp_32 _ _ _ _).1, mul_assoc]

theorem up {N x k : ℕ} (hN : 100 ≤ N) (h : x ≤ N ^ (k + 1)) : x ^ 11 + 100 ≤ N ^ ((k + 1) * 11 + 1) := by
  have h1 := Nat.pow_le_pow_left h 11
  have h2 := Nat.le_self_pow (n := (k + 1) * 11) (by omega) N
  rw [← pow_mul] at h1
  rw [pow_succ N]
  nlinarith

theorem norm_le_lem_740 {κ s L L' T' y q e e' w : ℂ} (hκ : ‖κ‖ ≤ 1) (h0 : κ * s ≠ 0) (hL : ‖L‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1)
    (hq : 1 / 2 ≤ ‖q‖) : |((κ * s * (-(2 * q) / (q ^ 2) ^ 2 * -(κ * (L * e' + y * (L' * e) - T' * e))) +
      (q ^ 2)⁻¹ * (κ * (s * w * e))) / (κ * s * (q ^ 2)⁻¹)).im| ≤
      |e'.re| + (|e'.im| + (|(w * e).im| + 4 * (‖L'‖ + ‖T'‖) * ‖e‖)) := by
  have h1 : q ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 := left_ne_zero_of_mul h0
  have h3 := right_ne_zero_of_mul h0
  have h4 := norm_mul_le_of_le hκ (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hL (le_refl ‖e'‖))
    (norm_mul_le_of_le hy (norm_mul_le L' e))) (norm_mul_le T' e))
  generalize κ * (L * e' + y * (L' * e) - T' * e) = x at h4
  have h5 : ‖2 * x / q‖ ≤ 4 * ‖x‖ := by
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith), Complex.norm_ofNat]
    nlinarith [norm_nonneg x]
  rw [show _ / (κ * s * (q ^ 2)⁻¹) = w * e + 2 * x / q by field_simp; ring, Complex.add_im]
  linarith [abs_add_le (w * e).im (2 * x / q).im, Complex.abs_im_le_norm (2 * x / q),
    Complex.norm_le_abs_re_add_abs_im e']

end ConvexMeasureNs1344

open ConvexMeasureNs1344

theorem core_arithmetic_eq_lem_15492 : ConvexMeasureNs1902 → CoreArithmeticNs124 → DiffDerivBijStruct → DerivBijStruct → CoreArithmeticStruct48 → DerivStruct2 → MonoAbsStruct → ConvexMeasureNs1344 := by
  rintro ⟨ideal_zmod_eventually_lem, -⟩ linear_recurrence_eq_lem_486 - coreArithmeticDef_352 IsNormNormLePred det_le_lem_16 core_arithmetic_eq_lem_17608 D ⟨hU, hB, hN, p2, core_arithmetic_ne_zero_lem_70, sumDef_200, lam, h_step_hyp_60558, a, g, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, d1, d2, hg, H⟩
  replace ideal_zmod_eventually_lem := fun z hz => ideal_zmod_eventually_lem z (hU hz)
  have t0 : coreArithmeticDef_1614 ≠ 0 := Complex.two_pi_I_ne_zero
  have hs := fun z hz => mul_ne_zero t0 (ideal_zmod_eventually_lem z hz).1
  have hO := hN.smooth.1
  have convexMeasureDef_642 := fun z hz => left_ne_zero_of_mul_eq_one (H z hz).1
  obtain ⟨Y, MatrixLinearNs1718, WittSubspaceNs1126⟩ := deriv_sum_eq_of_coeff_lem linear_recurrence_eq_lem_486 hs hN witt_subspace_eq_lem_336 d1
  obtain ⟨Λ, h_eq_hyp_8910, h_step_hyp_52258⟩ := deriv_sum_eq_of_coeff_lem linear_recurrence_eq_lem_486 hs hN core_arithmetic_exists_lem_182 d2
  obtain ⟨Λ', h_step_hyp_58764, h_step_hyp_31586⟩ := deriv_sum_eq_of_coeff_lem linear_recurrence_eq_lem_486 hs hN matrix_linear_ne_zero_lem_334 ((d2.inv convexMeasureDef_642).congr fun z hz => eq_inv_of_mul_eq_one_right (H z hz).1)
  have CoreArithmeticNs2740 := fun z hz => (ideal_zmod_eventually_lem z hz).2.2.2.2.1
  have ArtinGaloisNs2232 := fun z hz => (ideal_zmod_eventually_lem z hz).2.2.2.2.2.2.2.1
  obtain ⟨r, hr⟩ : ∃ r, r = fun z => (core_arithmetic_le_lem_14 z - sumDef_200 z) * h_step_hyp_60558 z := ⟨_, rfl⟩
  have abelianHeightsDef_526 : ∀ z ∈ D.U, core_arithmetic_le_lem_14 z = sumDef_200 z + lam z * r z := fun z hz => by
    rw [hr, mul_left_comm, (H z hz).1]; ring
  have r1 := matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 (core_arithmetic_eq_lem_11782 r core_arithmetic_exists_lem_182) (self linear_recurrence_eq_lem_486 r)
  have r2 : IsCoreArithmeticEqPred2632 (D.matrix_linear_eventually_lem_2 r) 3 core_arithmetic_le_lem_14 := artin_galois_lt_lem_750 (add (mono (core_arithmetic_eq_lem_11782 r witt_subspace_eq_lem_336)) r1) abelianHeightsDef_526
  have matrix_linear_le_lem_238 : ∀ z ∈ D.U, HasDerivAt r (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * ((-1 / 12 * (core_arithmetic_le_lem_14 z * core_arithmetic_le_lem_14 z + coreArithmeticDef_14 z) + -1 * Y z) * h_step_hyp_60558 z +
      lam z * r z * Λ' z)) z := fun z hz => (hr ▸ ((ArtinGaloisNs2232 z hz).fun_sub (WittSubspaceNs1126 z hz)).fun_mul (h_step_hyp_31586 z hz) :
    HasDerivAt r _ z).congr_deriv (by rw [sub_eq_of_eq_add' (abelianHeightsDef_526 z hz)]; ring)
  have witt_subspace_eq_lem_2272 : ∀ z ∈ D.U, HasDerivAt (fun z => (coreArithmeticDef_2286 z)⁻¹) (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-1 / 6 * ((coreArithmeticDef_2286 z)⁻¹ * core_arithmetic_le_lem_14 z))) z :=
    fun z hz => ((CoreArithmeticNs2740 z hz).fun_inv (ideal_zmod_eventually_lem z hz).1).congr_deriv (by have := (ideal_zmod_eventually_lem z hz).1; field_simp)
  have MatrixLinearNs996 := (det_le_lem_16.1 _ _ _ _).1 20 (by norm_num) hN
  have WittSubspaceWeightNs10 := matrix_linear_eq_of_submodule_lem det_le_lem_16 hs MatrixLinearNs996 matrix_linear_le_lem_238 (mono (add (mono (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 (add (mono (matrix_det_eq_zero_lem_2 (add (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 r2 r2)
    (mono (core_arithmetic_eq_lem_11782 r p2))) _)) (matrix_det_eq_zero_lem_2 (core_arithmetic_eq_lem_11782 r MatrixLinearNs1718) _)) (core_arithmetic_eq_lem_11782 r matrix_linear_ne_zero_lem_334))) (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 r1 (core_arithmetic_eq_lem_11782 r h_step_hyp_58764))))
  have N2 := matrix_linear_eq_of_submodule_lem det_le_lem_16 (D := D.matrix_linear_eventually_lem_2 r) hs WittSubspaceWeightNs10 witt_subspace_eq_lem_2272 (mono (matrix_det_eq_zero_lem_2 (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 (self linear_recurrence_eq_lem_486 _) (core_arithmetic_eq_lem_11782 _ r2)) _))
  have MatrixLinearNs1366 := matrix_linear_eq_of_submodule_lem det_le_lem_16 (D := (D.matrix_linear_eventually_lem_2 r).matrix_linear_eventually_lem_2 fun z => (coreArithmeticDef_2286 z)⁻¹) (r := id) (r' := fun z => coreArithmeticDef_1614⁻¹ * (coreArithmeticDef_2286 z)⁻¹) hs N2
    (fun z hz => (hasDerivAt_id z).congr_deriv (by rw [← mul_inv, mul_inv_cancel₀ (hs z hz)]))
    (mono (matrix_det_eq_zero_lem_2 (core_arithmetic_eq_lem_11782 _ (self linear_recurrence_eq_lem_486 _)) _))
  have witt_subspace_eq_lem_3180 := self linear_recurrence_eq_lem_486 (C := ((D.matrix_linear_eventually_lem_2 r).matrix_linear_eventually_lem_2 fun z => (coreArithmeticDef_2286 z)⁻¹).matrix_linear_eventually_lem_2 id) coreArithmeticDef_2286
  have witt_subspace_le_lem_560 := matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 witt_subspace_eq_lem_3180 (core_arithmetic_eq_lem_11782 _ (core_arithmetic_eq_lem_11782 _ (core_arithmetic_eq_lem_11782 _ r2)))
  have core_arithmetic_eq_lem_5898 := core_arithmetic_eq_lem_11782 id (self linear_recurrence_eq_lem_486 (C := D.matrix_linear_eventually_lem_2 r) fun z => (coreArithmeticDef_2286 z)⁻¹)
  have val_mem_lem_44 := matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 core_arithmetic_eq_lem_5898 (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 core_arithmetic_eq_lem_5898 core_arithmetic_eq_lem_5898)
  have CoreArithmeticNs3954 : ∀ i (p : ℂ × ℂ), p.1 ∈ D.U → ∀ ζ, fderiv ℝ (fun p : ℂ × ℂ => g i p.1) p ζ = fderiv ℝ (g i) p.1 ζ.1 :=
    fun i p hp ζ => DFunLike.congr_fun (((((linear_recurrence_eq_lem_486 ℂ D).1 hN.smooth ℝ 2 _ (((linear_recurrence_eq_lem_486 ℂ D).2.2.2.2.1 2 _).2
      (hg i))).differentiableOn one_ne_zero).hasFDerivAt (hO.mem_nhds hp)).comp p hasFDerivAt_fst).fderiv ζ
  have F : ∀ {f : ℂ → ℂ} {w} {p : ℂ × ℂ}, HasDerivAt f w p.1 → HasFDerivAt (fun p : ℂ × ℂ => f p.1)
    (w • fst ℝ ℂ ℂ) p := fun h => h.comp_hasFDerivAt _ hasFDerivAt_fst
  have cf : ∀ {f f' : ℂ → ℂ} {G : ℂ × ℂ → Prop}, (∀ z ∈ D.U, HasDerivAt f (f' z) z) →
      ContDiffOn ℝ 1 (fun p : ℂ × ℂ => f p.1) {p | p.1 ∈ D.U ∧ G p} :=
    fun h => (diff_deriv_eq_lem hO h).comp contDiffOn_fst fun _ h => h.1
  have coreArithmeticDef_1410 : ∀ z ∈ D.U, coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (coreArithmeticDef_2286 z * core_arithmetic_le_lem_14 z / 6) = coreArithmeticDef_2286 z * (coreArithmeticDef_1614 * coreArithmeticDef_660 z / 6) := fun z hz => by
    rw [core_arithmetic_le_lem_14, mul_div_cancel₀ _ (ideal_zmod_eventually_lem z hz).1]; ring
  refine ⟨(((D.matrix_linear_eventually_lem_2 r).matrix_linear_eventually_lem_2 fun z => (coreArithmeticDef_2286 z)⁻¹).matrix_linear_eventually_lem_2 id).matrix_linear_eventually_lem_2 coreArithmeticDef_2286, rfl, (det_le_lem_16.1 _ _ _ _).1 30 (by norm_num) (matrix_linear_eq_of_submodule_lem det_le_lem_16
      hs MatrixLinearNs1366 CoreArithmeticNs2740 (mono (artin_galois_lt_lem_750 (matrix_det_eq_zero_lem_2 witt_subspace_le_lem_560 6⁻¹) fun _ _ => div_eq_inv_mul _ _))), mono (core_arithmetic_eq_lem_11782 _ (self linear_recurrence_eq_lem_486 _)),
    mono (artin_galois_lt_lem_750 witt_subspace_le_lem_560 fun z hz => (mul_div_cancel₀ _ (ideal_zmod_eventually_lem z hz).1).symm),
    mono (artin_galois_lt_lem_750 (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 witt_subspace_eq_lem_3180 witt_subspace_eq_lem_3180) (core_arithmetic_eq_lem_11782 _ (core_arithmetic_eq_lem_11782 _ (core_arithmetic_eq_lem_11782 _ (core_arithmetic_eq_lem_11782 _ p2))))) fun z hz => by
      have := (ideal_zmod_eventually_lem z hz).1; rw [coreArithmeticDef_14]; field_simp),
    mono (artin_galois_lt_lem_750 (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 witt_subspace_eq_lem_3180 (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 witt_subspace_eq_lem_3180 witt_subspace_eq_lem_3180)) (core_arithmetic_eq_lem_11782 _ (core_arithmetic_eq_lem_11782 _ (core_arithmetic_eq_lem_11782 _ (core_arithmetic_eq_lem_11782 _ core_arithmetic_ne_zero_lem_70))))) fun z hz => by
      have := (ideal_zmod_eventually_lem z hz).1; rw [coreArithmeticDef_2204]; field_simp),
    artin_galois_lt_lem_750 (core_arithmetic_eq_lem_11782 _ (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 val_mem_lem_44 val_mem_lem_44)) fun z hz => by rw [← (ideal_zmod_eventually_lem z hz).2.1]; ring, fun X _ _ _ C ξ b hb hC hK => ?_⟩
  have hκ : ‖coreArithmeticDef_1614 / 12‖ ≤ 1 := by
    simp [coreArithmeticDef_1614, abs_of_pos Real.pi_pos]
    linarith [Real.pi_le_four]
  have n1 : ∀ {y : ℂ}, 0 < 1 + -1 * (y.re * y.re + y.im * y.im) ↔ ‖y‖ < 1 := fun {y} => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← sq_lt_one_iff₀ (norm_nonneg y)]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hq : ∀ p : ℂ × ℂ, p.1 ∈ D.U → ‖p.2‖ < 1 → 1 / 2 ≤ ‖1 - coreArithmeticDef_1614 / 12 * ((p.1 - a) * coreArithmeticDef_2286 p.1 * lam p.1 * p.2 -
      (p.1 - a) * coreArithmeticDef_2286 p.1 * (core_arithmetic_le_lem_14 p.1 - sumDef_200 p.1))‖ := fun p h1 h2 => by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [sub_eq_of_eq_add' (abelianHeightsDef_526 _ h1), ← mul_assoc, ← mul_sub, norm_one, hr]
    linarith [norm_mul_le_of_le hκ (norm_mul_le_of_le (H _ h1).2.2.2.1 (norm_sub_le_of_le h2.le (H _ h1).2.1.le))]
  have hq' := fun p h1 h2 => norm_pos_iff.1 (one_half_pos.trans_le (hq p h1 h2))
  have L2 := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (CoreArithmeticNs2740 z hz)).fun_mul (h_step_hyp_52258 z hz)
  have MatrixLinearNs352 := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (CoreArithmeticNs2740 z hz)).fun_mul
    ((ArtinGaloisNs2232 z hz).fun_sub (WittSubspaceNs1126 z hz))
  have y2 := add (mono (core_arithmetic_eq_lem_24842 witt_subspace_eq_lem_336)) (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 (core_arithmetic_eq_lem_24842 core_arithmetic_exists_lem_182) core_arithmetic_le_lem_5796)
  have K1 := matrix_linear_eq_lem_192 IsNormNormLePred det_le_lem_16 core_arithmetic_eq_lem_17608 hs MatrixLinearNs996 (diff_deriv_eq_lem hO matrix_linear_le_lem_238) (g := fun p => 1 + -1 * (p.2.re * p.2.re + p.2.im * p.2.im))
    (((MatrixLinearNs2040.const 1).mono zero_le_two).add ((MatrixLinearNs2040.const _).mul (((core_arithmetic_le_lem_5796 Complex.reCLM).mul
      (core_arithmetic_le_lem_5796 Complex.reCLM)).add ((core_arithmetic_le_lem_5796 Complex.imCLM).mul (core_arithmetic_le_lem_5796 Complex.imCLM)))))
    (μ := fun p => coreArithmeticDef_1614 / 12 * coreArithmeticDef_2286 p.1 * ((1 - coreArithmeticDef_1614 / 12 * ((p.1 - a) * coreArithmeticDef_2286 p.1 * lam p.1 * p.2 -
      (p.1 - a) * coreArithmeticDef_2286 p.1 * (core_arithmetic_le_lem_14 p.1 - sumDef_200 p.1))) ^ 2)⁻¹)
    ((((contDiffOn_const (c := coreArithmeticDef_1614 / 12)).mul (cf CoreArithmeticNs2740)).mul (((cf WittSubspaceNs1126).add ((cf h_step_hyp_52258).mul contDiffOn_snd)).sub
      (cf ArtinGaloisNs2232))).mul ((contDiffOn_const.sub (contDiffOn_const.mul (((cf L2).mul contDiffOn_snd).sub
        (cf MatrixLinearNs352)))).inv fun p hp => hq' p hp.1 (n1.1 hp.2)))
    (add (add (mono (core_arithmetic_eq_lem_24842 MatrixLinearNs1718)) (mono (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 (core_arithmetic_eq_lem_24842 h_eq_hyp_8910) core_arithmetic_le_lem_5796)))
      (mono (matrix_det_eq_zero_lem_2 (add (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 y2 y2) (mono (core_arithmetic_eq_lem_24842 p2))) 12⁻¹))) (mono (core_arithmetic_eq_lem_24842 core_arithmetic_exists_lem_182)) (k := 5) (by norm_num)
    (G := Fin.cons (Complex.reCLM.comp (snd ℝ ℂ ℂ)) (Fin.cons (Complex.imCLM.comp (snd ℝ ℂ ℂ)) fun i p => g i p.1))
    (Fin.cases (mono core_arithmetic_le_lem_5796 one_le_two Complex.reCLM) (Fin.cases (mono core_arithmetic_le_lem_5796 one_le_two Complex.imCLM)
      fun i => ext (hg i)))
    (fun p h1 h2 => by
      have h3 := n1.1 h2
      have h4 := hq' p h1 h3
      have h5 := mul_ne_zero (div_ne_zero t0 (by norm_num : (12 : ℂ) ≠ 0)) (ideal_zmod_eventually_lem _ h1).1
      have core_arithmetic_eq_lem_23628 := ((((F (L2 _ h1)).fun_mul hasFDerivAt_snd).fun_sub (F (MatrixLinearNs352 _ h1))).const_mul (coreArithmeticDef_1614 / 12)).const_sub 1
      have h7 := (F (CoreArithmeticNs2740 _ h1)).const_mul (coreArithmeticDef_1614 / 12)
      have h_dvd_hyp_98 := (hasDerivAt_inv h4).comp_hasFDerivAt p core_arithmetic_eq_lem_23628
      have h_eq_hyp_32 := (HasDerivAt.fun_inv (c := fun x => x ^ 2) (hasDerivAt_pow 2 _)
        (pow_ne_zero 2 h4)).comp_hasFDerivAt p core_arithmetic_eq_lem_23628
      have h_step_hyp_48100 := (h7.fun_mul (((F (WittSubspaceNs1126 _ h1)).fun_add ((F (h_step_hyp_52258 _ h1)).fun_mul hasFDerivAt_snd)).fun_sub
        (F (ArtinGaloisNs2232 _ h1)))).fun_mul h_dvd_hyp_98
      refine ⟨mul_ne_zero h5 (inv_ne_zero (pow_ne_zero 2 h4)), convexMeasureDef_642 _ h1, Fin.cases
        ((Complex.abs_re_le_norm _).trans h3.le) (Fin.cases ((Complex.abs_im_le_norm _).trans h3.le)
          (H _ h1).2.2.1), _, _, h_step_hyp_48100, (h7.fun_mul h_eq_hyp_32 :), fun ζ => ⟨?_, ?_⟩⟩
      · simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, coe_fst', coe_snd',
          Function.comp_apply]
        generalize hQ : (1 : ℂ) - coreArithmeticDef_1614 / 12 * _ = Q at h4
        rw [show Q⁻¹ = Q * (Q ^ 2)⁻¹ by field_simp]
        generalize (Q ^ 2)⁻¹ = W
        rw [← hQ]
        ring
      · rw [← (L2 _ h1).deriv, ← (MatrixLinearNs352 _ h1).deriv, coreArithmeticDef_1410 _ h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, CoreArithmeticNs3954 _ p h1, ContinuousLinearMap.fderiv, Nat.add_one_sub_one,
          pow_one, Nat.cast_ofNat]
        exact (norm_le_lem_740 hκ h5 (H _ h1).2.2.2.1 h3.le (hq p h1 h3)).trans
          (add_le_add_right (add_le_add_right ((H _ h1).2.2.2.2 ζ.1) _) _))
    (fun z hz => ⟨n1.2 (hr ▸ (H z hz).2.1), by simp only [← abelianHeightsDef_526 z hz, sub_self, mul_zero, zero_mul]⟩) hC
    ⟨fun _ _ h => hb (Nat.add_le_add_right h 100), hB X C b hC.smooth hb hK⟩
  have K2 := matrix_linear_eq_lem_192 IsNormNormLePred det_le_lem_16 core_arithmetic_eq_lem_17608 (D := D.matrix_linear_eventually_lem_2 r) hs WittSubspaceWeightNs10 (diff_deriv_eq_lem hO witt_subspace_eq_lem_2272) ((MatrixLinearNs2040.const 1).mono zero_le_two)
    (μ := fun p => coreArithmeticDef_2286 p.1) ((contDiffOn_snd.mul (cf CoreArithmeticNs2740)).sub (contDiffOn_const (c := 1)))
    (mono (matrix_det_eq_zero_lem_2 (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 core_arithmetic_le_lem_5796 (core_arithmetic_eq_lem_24842 r2)) 6⁻¹)) (IsAbelianHeightsLePred24 1) (by norm_num) (fun i => ext (matrix_linear_eventually_lem_2 r (hg i)))
    (fun p h1 _ => ⟨(ideal_zmod_eventually_lem _ h1).1, one_ne_zero, (H _ h1).2.2.1, _, _,
      (hasFDerivAt_snd.fun_mul (F (CoreArithmeticNs2740 _ h1))).sub_const 1, F (CoreArithmeticNs2740 _ h1), fun ζ => ⟨by simp; ring, by
        simp only [CoreArithmeticNs3954 _ p h1, coreArithmeticDef_1410 _ h1, smul_apply, smul_eq_mul, mul_assoc (coreArithmeticDef_2286 _), mul_div_cancel_left₀ _ (ideal_zmod_eventually_lem _ h1).1]
        exact (le_add_of_nonneg_right (by positivity)).trans ((H _ h1).2.2.2.2 ζ.1)⟩⟩)
    (fun z hz => ⟨one_pos, sub_eq_zero.2 (inv_mul_cancel₀ (ideal_zmod_eventually_lem z hz).1)⟩) hC K1
  have PolynomialRingsNs1298 := matrix_linear_eq_lem_192 IsNormNormLePred det_le_lem_16 core_arithmetic_eq_lem_17608 (D := (D.matrix_linear_eventually_lem_2 r).matrix_linear_eventually_lem_2 fun z => (coreArithmeticDef_2286 z)⁻¹) hs N2 contDiffOn_id
    ((MatrixLinearNs2040.const 1).mono zero_le_two) (μ := fun _ => 1) (contDiffOn_snd.sub contDiffOn_fst)
    (mono (matrix_det_eq_zero_lem_2 (core_arithmetic_eq_lem_24842 (self linear_recurrence_eq_lem_486 _)) (-coreArithmeticDef_1614⁻¹))) (IsAbelianHeightsLePred24 1) (G := Fin.elim0) (Nat.zero_le _) (fun i => i.elim0)
    (fun p h1 _ => ⟨one_ne_zero, one_ne_zero, fun i => i.elim0, _, _, hasFDerivAt_snd.fun_sub hasFDerivAt_fst,
      hasFDerivAt_const _ _, fun ζ => ⟨by
        rw [neg_mul, neg_mul, ← mul_inv, inv_mul_cancel₀ (hs _ h1)]; simp [neg_add_eq_sub], by simp⟩⟩)
    (fun z _ => ⟨one_pos, sub_self z⟩) hC K2
  have MatrixLinearNs2844 := (coreArithmeticDef_352 _ _ _ 2 ((IsNormNormLePred X ℂ C 30 ξ (by norm_num) hC).2.2 _ _ ((det_le_lem_16.1 _ _ _ _).1 30 (by norm_num)
    MatrixLinearNs1366)).1.smooth).1 (fun p => coreArithmeticDef_2286 p.2) _ ((diff_deriv_eq_lem hO CoreArithmeticNs2740).comp contDiffOn_snd fun _ h => h.2)
    (add (matrix_linear_le_lem_1358 linear_recurrence_eq_lem_486 (core_arithmetic_eq_lem_24842 (f := fun p : X × ℂ => (coreArithmeticDef_2286 p.2)⁻¹) fun l => pull (D := C.sum_prod_mem_of_mvpoly_poly_lem _) Prod.snd (fun _ h => h.2) (fun g h => .inr ⟨g, h, rfl⟩)
      (core_arithmetic_eq_lem_5898 l)) core_arithmetic_le_lem_5796)
      (IsAbelianHeightsLePred24 (-1))) (fun p hp => ⟨add_neg_eq_zero.2 (inv_mul_cancel₀ (ideal_zmod_eventually_lem _ hp.2).1),
        convex_measure_eq_of_bij_lem (inv_ne_zero (ideal_zmod_eventually_lem _ hp.2).1) fun e => DFunLike.congr_fun (((hasDerivAt_id' _).const_mul
          (coreArithmeticDef_2286 p.2)⁻¹).add_const (-1)).complexToReal_fderiv.fderiv e |>.trans (by simp)⟩) PolynomialRingsNs1298.2
  rw [show ∀ D : CoreArithmeticNs812 ℂ, C.sum_prod_mem_of_mvpoly_poly_lem (D.matrix_linear_eventually_lem_2 coreArithmeticDef_2286) = (C.sum_prod_mem_of_mvpoly_poly_lem D).matrix_linear_eventually_lem_2 fun p => coreArithmeticDef_2286 p.2 from fun D => congrArg (CoreArithmeticNs812.mk _)
    (Set.ext fun h => by simp [CoreArithmeticNs812.matrix_linear_eventually_lem_2, CoreArithmeticNs812.sum_prod_mem_of_mvpoly_poly_lem, or_left_comm])]
  refine fun M W _ _ _ h V _ _ _ F hF Z IsConvexMeasureExistsPred82 => (MatrixLinearNs2844 M W h V F hF Z IsConvexMeasureExistsPred82).trans ?_
  have e0 : 100 ≤ M + 100 := by omega
  have e1 : M + 2 + 2 + 30 ≤ (M + 100) ^ (0 + 1) := by simp
  have e2 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (ConvexMeasureNs1344.up e0 e1)
  have matrix_linear_eq_lem_9940 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (ConvexMeasureNs1344.up e0 e2)
  simp only [one_mul, ← mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) matrix_linear_eq_lem_9940) 4).trans ?_)
    (hb ((ConvexMeasureNs1344.up e0 matrix_linear_eq_lem_9940).trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
  rw [← pow_add, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by norm_num)

end MatrixLinearNs610.K
