module
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix33

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

theorem aux_lem_19906 (d : ℕ) : AuxNs6355 d (0 : aux_sym_765 g) :=
  ⟨0, fun x => by
    show (0 : ℂ) = _
    simp⟩

theorem AuxNs6355.add {d : ℕ} {F G : aux_sym_765 g} (hF : AuxNs6355 d F) (hG : AuxNs6355 d G) :
    AuxNs6355 d (F + G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ + f' τ, fun x => ?_⟩
  show F.1 x + G.1 x = _
  rw [hf, hf']
  ring

theorem AuxNs6355.mul {d e : ℕ} {F G : aux_sym_765 g} (hF : AuxNs6355 d F) (hG : AuxNs6355 e G) :
    AuxNs6355 (d + e) (F * G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ * f' τ, fun x => ?_⟩
  show F.1 x * G.1 x = _
  rw [hf, hf', pow_add]
  ring

theorem AuxNs6355.smul {d : ℕ} {F : aux_sym_765 g} (hF : AuxNs6355 d F) (c : ℂ) :
    AuxNs6355 d (c • F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => c * f τ, fun x => ?_⟩
  show c * F.1 x = _
  rw [hf]
  ring

theorem alg_hom_complex_lem_23 (c : ℂ) : AuxNs6355 0 (algebraMap ℂ (aux_sym_765 g) c) := by
  refine ⟨fun _ => c, fun x => ?_⟩
  show c = _
  rw [pow_zero, one_mul]

theorem aux_lem_24733 : AuxNs6355 1 (auxDef_13853 g) := by
  refine ⟨fun _ => 1, fun x => ?_⟩
  show x.1 none = _
  rw [pow_one, mul_one]

theorem aux_lem_8698 (M : ℕ) (c : aux_sym_10374 g M) : AuxNs6355 1 (aux_sym_3115 M c) := by
  refine ⟨fun τ => matrixComplexDef_138 M τ c, fun x => ?_⟩
  rw [aux_eq_lem_710, pow_one]

theorem aux_lem_27246 (M : ℕ) (E : Fin g → aux_sym_10374 g M) :
    AuxNs6355 (g + 2) (matrixDetDef_33 M E) := by
  exact ⟨fun τ => matrixDetComplexDef_47 M τ E, aux_eq_lem_9482 M E⟩

private def auxDef_11240 (κ : ℂ) : optionDef_95 g → ℂ := fun o => o.elim κ fun _ => 1

private theorem eq_of_complex_lem_711 {d : ℕ} {F : aux_sym_765 g} (hF : AuxNs6355 d F) (κ : ℂ) {z : optionDef_95 g → ℂ}
    (hz : z ∈ aux_sym_1936 g) :
    AuxNs6910.aux_sym_383 F (auxDef_11240 κ * z) = κ ^ d * AuxNs6910.aux_sym_383 F z := by
  obtain ⟨f, hf⟩ := hF
  have hm : matrixDef_67 (auxDef_11240 κ * z) = matrixDef_67 z := by
    simp [matrixDef_67, auxDef_11240]
  have hz' : auxDef_11240 κ * z ∈ aux_sym_1936 g := by
    show AuxNs1421 (matrixDef_67 (auxDef_11240 κ * z))
    rw [hm]
    exact hz
  rw [AuxNs6910.aux_eq_lem_12587 F ⟨_, hz'⟩ |>.trans (hf _), AuxNs6910.aux_eq_lem_12587 F ⟨_, hz⟩ |>.trans (hf _)]
  simp only [hm, Pi.mul_apply, auxDef_11240, Option.elim_none, mul_pow]
  ring

private theorem of_complex_lem_611 {d : ℕ} {F : aux_sym_765 g} (hF : AuxNs6355 d F) {κ : ℂ} (hκ : κ ≠ 0)
    (x y : aux_sym_1936 g) (hxy : ∀ o, x.1 o = auxDef_11240 κ o * y.1 o) (t : optionDef_95 g) :
    (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) F).1 x =
      κ ^ d * ((auxDef_11240 κ t)⁻¹ * (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) F).1 y) := by
  classical
  have hw : auxDef_11240 κ t ≠ 0 := by
    cases t with
    | none => exact hκ
    | some p => exact one_ne_zero
  set v : optionDef_95 g → ℂ := (auxDef_11240 κ t)⁻¹ • Pi.single t 1 with h_step_46596
  have h_step_39849 : ∀ u : ℂ, x.1 + u • Pi.single t 1 = auxDef_11240 κ * (y.1 + u • v) := by
    intro u
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, h_step_46596, smul_eq_mul, hxy o]
    by_cases ho : o = t
    · subst ho
      simp only [Pi.single_eq_same]
      field_simp
    · simp [Pi.single_eq_of_ne ho]
  have hl : HasDerivAt (fun u : ℂ => y.1 + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y.1
  have hE : HasFDerivAt (AuxNs6910.aux_sym_383 F) (fderiv ℂ (AuxNs6910.aux_sym_383 F) y.1) (y.1 + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]
    exact (AuxNs6910.complex_deriv_lem_153 F y.2).hasFDerivAt
  have h1 := (hE.comp_hasDerivAt (0 : ℂ) hl).const_mul (κ ^ d)
  have hU : (fun u : ℂ => y.1 + u • v) ⁻¹' (aux_sym_1936 g : Set (optionDef_95 g → ℂ)) ∈ nhds (0 : ℂ) := by
    refine hl.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul, add_zero]
    exact (aux_sym_1936 g).isOpen.mem_nhds y.2
  refine AuxNs6910.eq_of_complex_deriv_lem_18 _ F (F := AuxNs6910.aux_sym_383 F)
    (fun z => (AuxNs6910.aux_eq_lem_12587 F z).symm) x ?_
  rw [AuxNs6910.aux_eq_lem_3718]
  have aux_sym_1515 : fderiv ℂ (AuxNs6910.aux_sym_383 F) y.1 v =
      (auxDef_11240 κ t)⁻¹ * fderiv ℂ (AuxNs6910.aux_sym_383 F) y.1 (Pi.single t 1) := by
    rw [h_step_46596, map_smul, smul_eq_mul]
  rw [← aux_sym_1515]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU] with u hu
  simp only [Function.comp_apply]
  rw [h_step_39849 u, eq_of_complex_lem_711 hF κ hu]

private theorem sum_eq_of_complex_lem_6 {F : optionDef_95 g → aux_sym_765 g} {d : optionDef_95 g → ℕ}
    (h : ∀ s, AuxNs6355 (d s) (F s)) {κ : ℂ} (hκ : κ ≠ 0) (x y : aux_sym_1936 g)
    (hxy : ∀ o, x.1 o = auxDef_11240 κ o * y.1 o) :
    (AuxNs6910.aux_sym_343 F).1 x = κ ^ (∑ s, d s) * κ⁻¹ * (AuxNs6910.aux_sym_343 F).1 y := by
  have aux_sym_1515 : ∀ z : aux_sym_1936 g, (AuxNs6910.aux_sym_343 F).1 z =
      (Matrix.of fun s t => (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (F s)).1 z).det := fun z =>
    (RingHom.map_det (AuxNs6910.aux_sym_42 z).toRingHom _).trans rfl
  have hA : (Matrix.of fun s t => (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (F s)).1 x) =
      Matrix.of fun s t => κ ^ d s * (Matrix.of fun s t => (auxDef_11240 κ t)⁻¹ *
        (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (F s)).1 y) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, of_complex_lem_611 (h s) hκ x y hxy t]
  have hB := Matrix.det_mul_row (fun t => (auxDef_11240 κ t)⁻¹)
    (Matrix.of fun s t => (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (F s)).1 y)
  simp only [Matrix.of_apply] at hB
  rw [aux_sym_1515, aux_sym_1515, hA, Matrix.det_mul_column, hB, Finset.prod_pow_eq_pow_sum, Fintype.prod_option]
  simp [auxDef_11240]
  ring

theorem sum_lem_158 {F : optionDef_95 g → aux_sym_765 g} {d : optionDef_95 g → ℕ}
    (h : ∀ s, AuxNs6355 (d s) (F s)) : AuxNs6355 (∑ s, d s + 2 * g + 2) (cardDef_99 F) := by
  classical
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (auxDef_8359 g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  refine ⟨fun τ => if hτ : ∃ y : aux_sym_1936 g, matrixDef_67 y.1 = τ ∧ y.1 none = 1 then
    ((2 * Real.pi * I) ^ Fintype.card (auxDef_8359 g))⁻¹ * (AuxNs6910.aux_sym_343 F).1 hτ.choose else 0,
    fun x => ?_⟩
  have hx : AuxNs1421 (matrixDef_67 x.1) := x.2
  have aux_sym_6589 : ∀ G : aux_sym_765 g, G.1 x = AuxNs6910.aux_sym_42 x G := fun _ => rfl
  have hκ : AuxNs6910.aux_sym_42 x (auxDef_13853 g) = x.1 none := rfl
  rw [aux_sym_6589, cardDef_99, map_smul, map_mul, map_pow, hκ, ← aux_sym_6589, smul_eq_mul]
  by_cases h0 : x.1 none = 0
  · rw [h0, zero_pow (by omega), zero_pow (by omega)]
    simp
  have hτ : ∃ y : aux_sym_1936 g, matrixDef_67 y.1 = matrixDef_67 x.1 ∧ y.1 none = 1 := eq_of_matrix_complex_lem_290 hx 1
  dsimp only
  simp only [hτ, ↓reduceDIte]
  obtain ⟨hy, hy1⟩ := hτ.choose_spec
  rw [sum_eq_of_complex_lem_6 h h0 x hτ.choose fun o => ?_]
  · rw [show 2 * g + 3 = 2 * g + 2 + 1 by ring, pow_succ, add_assoc, pow_add]
    field_simp
    ring
  cases o with
  | none => simp [hy1, auxDef_11240]
  | some p =>
    have := congrFun (aux_injective_lem_379 hy) p
    show x.1 (some p) = 1 * _
    rw [one_mul]
    exact this.symm

theorem eq_zero_of_finset_sum_lem_5 {D : ℕ} {G : ℕ → aux_sym_765 g} (h : ∀ d, AuxNs6355 d (G d))
    (hs : ∑ d ∈ Finset.range D, G d = 0) : ∀ d < D, G d = 0 := by
  classical
  choose f hf using h
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hx : AuxNs1421 (matrixDef_67 x.1) := x.2
  have hP : ∀ κ : ℂ, (∑ e ∈ Finset.range D, Polynomial.C (f e (matrixDef_67 x.1)) * Polynomial.X ^ e).eval κ =
      (0 : Polynomial ℂ).eval κ := by
    intro κ
    obtain ⟨z, hz, h_step_54131⟩ := eq_of_matrix_complex_lem_290 hx κ
    have aux_sym_2965 := congrArg (fun F : aux_sym_765 g => AuxNs6910.aux_sym_42 z F) hs
    simp only [map_sum, map_zero] at aux_sym_2965
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, ← aux_sym_2965]
    refine Finset.sum_congr rfl fun e _ => ?_
    show _ = (G e).1 z
    rw [hf e z, hz, h_step_54131]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hP0 := Polynomial.funext hP
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) hP0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hd, ite_true] at hc
  rw [hf d x, hc, mul_zero]
  rfl

end aux_sym_5167.aux_sym_6953
