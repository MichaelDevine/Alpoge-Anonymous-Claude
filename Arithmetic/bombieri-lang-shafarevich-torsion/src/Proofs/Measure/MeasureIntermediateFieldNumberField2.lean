module

public import Proofs.NumberField.NumberFieldKaehlerMvpoly2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationMem
public import Proofs.Measure.MeasureIntermediateFieldDerivationEq
public import Proofs.Measure.MeasureIntermediateFieldMvpoly2
public import Proofs.Measure.MeasureMvpolyRingHom3
public import Proofs.Measure.MeasurableMeasureComplexEqZero
public import Proofs.Matrix.MatrixComplexContinuousLe2
public import Proofs.Measure.MeasureIntegrableIntegralLe11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory Filter Topology MeasureIntermediateFieldNs3

private def matrixComplexDerivDef_2 {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun s t => Fin.cases (h s z) (fun j => fderiv ℂ (h s) z (Pi.single j 1)) t

private theorem det_of_complex_deriv_lem {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (q : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) (hh : ∀ s, DifferentiableAt ℂ (h s) z)
    (hq : DifferentiableAt ℂ q z) (aux_sym_2439 : q z ≠ 0) :
    (matrixComplexDerivDef_2 (fun s w => h s w / q w) z).det =
      (matrixComplexDerivDef_2 h z).det / q z ^ (g + 1) := by
  classical
  set U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun a t =>
    if a = t then 1 else if a = 0 then
      Fin.cases (0 : ℂ) (fun j => -fderiv ℂ q z (Pi.single j 1) / q z) t else 0 with hU
  have h_step_17504 : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hU]
    · intro a t aux_sym_7163
      have aux_sym_8036 : a ≠ t := fun h => lt_irrefl _ (h ▸ aux_sym_7163)
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact Fin.not_lt_zero _ aux_sym_7163
      simp [hU, aux_sym_8036, ha0]
  have hderiv : ∀ s (v : Fin g → ℂ), fderiv ℂ (fun w => h s w / q w) z v =
      fderiv ℂ (h s) z v / q z - h s z * fderiv ℂ q z v / q z ^ 2 := by
    intro s v
    have hinv := (hasFDerivAt_inv aux_sym_2439).comp z hq.hasFDerivAt
    have hm := (hh s).hasFDerivAt.mul hinv
    have h_step_55675 : (fun w => h s w / q w) = fun w => h s w * ((fun x => x⁻¹) ∘ q) w := by
      funext w; simp [div_eq_mul_inv]
    rw [h_step_55675, show (fun w => h s w * ((fun x => x⁻¹) ∘ q) w) = h s * ((fun x => x⁻¹) ∘ q) from rfl,
      hm.fderiv]
    simp [ContinuousLinearMap.comp_apply]
    field_simp
    ring
  have h_step_47478 : matrixComplexDerivDef_2 (fun s w => h s w / q w) z =
      (q z)⁻¹ • (matrixComplexDerivDef_2 h z * U) := by
    ext s t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [matrixComplexDerivDef_2, Matrix.mul_apply, hU, div_eq_mul_inv, mul_comm]
    · simp only [matrixComplexDerivDef_2, Matrix.of_apply, Fin.cases_succ, Matrix.smul_apply,
        Matrix.mul_apply, hderiv, smul_eq_mul]
      rw [Fin.sum_univ_succ]
      simp [hU, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, Fin.succ_inj]
      field_simp
      ring
  rw [h_step_47478, Matrix.det_smul, Matrix.det_mul, h_step_17504, Fintype.card_fin, mul_one, inv_pow,
    eq_div_iff (pow_ne_zero _ aux_sym_2439), mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ aux_sym_2439),
    one_mul]

private theorem det_option_of_matrix_lem {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (e : Fin (g + 1) → aux_sym_10374 g M) :
    matrixDetComplexDef_71 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) =
      (matrixComplexDerivDef_2 (fun s w => aux_sym_3667 M τ w (e s)) z).det := by
  rw [← Matrix.det_reindex_self (_root_.finSuccEquiv g) (matrixComplexDerivDef_2 _ z), matrixDetComplexDef_71]
  congr 1
  ext s t
  cases s <;> cases t <;> simp [matrixComplexDerivDef_2, Matrix.reindex_apply]

private theorem matrix_det_eq_lem_89 {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (z : Fin g → ℂ) :
    (matrixComplexDerivDef_2 h z).det = ∑ k : Fin (g + 1), (-1) ^ (k : ℕ) * h k z *
      (Matrix.of fun j l : Fin g => fderiv ℂ (h (k.succAbove j)) z (Pi.single l 1)).det := by
  rw [matrixComplexDerivDef_2, Matrix.det_succ_column_zero]
  rfl

private theorem ne_zero_of_number_field_lem_12 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] (m : AuxNs1953 L K g) : m.kaehlerAlgHomCoeffDef L K ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    m.isTranscendenceBasis.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) :=
    charZero_of_injective_algebraMap (algebraMap L _).injective
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, aux_sym_2720⟩ := aux_lem_10977 aux_lem_1769
    aux_lem_26021 L K g (fun j => (m.coord j : K)) ⟨m.isTranscendenceBasis, hsep⟩
  have hb := AuxNs1508.aux_ne_zero_lem_671 (Module.Basis.mk hli aux_sym_2720.ge)
  rw [Module.Basis.coe_mk] at hb
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  simp only [AuxNs1953.kaehlerAlgHomCoeffDef, Algebra.algebraMap_self, RingHom.id_apply]
  exact smul_ne_zero hc hb

theorem aux_lem_26002 : numberFieldMvpolyMatrixDef_26 := by
  intro g M hM τ hτ L _ _ i y κ hθ hκ F _ _ ρ hρ m₀ h_step_51422 b e V hyb hW
  have h_step_6393 := aux_lem_11528 aux_lem_15788 aux_lem_19742
  have hS : AuxNs1802 i τ ρ := ⟨hρ, fun c =>
    differentiableOn_univ.1 (aux_lem_15788 g M τ hτ c).differentiableOn,
    fun Q hQ => h_step_6393 g M τ hτ L i Q hQ⟩
  have hdiff : ∀ c, Differentiable ℂ fun z => aux_sym_3667 M τ z c := hS.differentiable
  set c₀ := aux_sym_5276 (g := g) hM with hc₀
  set r : Fin (g + 1) → intermediateFieldMvpolyAlgHomDef_5 hM ρ := fun j => auxDef_13540 hM ρ (e j) with hr
  set aux_sym_6061 : Fin (g + 1) → intermediateFieldMvpolyAlgHomDef_5 hM ρ :=
    fun k => algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) ((-1 : L) ^ (k : ℕ)) with h_step_6362
  have h_step_8850 := fun k : Fin (g + 1) => aux_lem_4865 aux_lem_15788 h_step_6393 g M hM τ hτ
    L i F ρ hρ m₀ (fun j => r (k.succAbove j))
  choose J aux_sym_5952 h_step_35811 using h_step_8850
  have hω : (∑ k, aux_sym_6061 k * r k * J k) = V * algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2) := by
    apply smul_left_injective (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (ne_zero_of_number_field_lem_12 m₀)
    show (∑ k, aux_sym_6061 k * r k * J k) • m₀.kaehlerAlgHomCoeffDef L _ =
      (V * algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2)) • m₀.kaehlerAlgHomCoeffDef L _
    rw [mul_smul, ← hW, kaehlerSumDef, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [aux_sym_5952 k, smul_smul]
    simp [h_step_6362, hr]
  have h_step_54337 : ρ (X c₀) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := aux_lem_32920 g M τ hτ c₀
    have h1 := eq_zero_of_mvpoly_complex_lem_7 hρ h0 z
    simp [auxDef_7016, mvpolyMatrixRingHomDef_3] at h1
    exact hz h1
  have h_step_28292 : ∀ c, ∀ᶠ z in measureComplexFilterDef g, ∀ᶠ w in 𝓝 z,
      aux_sym_3667 M τ w c₀ ≠ 0 ∧
        matrixRingHomComplexDef_15 i τ (auxDef_13540 hM ρ c) w = aux_sym_3667 M τ w c / aux_sym_3667 M τ w c₀ := by
    intro c
    have h1 := eventually_ne_zero_of_mvpoly_lem hS h_step_54337 (P := X c) (k := ((auxDef_13540 hM ρ c : _) : F)) rfl
    filter_upwards [eventually_nhds_of_complex_lem_8 h1] with z hz
    filter_upwards [hz] with w hw
    simpa [auxDef_7016, mvpolyMatrixRingHomDef_3] using hw
  have h_step_42753 : ∀ k, ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ (aux_sym_6061 k) z = (-1) ^ (k : ℕ) := by
    intro k
    filter_upwards [alg_hom_eventually_eq_lem_4 (hM := hM) hS ((-1 : L) ^ (k : ℕ))] with z hz
    rw [h_step_6362]
    simpa using hz
  have hopen : ∀ᶠ z in measureComplexFilterDef g,
      (∀ k, ∀ᶠ w in 𝓝 z, aux_sym_3667 M τ w c₀ ≠ 0 ∧
        matrixRingHomComplexDef_15 i τ (r k) w = aux_sym_3667 M τ w (e k) / aux_sym_3667 M τ w c₀) ∧
      (∀ k, matrixRingHomComplexDef_15 i τ (aux_sym_6061 k) z = (-1) ^ (k : ℕ)) ∧
      (∀ k, matrixRingHomComplexDef_15 i τ (aux_sym_6061 k * r k * J k) z =
        matrixRingHomComplexDef_15 i τ (aux_sym_6061 k * r k) z * matrixRingHomComplexDef_15 i τ (J k) z) ∧
      (∀ k, matrixRingHomComplexDef_15 i τ (aux_sym_6061 k * r k) z = matrixRingHomComplexDef_15 i τ (aux_sym_6061 k) z * matrixRingHomComplexDef_15 i τ (r k) z) ∧
      matrixRingHomComplexDef_15 i τ (∑ k, aux_sym_6061 k * r k * J k) z = ∑ k, matrixRingHomComplexDef_15 i τ (aux_sym_6061 k * r k * J k) z ∧
      matrixRingHomComplexDef_15 i τ (V * algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2)) z =
        matrixRingHomComplexDef_15 i τ V z * matrixRingHomComplexDef_15 i τ (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2)) z ∧
      matrixRingHomComplexDef_15 i τ (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2)) z = i (y b ^ 2) := by
    refine (eventually_all.2 fun k => h_step_28292 (e k)).and ((eventually_all.2 h_step_42753).and
      ((eventually_all.2 fun k => eventually_eq_lem_32 hS (aux_sym_6061 k * r k) (J k)).and
      ((eventually_all.2 fun k => eventually_eq_lem_32 hS (aux_sym_6061 k) (r k)).and
      ((eventually_sum_eq_of_finset_lem_4 hS Finset.univ fun k => aux_sym_6061 k * r k * J k).and
      ((eventually_eq_lem_32 hS V _).and (alg_hom_eventually_eq_lem_4 hS _))))))
  filter_upwards [of_complex_eventually_lem_4 hopen, h_step_51422, ae_all_iff.2 h_step_35811] with z hz h_step_24935 h_step_15536
  obtain ⟨h_step_28515, aux_sym_2965, hm1, aux_sym_3668, hsum, h_step_6005, hya⟩ := hz
  have h_step_53505 := fun k => (h_step_28515 k).self_of_nhds
  have aux_sym_2439 : aux_sym_3667 M τ z c₀ ≠ 0 := (h_step_53505 0).1
  have aux_sym_2511 : ∀ k (v : Fin g → ℂ), fderiv ℂ (matrixRingHomComplexDef_15 i τ (r k)) z v =
      fderiv ℂ (fun w => aux_sym_3667 M τ w (e k) / aux_sym_3667 M τ w c₀) z v := by
    intro k v
    rw [Filter.EventuallyEq.fderiv_eq ((h_step_28515 k).mono fun w hw => hw.2)]
  have h_step_2030 : matrixRingHomComplexDef_15 i τ V z * i (y b) ^ 2 * (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) =
      matrixDetComplexDef_71 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) /
        aux_sym_3667 M τ z c₀ ^ (g + 1) := by
    rw [det_option_of_matrix_lem, ← det_of_complex_deriv_lem _ _ z (fun s => hdiff _ z) (hdiff _ z) aux_sym_2439,
      matrix_det_eq_lem_89, ← h_step_24935, ← map_pow, ← hya, ← h_step_6005, ← hω, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm1, aux_sym_3668, aux_sym_2965, (h_step_53505 k).2, mul_assoc, h_step_15536 k]
    congr 1
    congr 1
    ext j l
    simp only [Matrix.of_apply]
    exact aux_sym_2511 _ _
  have hb : matrixComplexDef_138 M τ b = κ * i (y b) := by
    simpa using congrFun hθ b
  have hi : i (y b) ≠ 0 := (map_ne_zero i).2 hyb
  have h_step_23083 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  show matrixRingHomComplexDef_15 i τ V z = _
  rw [matrixComplexOptionDef_5, hb, div_div, eq_div_iff (by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_23083) (pow_ne_zero _ (mul_ne_zero hκ hi)))
      (pow_ne_zero _ aux_sym_2439))]
  rw [eq_div_iff (pow_ne_zero _ aux_sym_2439)] at h_step_2030
  linear_combination h_step_2030

end aux_sym_5167.aux_sym_6953
