module
public import Proofs.Measure.MeasureIntermediateFieldNumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma mvpoly_complex_eq_lem_8 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (R : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c w => ε c * aux_sym_3667 M τ w (σ c)) R z = mvpolyMatrixRingHomDef_3 s τ σ ε R z := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; simp [mvpolyMatrixRingHomDef_3]
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq]; simp [mvpolyMatrixRingHomDef_3, eval₂_add]
  | mul_X p c hp =>
    rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X']
    simp [mvpolyMatrixRingHomDef_3, eval₂_mul]

private lemma iff_of_mvpoly_matrix_lem {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (R : MvPolynomial (aux_sym_10374 g M) L) :
    R ∈ mvpolyMatrixIdealDef_7 L s τ M σ ε ↔ ∀ z, mvpolyMatrixRingHomDef_3 s τ σ ε R z = 0 := by
  rw [mvpolyMatrixIdealDef_7, RingHom.mem_ker, funext_iff]
  simp only [mvpoly_complex_eq_lem_8, Pi.zero_apply]

private lemma complex_of_mvpoly_matrix_lem_2 (hAn : matrixComplexDef_198) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (R : MvPolynomial (aux_sym_10374 g M) L) :
    AnalyticOnNhd ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε R) Set.univ := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    have h : mvpolyMatrixRingHomDef_3 s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [mvpolyMatrixRingHomDef_3]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : mvpolyMatrixRingHomDef_3 s τ σ ε (p + q) =
        fun z => mvpolyMatrixRingHomDef_3 s τ σ ε p z + mvpolyMatrixRingHomDef_3 s τ σ ε q z := by
      funext z; simp [mvpolyMatrixRingHomDef_3, eval₂_add]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : mvpolyMatrixRingHomDef_3 s τ σ ε (p * X c) =
        fun z => mvpolyMatrixRingHomDef_3 s τ σ ε p z * (ε c * aux_sym_3667 M τ z (σ c)) := by
      funext z; simp [mvpolyMatrixRingHomDef_3, eval₂_mul]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

theorem aux_lem_33512 : auxDef_2094 := by
  intro hAn h_step_1423 g M L _ F _ _ ρ s τ' σ ε hτ' _ aux_sym_5181 P Q hQ
  set v := mvpolyMatrixRingHomDef_3 s τ' σ ε with aux_sym_6589
  have hae : ∀ R, ρ R ≠ 0 → ∀ᵐ z, v R z ≠ 0 := by
    intro R hR
    have aux_sym_8036 : ∃ z, v R z ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hR
      rw [← RingHom.mem_ker, aux_sym_5181, iff_of_mvpoly_matrix_lem]
      exact h
    have h_step_30039 := h_step_1423 g (v R) (complex_of_mvpoly_matrix_lem_2 hAn s hτ' σ ε R) aux_sym_8036
    rw [ae_iff]
    simpa only [not_not] using h_step_30039
  have hex : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨h_step_38679, hPQ⟩ := hex.choose_spec
  set P₀ := hex.choose.1
  set Q₀ := hex.choose.2
  have h_step_38824 : mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (ρ P / ρ Q) = fun z => v P₀ z / v Q₀ z := by
    funext z
    simp only [mvpolyMatrixRingHomDef_22, hex, ↓reduceDIte]
    rfl
  have h_step_9400 : ∀ z, v P z * v Q₀ z = v P₀ z * v Q z := by
    have hmem : P * Q₀ - P₀ * Q ∈ mvpolyMatrixIdealDef_7 L s τ' M σ ε := by
      rw [← aux_sym_5181, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff hQ h_step_38679).mp hPQ
    intro z
    have h := (iff_of_mvpoly_matrix_lem s τ' σ ε _).mp hmem z
    simp only [aux_sym_6589, mvpolyMatrixRingHomDef_3, eval₂_sub, eval₂_mul] at h ⊢
    exact sub_eq_zero.mp h
  have hcont : ∀ R, Continuous (v R) := fun R =>
    continuousOn_univ.mp (complex_of_mvpoly_matrix_lem_2 hAn s hτ' σ ε R).continuousOn
  set U : Set (Fin g → ℂ) := {z | v Q z ≠ 0 ∧ v Q₀ z ≠ 0} with h_step_6651
  have hUopen : IsOpen U :=
    (isOpen_ne_fun (hcont Q) continuous_const).inter (isOpen_ne_fun (hcont Q₀) continuous_const)
  have h_step_46966 : ∀ᵐ z, z ∈ U := (hae Q hQ).and (hae Q₀ h_step_38679)
  have hon : ∀ z ∈ U, mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (ρ P / ρ Q) z = v P z / v Q z := by
    intro z hz
    rw [h_step_38824]
    exact (div_eq_div_iff hz.2 hz.1).mpr (h_step_9400 z).symm
  refine ⟨hae Q hQ, ?_, ?_⟩
  · filter_upwards [h_step_46966] with z hz
    exact hon z hz
  · filter_upwards [h_step_46966] with z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact hon w hw

end aux_sym_5167.aux_sym_6953
