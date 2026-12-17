module
public import Proofs.Measure.MeasureNumberFieldMvpoly3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem mvpoly_complex_of_matrix_lem_2 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_3 s τ σ ε P z =
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * aux_sym_3667 M τ z (σ c)) P z := by
  have h := MvPolynomial.comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * aux_sym_3667 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
  exact (congrArg (fun φ : MvPolynomial (aux_sym_10374 g M) L →+* ℂ => φ P) h).symm

private theorem complex_of_mvpoly_matrix_lem_3 (hAn : matrixComplexDef_198) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    AnalyticOnNhd ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : mvpolyMatrixRingHomDef_3 s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [mvpolyMatrixRingHomDef_3]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : mvpolyMatrixRingHomDef_3 s τ σ ε (p + q) =
        fun z => mvpolyMatrixRingHomDef_3 s τ σ ε p z + mvpolyMatrixRingHomDef_3 s τ σ ε q z := by
      funext z; simp [mvpolyMatrixRingHomDef_3]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : mvpolyMatrixRingHomDef_3 s τ σ ε (p * X c) =
        fun z => mvpolyMatrixRingHomDef_3 s τ σ ε p z * (ε c * aux_sym_3667 M τ z (σ c)) := by
      funext z; simp [mvpolyMatrixRingHomDef_3]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

private theorem eq_of_mvpoly_matrix_lem_9 {L : Type} [Field L] {F : Type} [Field F]
    [Algebra L F] {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : aux_sym_10374 g M ≃ aux_sym_10374 g M}
    {ε : aux_sym_10374 g M → ℂ} (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {P Q : MvPolynomial (aux_sym_10374 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_3 s τ σ ε P z = mvpolyMatrixRingHomDef_3 s τ σ ε Q z := by
  have hmem : P - Q ∈ mvpolyMatrixIdealDef_7 L s τ M σ ε := by
    rw [← aux_sym_5181, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  have h0 := congrFun (show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * aux_sym_3667 M τ z (σ c)) (P - Q) = 0 from hmem) z
  rw [mvpoly_complex_of_matrix_lem_2, mvpoly_complex_of_matrix_lem_2, ← sub_eq_zero]
  simpa only [map_sub, Pi.sub_apply, Pi.zero_apply] using h0

private theorem ne_zero_of_mvpoly_ring_hom_lem_4 (hAn : matrixComplexDef_198) (h_step_1423 : measureComplexDef_3)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) {σ : aux_sym_10374 g M ≃ aux_sym_10374 g M}
    {ε : aux_sym_10374 g M → ℂ} (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {Q : MvPolynomial (aux_sym_10374 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_3 s τ σ ε Q z ≠ 0 := by
  have hz : ∃ z, mvpolyMatrixRingHomDef_3 s τ σ ε Q z ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hQ
    have hmem : Q ∈ mvpolyMatrixIdealDef_7 L s τ M σ ε := by
      show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * aux_sym_3667 M τ z (σ c)) Q = 0
      funext z
      rw [← mvpoly_complex_of_matrix_lem_2]
      exact hcon z
    rw [← aux_sym_5181, RingHom.mem_ker] at hmem
    exact hmem
  have h_step_30039 := h_step_1423 g _ (complex_of_mvpoly_matrix_lem_3 hAn s hτ σ ε Q) hz
  exact ae_iff.2 (by simpa only [ne_eq, not_not] using h_step_30039)

private theorem eq_of_mvpoly_matrix_lem_29 (hAn : matrixComplexDef_198) (h_step_1423 : measureComplexDef_3)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_22 s τ σ ε ρ (1 : F) z = 1 := by
  have hex : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ (1 : F) = ρ PQ.1 / ρ PQ.2 := ⟨(1, 1), by simp⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hPQ' : ρ hex.choose.1 = ρ hex.choose.2 := by
    rw [eq_div_iff hQ, one_mul] at hPQ
    exact hPQ.symm
  filter_upwards [ne_zero_of_mvpoly_ring_hom_lem_4 hAn h_step_1423 hτ aux_sym_5181 hQ] with z hz
  rw [mvpolyMatrixRingHomDef_22, dite_eq_left_of_eq_true (eq_true hex),
    eq_of_mvpoly_matrix_lem_9 aux_sym_5181 hPQ' z, div_self hz]

theorem aux_lem_15239 : auxDef_4009 := by
  intro hAn h_step_1423 g M hM hRI hAlg τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hcone s τ' σ ε hτ' hε aux_sym_5181 k hk
  obtain ⟨c, hc⟩ := hk
  have h1 := eq_of_mvpoly_matrix_lem_29 hAn h_step_1423 ρ s hτ' σ ε aux_sym_5181
  obtain ⟨e, he, aux_sym_8036, hsum⟩ := hRI τ hτ L i y hy h_step_45035 F ρ hcone s τ' σ ε hτ' hε aux_sym_5181 2 ![k, 1]
    ![1, -c] (by intro h; simpa using congrFun h 0)
    (by filter_upwards [hc, h1] with z hz h_step_11251; simp [Fin.sum_univ_two, hz, h_step_11251])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hsum
  have he0 : e 0 ≠ 0 := by
    intro h0
    have h_step_48525 : e 1 = 0 := by simpa [h0] using hsum
    exact aux_sym_8036 (funext (Fin.forall_fin_two.2 ⟨h0, h_step_48525⟩))
  have h_step_36560 : k = -(e 1) / e 0 := by
    rw [eq_div_iff he0]
    linear_combination hsum
  have halg : IsAlgebraic L k := by
    rw [h_step_36560, div_eq_mul_inv]
    exact isAlgebraic_iff_isIntegral.2 ((isAlgebraic_iff_isIntegral.1 (he 1)).neg.mul
      (isAlgebraic_iff_isIntegral.1 (he 0).inv))
  exact hAlg τ hτ L i y hy h_step_45035 hζ F ρ hcone k halg

end aux_sym_5167.aux_sym_6953
