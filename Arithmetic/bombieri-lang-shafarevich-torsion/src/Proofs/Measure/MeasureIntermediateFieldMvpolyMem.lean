module
public import Proofs.Measure.MeasureNumberFieldMvpoly3

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

private theorem alg_hom_mem_of_mvpoly_lem {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 0 M) L →ₐ[L] F)
    (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : (k : F) ∈ Set.range (algebraMap L F) := by
  have hle : intermediateFieldMvpolyAlgHomDef_5 hM ρ ≤ ⊥ := by
    unfold intermediateFieldMvpolyAlgHomDef_5
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    obtain rfl : c = (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) := Subsingleton.elim _ _
    by_cases hx : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : aux_sym_10374 0 M)) = 0
    · simp [hx]
    · simp [div_self hx]
  exact IntermediateField.mem_bot.mp (hle k.2)

private theorem of_mvpoly_alg_hom_lem_21 {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 0 M) L →ₐ[L] F)
    (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : IsAlgebraic L k := by
  obtain ⟨a, ha⟩ := alg_hom_mem_of_mvpoly_lem hM ρ k
  have hk : k = algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a := Subtype.ext ha.symm
  rw [hk]
  exact isAlgebraic_algebraMap a

private theorem ne_zero_of_mvpoly_matrix_lem_3 {L : Type} [Field L] {M : ℕ} {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : aux_sym_10374 0 M ≃ aux_sym_10374 0 M)
    (ε : aux_sym_10374 0 M → ℂ) (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    (P : MvPolynomial (aux_sym_10374 0 M) L) (hP : ρ P ≠ 0) (z : Fin 0 → ℂ) :
    mvpolyMatrixRingHomDef_3 s τ σ ε P z ≠ 0 := by
  intro hz
  apply hP
  rw [← RingHom.mem_ker, aux_sym_5181, mvpolyMatrixIdealDef_7, RingHom.mem_ker]
  funext w
  obtain rfl : w = z := Subsingleton.elim _ _
  exact (eval₂_comp_left (Pi.evalRingHom (fun _ : Fin 0 → ℂ => ℂ) w) _ _ P).trans hz

private theorem ne_zero_of_mvpoly_matrix_lem {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : aux_sym_10374 0 M ≃ aux_sym_10374 0 M)
    (ε : aux_sym_10374 0 M → ℂ) (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) (hk : k ≠ 0) (z : Fin 0 → ℂ) :
    mvpolyMatrixRingHomDef_22 s τ σ ε ρ (k : F) z ≠ 0 := by
  obtain ⟨a, ha⟩ := alg_hom_mem_of_mvpoly_lem hM ρ k
  have hex : ∃ PQ : MvPolynomial (aux_sym_10374 0 M) L × MvPolynomial (aux_sym_10374 0 M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(C a, 1), by simp, by simp [← ha]⟩
  simp only [mvpolyMatrixRingHomDef_22, hex, ↓reduceDIte]
  obtain ⟨hQ, h_step_7964⟩ := hex.choose_spec
  have hP : ρ hex.choose.1 ≠ 0 := by
    intro h
    rw [h, zero_div] at h_step_7964
    exact hk (Subtype.ext h_step_7964)
  exact div_ne_zero (ne_zero_of_mvpoly_matrix_lem_3 ρ s τ σ ε aux_sym_5181 _ hP z)
    (ne_zero_of_mvpoly_matrix_lem_3 ρ s τ σ ε aux_sym_5181 _ hQ z)

public theorem aux_lem_22121 : auxDef_3191 := by
  intro M hM τ _ L _ _ i y _ _ F _ _ ρ _ s τ' σ ε _ _ aux_sym_5181 n r c hc hae
  refine (?_ : ∃ e : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ, e ≠ 0 ∧ ∑ j, e j * r j = 0).imp
    fun e he => ⟨fun j => of_mvpoly_alg_hom_lem_21 hM ρ (e j), he⟩
  by_cases aux_sym_6647 : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := aux_sym_6647
    refine ⟨Pi.single j 1, fun h =>
      (one_ne_zero : (1 : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0) (by simpa using congrFun h j), ?_⟩
    simp [Pi.single_apply, hj]
  push Not at aux_sym_6647
  match n, r, c, hc, hae, aux_sym_6647 with
  | 0, _, c, hc, _, _ => exact absurd (Subsingleton.elim c 0) hc
  | 1, r, c, hc, hae, aux_sym_6647 =>
    exfalso
    have : (ae (volume : Measure (Fin 0 → ℂ))).NeBot :=
      ae_neBot.2 (by rw [volume_pi, Measure.pi_of_empty]; exact Measure.dirac_ne_zero)
    obtain ⟨z, hz⟩ := hae.exists
    have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun j => by fin_cases j; simpa using h0)
    rw [Fin.sum_univ_one] at hz
    exact mul_ne_zero hc0 (ne_zero_of_mvpoly_matrix_lem hM ρ s τ' σ ε aux_sym_5181 (r 0) (aux_sym_6647 0) z) hz
  | m + 2, r, _, _, _, aux_sym_6647 =>
    refine ⟨Pi.single 0 (r 1) - Pi.single 1 (r 0), fun h => aux_sym_6647 1 ?_, ?_⟩
    · simpa using congrFun h 0
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

end aux_sym_5167.aux_sym_6953
