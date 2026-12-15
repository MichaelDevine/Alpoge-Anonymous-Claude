module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

private theorem artin_galois_mem_of_mvpoly_poly_lem_10 {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 0 M) L →ₐ[L] F)
    (k : mvpolyPolyDef_804 hM ρ) : (k : F) ∈ Set.range (algebraMap L F) := by
  have hle : mvpolyPolyDef_804 hM ρ ≤ ⊥ := by
    unfold mvpolyPolyDef_804
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    obtain rfl : c = (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) := Subsingleton.elim _ _
    by_cases hx : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : CoreArithmeticNs3768 0 M)) = 0
    · simp [hx]
    · simp [div_self hx]
  exact IntermediateField.mem_bot.mp (hle k.2)

private theorem artin_galois_prop_of_mvpoly_poly_lem_362 {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 0 M) L →ₐ[L] F)
    (k : mvpolyPolyDef_804 hM ρ) : IsAlgebraic L k := by
  obtain ⟨a, ha⟩ := artin_galois_mem_of_mvpoly_poly_lem_10 hM ρ k
  have hk : k = algebraMap L (mvpolyPolyDef_804 hM ρ) a := Subtype.ext ha.symm
  rw [hk]
  exact isAlgebraic_algebraMap a

private theorem artin_galois_ne_zero_of_mvpoly_poly_lem_6 {L : Type} [Field L] {M : ℕ} {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : CoreArithmeticNs3768 0 M ≃ CoreArithmeticNs3768 0 M)
    (ε : CoreArithmeticNs3768 0 M → ℂ) (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    (P : MvPolynomial (CoreArithmeticNs3768 0 M) L) (hP : ρ P ≠ 0) (z : Fin 0 → ℂ) :
    mvpolyPolyDef_88 s τ σ ε P z ≠ 0 := by
  intro hz
  apply hP
  rw [← RingHom.mem_ker, det_exists_lem_30, mvpolyPolyIdealDef_146, RingHom.mem_ker]
  funext w
  obtain rfl : w = z := Subsingleton.elim _ _
  exact (eval₂_comp_left (Pi.evalRingHom (fun _ : Fin 0 → ℂ => ℂ) w) _ _ P).trans hz

private theorem artin_galois_ne_zero_of_mvpoly_poly_lem {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : CoreArithmeticNs3768 0 M ≃ CoreArithmeticNs3768 0 M)
    (ε : CoreArithmeticNs3768 0 M → ℂ) (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    (k : mvpolyPolyDef_804 hM ρ) (hk : k ≠ 0) (z : Fin 0 → ℂ) :
    mvpolyPolyDef_1036 s τ σ ε ρ (k : F) z ≠ 0 := by
  obtain ⟨a, ha⟩ := artin_galois_mem_of_mvpoly_poly_lem_10 hM ρ k
  have hex : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 0 M) L × MvPolynomial (CoreArithmeticNs3768 0 M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(C a, 1), by simp, by simp [← ha]⟩
  simp only [mvpolyPolyDef_1036, hex, ↓reduceDIte]
  obtain ⟨hQ, h_step_hyp_9056⟩ := hex.choose_spec
  have hP : ρ hex.choose.1 ≠ 0 := by
    intro h
    rw [h, zero_div] at h_step_hyp_9056
    exact hk (Subtype.ext h_step_hyp_9056)
  exact div_ne_zero (artin_galois_ne_zero_of_mvpoly_poly_lem_6 ρ s τ σ ε det_exists_lem_30 _ hP z)
    (artin_galois_ne_zero_of_mvpoly_poly_lem_6 ρ s τ σ ε det_exists_lem_30 _ hQ z)

public theorem sum_exists_lem_226 : IsMatrixLinearLtPred16 := by
  intro M hM τ _ L _ _ i y _ _ F _ _ ρ _ s τ' σ ε _ _ det_exists_lem_30 n r c hc hae
  refine (?_ : ∃ e : Fin n → mvpolyPolyDef_804 hM ρ, e ≠ 0 ∧ ∑ j, e j * r j = 0).imp
    fun e he => ⟨fun j => artin_galois_prop_of_mvpoly_poly_lem_362 hM ρ (e j), he⟩
  by_cases witt_subspace_eq_zero_lem_174 : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := witt_subspace_eq_zero_lem_174
    refine ⟨Pi.single j 1, fun h =>
      (one_ne_zero : (1 : mvpolyPolyDef_804 hM ρ) ≠ 0) (by simpa using congrFun h j), ?_⟩
    simp [Pi.single_apply, hj]
  push Not at witt_subspace_eq_zero_lem_174
  match n, r, c, hc, hae, witt_subspace_eq_zero_lem_174 with
  | 0, _, c, hc, _, _ => exact absurd (Subsingleton.elim c 0) hc
  | 1, r, c, hc, hae, witt_subspace_eq_zero_lem_174 =>
    exfalso
    have : (ae (volume : Measure (Fin 0 → ℂ))).NeBot :=
      ae_neBot.2 (by rw [volume_pi, Measure.pi_of_empty]; exact Measure.dirac_ne_zero)
    obtain ⟨z, hz⟩ := hae.exists
    have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun j => by fin_cases j; simpa using h0)
    rw [Fin.sum_univ_one] at hz
    exact mul_ne_zero hc0 (artin_galois_ne_zero_of_mvpoly_poly_lem hM ρ s τ' σ ε det_exists_lem_30 (r 0) (witt_subspace_eq_zero_lem_174 0) z) hz
  | m + 2, r, _, _, _, witt_subspace_eq_zero_lem_174 =>
    refine ⟨Pi.single 0 (r 1) - Pi.single 1 (r 0), fun h => witt_subspace_eq_zero_lem_174 1 ?_, ?_⟩
    · simpa using congrFun h 0
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

end Arithmetic2.AbelianHeights
