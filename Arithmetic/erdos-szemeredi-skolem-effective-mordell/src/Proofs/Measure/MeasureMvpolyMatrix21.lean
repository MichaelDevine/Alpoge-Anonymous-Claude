import Proofs.General.AuxModule44
import Proofs.Matrix.MatrixDetComplexEq17
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyIff3

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 MvPolynomial MeasureTheory

variable {g M : ℕ}

theorem aux_lem_23685 (hL : aux_sym_5756 g ≤ M) (h₂ : Even M) :
    matrixDetComplexDef_7 g M (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) :=
  fun _ h => det_norm_le_lem_3 hL h₂ h

theorem aux_exists_lem_577 (hM : 0 < M) (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M) :
    ∃ δ, numberFieldMvpolyMatrixDef_49 g M hM δ := by
  obtain ⟨δ, h⟩ := number_field_mvpoly_le_lem_4 hM hL h₄
  refine ⟨δ, fun τ hτ L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a => ?_⟩
  exact h τ hτ L i y hy F ρ hρ L'' K'' a (fun j => mvpolyAlgHomSumDef hM ρ (a j)) fun _ => rfl

section
variable {L F : Type} [Field L] [Field F] [Algebra L F] {s : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : aux_sym_10374 g M ≃ aux_sym_10374 g M} {ε : aux_sym_10374 g M → ℂ}
  {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}

private theorem complex_deriv_of_mvpoly_lem_24 (h : AuxNs1421 τ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    Differentiable ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε P) := by
  unfold mvpolyMatrixRingHomDef_3
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simpa only [eval₂_add] using hP.fun_add hQ
  | mul_X P c hP =>
    simpa only [eval₂_mul, eval₂_X] using hP.fun_mul ((complex_deriv_lem_25 h (σ c)).const_mul (ε c))

private theorem iff_of_mvpoly_lem (ker : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    (P : MvPolynomial (aux_sym_10374 g M) L) : ρ P = 0 ↔ mvpolyMatrixRingHomDef_3 s τ σ ε P = 0 := by
  rw [← RingHom.mem_ker, ker, mvpolyMatrixIdealDef_7, RingHom.mem_ker]
  refine Eq.congr_left (funext fun z => ?_)
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

private theorem measure_complex_ne_zero_of_ring_hom_lem (h : AuxNs1421 τ) (ker : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {o : aux_sym_10374 g M} (ho : ρ (X o) ≠ 0) (c : aux_sym_10374 g M) : ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧
      ∀ z ∉ Z, ε o * aux_sym_3667 M τ z (σ o) ≠ 0 → mvpolyMatrixRingHomDef_22 s τ σ ε ρ (ρ (X c) / ρ (X o)) z =
        ε c * aux_sym_3667 M τ z (σ c) / (ε o * aux_sym_3667 M τ z (σ o)) := by
  have e : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X o) = ρ PQ.1 / ρ PQ.2 := ⟨(X c, X o), ho, rfl⟩
  obtain ⟨p, q⟩ := e.choose_spec
  refine ⟨_, measure_eq_zero_of_complex_deriv_lem_5 (complex_deriv_of_mvpoly_lem_24 h e.choose.2) (mt (iff_of_mvpoly_lem ker _).2 p),
    fun z hz n => ?_⟩
  have := congrFun ((iff_of_mvpoly_lem ker (e.choose.1 * X o - X c * e.choose.2)).1 (by
    rw [map_sub, map_mul, map_mul, (div_eq_div_iff ho p).1 q, sub_self])) z
  rw [mvpolyMatrixRingHomDef_22, dite_eq_left e, div_eq_div_iff hz n, ← sub_eq_zero]
  simpa only [mvpolyMatrixRingHomDef_3, eval₂_sub, eval₂_mul, eval₂_X, Pi.zero_apply] using this

end

theorem aux_lem_23289 (hM : 0 < M) (h₂ : Even M) : numberFieldMvpolyMatrixDef_10 g M hM := by
  intro _ _ L _ _ _ _ _ F _ _ ρ _ s τ σ ε hτ hε ker
  have ε₀ (c) : ε c ≠ 0 := norm_ne_zero_iff.1 ((hε c).trans_ne one_ne_zero)
  obtain ⟨Z, aux_sym_5944, ne, sep⟩ := measure_complex_ne_zero_lem hτ hM.ne' h₂ (σ (aux_sym_5276 hM))
  have ho : ρ (X (aux_sym_5276 hM)) ≠ 0 := fun e => aux_ne_zero_lem_1154 hτ (σ (aux_sym_5276 hM))
    (funext fun z => by simpa [mvpolyMatrixRingHomDef_3, ε₀] using congrFun ((iff_of_mvpoly_lem ker _).1 e) z)
  choose W hW k using measure_complex_ne_zero_of_ring_hom_lem hτ ker ho
  refine ⟨Z ∪ ⋃ c, W c, measure_union_null aux_sym_5944 (measure_iUnion_null hW), ?_⟩
  rintro z ⟨⟨p, q, b, e⟩, m⟩ z' ⟨⟨p', q', b', e'⟩, m'⟩ o
  rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at m m'
  obtain ⟨c, hc⟩ := sep p q p' q' b b' z m.1 z' m'.1 e e' o
  obtain ⟨c, rfl⟩ := σ.surjective c
  refine ⟨c, fun f => hc ?_⟩
  rw [k c z (m.2 c) (mul_ne_zero (ε₀ _) (ne z m.1)), k c z' (m'.2 c) (mul_ne_zero (ε₀ _) (ne z' m'.1)),
    mul_div_mul_comm, mul_div_mul_comm] at f
  exact mul_left_cancel₀ (div_ne_zero (ε₀ _) (ε₀ _)) f

theorem aux_lt_lem_1103 (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (δ : ℕ) (b₀ : ℝ), 0 < b₀ ∧
    matrixDetComplexDef_7 g M b₀ ∧ numberFieldMvpolyMatrixDef_49 g M hM δ ∧ numberFieldMvpolyMatrixDef_10 g M hM := by
  refine ⟨4 * aux_sym_5756 g, by unfold aux_sym_5756; positivity, fun M hM hd => ?_⟩
  have hL : aux_sym_5756 g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  obtain ⟨δ, h⟩ := aux_exists_lem_577 hM hL h₄
  exact ⟨δ, _, by positivity, aux_lem_23685 hL h₂, h, aux_lem_23289 hM h₂⟩

end AuxNs4304
