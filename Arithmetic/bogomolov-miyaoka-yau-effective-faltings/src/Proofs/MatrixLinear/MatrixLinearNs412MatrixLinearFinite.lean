import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs412

open Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem matrix_linear_finite_of_submodule_lem_8 {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {W : Submodule Ω V} (h : MatrixLinearLocalNs ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem deriv_exists_of_mvpoly_poly_lem_14 {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {W : Submodule Ω V} [FiniteDimensional Ω W] {a ε : ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) (hW : ∀ W' ≤ W, submoduleDef_78 ν W' ≤ 0) :
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - submoduleDef_78 ν W ∧ IsFinrankSubmoduleLePred8 ν U (a + ε) := by
  set S : Set ℝ := {x | ∃ U ≤ W, x = submoduleDef_78 ν U + a * finrank Ω U}
  have coeff_ne_zero_of_val_lem : S.Nonempty := ⟨_, W, le_rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨a * finrank Ω W, ?_⟩
    rintro x ⟨U, hU, rfl⟩
    have h1 := hW U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith
  have hmax : ∀ U' ≤ W, submoduleDef_78 ν U' + a * finrank Ω U' ≤ sSup S := fun U' hU' =>
    le_csSup hbdd ⟨U', hU', rfl⟩
  obtain ⟨x, ⟨U, hU, rfl⟩, hx⟩ := exists_lt_of_lt_csSup coeff_ne_zero_of_val_lem (sub_lt_self (sSup S) hε)
  refine ⟨U, hU, ?_, ?_⟩
  · have h1 := hmax W le_rfl
    have h2 := hW U hU
    linarith
  · intro U' hU'
    have h1 := hmax U' (hU'.trans hU)
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    by_cases heq : finrank Ω U' = finrank Ω U
    · have : U' = U := Submodule.eq_of_le_of_finrank_eq hU' heq
      subst this
      simp
    · have hle : finrank Ω U' ≤ finrank Ω U := Submodule.finrank_mono hU'
      have hlt : (finrank Ω U' : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast lt_of_le_of_ne hle heq
      nlinarith

theorem submodule_eq_zero_lem (ν : V → ℝ≥0) : ∀ (n : ℕ) (e : Fin n → V), n = 0 → convex_measure_eq_lem_7024 Ω ν e = 1 := by
  rintro n e rfl
  simp [convex_measure_eq_lem_7024]

theorem artin_galois_prop_lem_1338 (hA : DegStruct10) (hB : CoreArithmeticValuesNs L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) :
    submoduleDef_78 ν (⊥ : Submodule Ω V) = 0 := by
  have hM := hA.mean L Ω t hB
  have h : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [submodule_eq_zero_lem _ _ _ (finrank_bot Ω V), matrix_linear_eq_zero_lem_146]
    rfl
  unfold submoduleDef_78
  rw [h]
  exact hM.val_fld_2324.mvpoly_poly_eq_lem_20

theorem matrix_linear_prop_of_submodule_lem_98 (hA : DegStruct10) (hB : CoreArithmeticValuesNs L t) {ν ν' : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {W : Submodule Ω V}
    {a : ℝ} (hν : MatrixLinearLocalNs ν W) (hν' : MatrixLinearLocalNs ν' W) (hle : ∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) (hN : IsFinrankSubmoduleLePred8 ν W a) :
    IsFinrankSubmoduleLePred8 ν' W a := by
  have hD := hA.degree L Ω t hB V V V
  have hM := hA.mean L Ω t hB
  intro W' hW'
  have hsub := hN W' hW'
  obtain ⟨s1, e1⟩ := hD.drop_eq ν ν' W hν hν'
  obtain ⟨s2, e2⟩ := hD.drop_eq ν ν' W' (hD.sub ν W W' hν hW') (hD.sub ν' W W' hν' hW')
  have hmono : integrable_integral_eq_of_tendsto_lem (fun b => drop (ν b) (ν' b) W) ≤ integrable_integral_eq_of_tendsto_lem (fun b => drop (ν b) (ν' b) W') := by
    refine hM.val_fld_2324.mono hM.both s1 s2 fun b => ?_
    have h := (hA.norm Ω V V b.1).prop_fld_60 (ν b) (ν' b) W W' 1 (hν.1 b) (hν'.1 b) hW' one_pos
      (fun v core_arithmetic_eq_lem_15176 => by rw [one_mul]; exact hle b v core_arithmetic_eq_lem_15176)
    simpa [matrix_linear_eq_zero_lem_146] using h
  linarith

theorem convex_measure_le_lem_3602 (hA : DegStruct10) (hB : CoreArithmeticValuesNs L t) {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {W : Submodule Ω V}
    (hν : MatrixLinearLocalNs ν W) {a : ℝ} (h : ∀ v ∈ W, v ≠ 0 → submoduleDef_186 ν v ≤ a) : submoduleDef_78 ν W ≤ finrank Ω W * a := by
  have hD := hA.degree L Ω t hB V V V
  have := matrix_linear_finite_of_submodule_lem_8 hν
  by_cases hW : W = ⊥
  · subst hW
    rw [artin_galois_prop_lem_1338 hA hB, finrank_bot]
    simp
  · have hpos : (0 : ℝ) < finrank Ω W := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => hW (Submodule.finrank_eq_zero.mp h0)
    have key : ∀ ε : ℝ, 0 < ε → submoduleDef_78 ν W / finrank Ω W ≤ a + ε := by
      intro ε hε
      obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, hlv⟩ := hD.small ν W ε hν hW hε
      linarith [h v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246]
    have h2 : submoduleDef_78 ν W / finrank Ω W ≤ a := le_of_forall_pos_le_add key
    rwa [div_le_iff₀ hpos, mul_comm] at h2

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs412
