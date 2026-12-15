module
public import Proofs.PolynomialRings.CoreArithmeticNs58PolynomialRingsLe
public import Proofs.WittSubspace.CoreArithmeticNs58CardEq372

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

variable {g M : ℕ}

theorem core_arithmetic_prop_lem_3140 {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : IsPolynomialRingsLtPred80 level slope)
    (hM : 0 < M) (hdvd : polynomialRingsDef_174 level g ∣ M) : IsIdealMatrixNormExistsPred g M (absDef_278 slope g M) := by
  obtain ⟨hpos, h4, h_mem_hyp_1406⟩ := h g
  obtain ⟨h_lt_hyp_1972, -, h_eq_hyp_8878⟩ := h (g + 1)
  have h_dvd_hyp_248 : level g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have h_step_hyp_9102 : level (g + 1) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have core_arithmetic_eq_lem_15176 : PolynomialRingsNs1810 g M (max 1 (slope g M)) := (h_mem_hyp_1406 M hM h_dvd_hyp_248).mono (le_max_right _ _)
  have hv' : PolynomialRingsNs1810 (g + 1) M (max 1 (slope (g + 1) M)) :=
    (h_eq_hyp_8878 M hM h_step_hyp_9102).mono (le_max_right _ _)
  have h1 : 1 ≤ max 1 (slope g M) := le_max_left _ _
  have h_eq_hyp_8490 : 1 ≤ max 1 (slope (g + 1) M) := le_max_left _ _
  have h_dvd_hyp_118 : 4 ∣ M := h4.trans h_dvd_hyp_248
  unfold absDef_278
  refine ⟨fun a => ?_, fun f => ?_, fun E => ?_, fun f c => ?_⟩
  · exact (polynomial_rings_eq_lem_5670 hM core_arithmetic_eq_lem_15176 h1 a).mono (by omega)
  · have matrix_eq_zero_lem_168 := polynomial_rings_eq_lem_404 hM core_arithmetic_eq_lem_15176 h1 f
    exact matrix_eq_zero_lem_168.mono (by omega)
  · exact (polynomial_rings_eq_lem_2208 hM core_arithmetic_eq_lem_15176 h1 E).mono (by omega)
  · exact (witt_subspace_prop_lem_588 hM h_dvd_hyp_118 (fun a => polynomial_rings_eq_lem_5670 hM hv' h_eq_hyp_8490 a) f c).mono (by omega)

theorem core_arithmetic_prop_lem_438 {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : IsPolynomialRingsLtPred80 level slope) :
    IsPolynomialRingsLtPred86 (polynomialRingsDef_174 level) (sumDef_392 slope) := by
  intro g
  refine ⟨Nat.mul_pos (h g).1 (h (g + 1)).1, fun M hM hdvd => ?_⟩
  have hle : absDef_278 slope g M ≤ sumDef_392 slope (g + M) := by
    unfold sumDef_392
    calc absDef_278 slope g M ≤ ∑ M' ∈ Finset.range (g + M + 1), absDef_278 slope g M' :=
          Finset.single_le_sum (f := fun M' => absDef_278 slope g M') (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ ≤ ∑ g' ∈ Finset.range (g + M + 2), ∑ M' ∈ Finset.range (g + M + 1), absDef_278 slope g' M' :=
          Finset.single_le_sum (f := fun g' => ∑ M' ∈ Finset.range (g + M + 1), absDef_278 slope g' M')
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := core_arithmetic_prop_lem_3140 h hM hdvd
  exact ⟨fun a => (c1 a).mono hle, fun f => (c2 f).mono hle, fun E => (matrix_linear_eq_lem_12938 E).mono hle,
    fun f c => (combinatoricsGraphDef_634 f c).mono hle⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
