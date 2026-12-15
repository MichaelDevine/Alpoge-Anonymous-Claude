module

public import Proofs.ConvexMeasure.HeightsMvpolyPolyLt

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110}
abbrev primeDef_176 (A : MatrixLinearNs110) (y : Fin 3 → A.M.F) : A.M.F := IsPrimeExistsPred2 A.mass (MatrixLinearNs1366 ℚ) y (0, 1)
abbrev primeDef_274 (A : MatrixLinearNs110) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  primeDef_4 (K := AlgebraicClosure (ZMod P)) P (MatrixLinearNs1366 _) w (0 : AlgebraicClosure (ZMod P))
def IsLogPrimeSumExistsPred2 (d : ConvexMeasureNs62 A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

theorem log_prime_sum_le_lem_32 {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.ConvexMeasureReductionNs2 (y v))
    (hρ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) ρ) :
    A.ConvexMeasureReductionNs2 (primeDef_176 A y) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (primeDef_176 A y) (3 * ρ) ∧ d.D (primeDef_176 A y) ≤ IsLogPrimeSumExistsPred2 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ IsLogPrimeSumExistsPred2 d C y ρ) ∧
      ∀ P, dist (A.primeDef_126 P (primeDef_176 A y)) (primeDef_274 A P fun v => A.primeDef_126 P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := card_eq_of_inj_zmod_lem (M := A.M) inj_lt_lem_28 (ρ := fun _ => ρ) hρ
  let E : MatrixLinearNs110.WittSubspaceNs624 A 3 := ⟨D, matrixDef_254, fun v => (hg v).trans (det_lt_lem_10 ℚ v), det_le_lem_34, hf, 1, core_arithmetic_le_lem_3750⟩
  have PolynomialRingsNs1248 : D.PolynomialRingsNs1248 = 3 * ρ := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR]
  have e : primeDef_176 A D.z = (D.h A.mass).convex_measure_eq_lem_120 (primeDef (0, 1)) := by
    rw [show primeDef (0, 1) = (0, 1) by simp [primeDef]]
    exact core_arithmetic_eq_lem_24462 _ D hg (prime_ne_zero_lem_44 ℚ)
  have eβ : d.logSumDef_4 C E (0, 1) = IsLogPrimeSumExistsPred2 d C D.z ρ := by
    simp [ConvexMeasureNs62.logSumDef_4, IsLogPrimeSumExistsPred2, E, PolynomialRingsNs1248, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [primeDef_176, core_arithmetic_eq_lem_24462 _ D hg (prime_ne_zero_lem_44 ℚ), ← PolynomialRingsNs1248]
    exact D.convex_measure_eq_lem_882 (prime_ne_zero_lem_44 ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := card_eq_of_inj_zmod_lem (M := (A.res P).M) inj_lt_lem_28 (ρ := fun _ => ρ)
      fun v => MatrixLinearNs110.convex_measure_eq_lem_2164 P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (det_lt_lem_10 _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (primeDef_274 A P fun v => A.primeDef_126 P (D.z v)) =
        (D'.h (A.res P).mass).convex_measure_eq_lem_120 (((0 : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P)) := by
      rw [Int.cast_zero, Int.cast_one, ← core_arithmetic_eq_lem_24462 _ D' hg' (prime_ne_zero_lem_44 _), hz']
      exact convex_measure_eq_of_inj_lem_26 (A.res P).mass P inj_lt_lem_28 (fun v => ⟨ρ, MatrixLinearNs110.convex_measure_eq_lem_2164 P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.PolynomialRingsNs1248 : ℝ) * _ = _
    rw [PolynomialRingsNs1248]
    push_cast
    ring

theorem convex_measure_eq_of_disjoint_lem_12 {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) ρ) (hf : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (f v) ρ)
    {I I' : Finset CombinatoricsGraphNs16} (hI' : Disjoint I I')
    (wittSubspaceDef_1018 : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) Unit ((y v).step a))
    (wf : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I') Unit ((f v).step a)) :
    primeDef_176 A (fun v => y v ⊞₂ f v) = primeDef_176 A y ⊞₂ primeDef_176 A f := by
  obtain ⟨D'', h_step_hyp_62804, h_step_hyp_31188, -⟩ := card_eq_of_inj_zmod_lem (M := A.M) inj_lt_lem_28 fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := card_eq_of_inj_zmod_lem (M := A.M) inj_lt_lem_28 (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := card_eq_of_inj_zmod_lem (M := A.M) inj_lt_lem_28 (ρ := fun _ => ρ) hf
  rw [← h_step_hyp_31188, primeDef_176, primeDef_176, primeDef_176, core_arithmetic_eq_lem_24462 _ D hg (prime_ne_zero_lem_44 ℚ), core_arithmetic_eq_lem_24462 _ D' hg' (prime_ne_zero_lem_44 ℚ),
    core_arithmetic_eq_lem_24462 _ D'' h_step_hyp_62804 (prime_ne_zero_lem_44 ℚ)]
  exact A.convex_measure_eq_of_disjoint_lem_28 D D' D'' I I' hI' wittSubspaceDef_1018 wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (h_step_hyp_62804 v).trans (hg v).symm⟩ (congrFun h_step_hyp_31188) _ (prime_ne_zero_lem_44 ℚ)

theorem sum_le_lem_760 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (f v) ρ) (u : A.M.F) :
    ∑ v, CoreArithmeticNs3666.tensorLiouvilleDef_126 (f v) u ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (primeDef_176 A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := card_eq_of_inj_zmod_lem (M := A.M) inj_lt_lem_28 (ρ := fun _ => ρ) hf
  rw [primeDef_176, core_arithmetic_eq_lem_24462 _ D hg (prime_ne_zero_lem_44 ℚ)]
  exact ConvexMeasureNs2026.nat_deg_exists_lem_2 D _ (prime_ne_zero_lem_44 ℚ) u

end PlacedTensorLiouville.Heights
