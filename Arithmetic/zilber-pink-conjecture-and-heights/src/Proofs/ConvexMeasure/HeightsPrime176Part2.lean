module
public import Proofs.ConvexMeasure.HeightsMvpolyPolyLtPart2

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

private theorem convex_measure_eq_lem_3620 {y : Fin 3 → A.M.F} {ρ : ℕ} (hρ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) ρ) :
    ∃ D : ConvexMeasureNs2026.Data2 A.M 3, (∀ v, D.g v = ConvexMeasureNs2026.matrixDef_26 (MatrixLinearNs1366 ℚ v)) ∧ D.z = y ∧ D.R = (fun _ => ρ) ∧
      primeDef_176 A y = (D.h A.mass).convex_measure_eq_lem_120 (0, 1) := by
  obtain ⟨D, hg, hz, hR⟩ := card_eq_of_inj_zmod_lem (M := A.M) (inj_lt_lem_28 (K := ℚ)) (ρ := fun _ => ρ) hρ
  exact ⟨D, hg, hz, hR, hz ▸ core_arithmetic_eq_lem_24462 A.mass D hg (prime_ne_zero_lem_44 ℚ)⟩

theorem log_prime_sum_le_lem_32 {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.ConvexMeasureReductionNs2 (y v))
    (hρ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) ρ) :
    A.ConvexMeasureReductionNs2 (primeDef_176 A y) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (primeDef_176 A y) (3 * ρ) ∧ d.D (primeDef_176 A y) ≤ IsLogPrimeSumExistsPred2 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ IsLogPrimeSumExistsPred2 d C y ρ) ∧
      ∀ P, dist (A.primeDef_126 P (primeDef_176 A y)) (primeDef_274 A P fun v => A.primeDef_126 P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, hz, hR, fib⟩ := convex_measure_eq_lem_3620 hρ
  obtain ⟨E, rfl, h_ne_zero_hyp_186, hH⟩ : ∃ E : MatrixLinearNs110.WittSubspaceNs624 A 3, E.toData2 = D ∧ E.submoduleZmodDef_2 = matrixDef_254 ∧ E.H = 1 :=
    ⟨⟨D, matrixDef_254, fun v => (hg v).trans (det_lt_lem_10 ℚ v), det_le_lem_34, hz ▸ hf, 1,
      fun v => by simpa using core_arithmetic_le_lem_3750 v⟩, rfl, rfl, rfl⟩
  have PolynomialRingsNs1248 : E.PolynomialRingsNs1248 = 3 * ρ := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR]
  have bound : d.logSumDef_4 C E (0, 1) = IsLogPrimeSumExistsPred2 d C y ρ := by
    simp only [ConvexMeasureNs62.logSumDef_4, IsLogPrimeSumExistsPred2, ht, PolynomialRingsNs1248, hH, hz]
    norm_num
  obtain ⟨fin, hD, err, h_step_hyp_52180, errs, red⟩ := hA.node E (0, 1) isCoprime_one_right
  refine ⟨fib ▸ fin, ?_, fib ▸ bound ▸ hD, err, h_step_hyp_52180, fun s => bound ▸ errs s, fun P => ?_⟩
  · rw [fib, ← PolynomialRingsNs1248]
    exact E.convex_measure_eq_lem_882 (by simp)
  obtain ⟨E', hg', hz', hR'⟩ := card_eq_of_inj_zmod_lem (K := AlgebraicClosure (ZMod P)) (M := (A.res P).M)
    (inj_lt_lem_28) (ρ := fun _ => ρ) fun v => MatrixLinearNs110.convex_measure_eq_lem_2164 P (hρ v)
  have isRed : E.ArtinGaloisNs1788 P E' :=
    ⟨fun v => by rw [hg', h_ne_zero_hyp_186, det_lt_lem_10], fun v => by rw [hz', hz], hR'.trans hR.symm⟩
  have coreArithmeticDef_2430 : primeDef_274 A P (fun v => A.primeDef_126 P (y v)) = (E'.h (A.res P).mass).convex_measure_eq_lem_120 (0, 1) := by
    rw [primeDef_274, convex_measure_eq_of_inj_lem_26 (A.res P).mass P inj_lt_lem_28 (fun v => ⟨ρ, MatrixLinearNs110.convex_measure_eq_lem_2164 P (hρ v)⟩),
      ← hz']
    exact core_arithmetic_eq_lem_24462 (A.res P).mass E' hg' (ConvexMeasureNs2026.convex_measure_ne_zero_lem_80 _) |>.trans (by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2])
  have := red P E' isRed
  simp only [PolynomialRingsNs1248, primeDef, Int.cast_zero, Int.cast_one] at this
  rw [fib, coreArithmeticDef_2430]
  exact this.trans_eq (by push_cast; ring)

theorem convex_measure_eq_of_disjoint_lem_12 {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) ρ) (hf : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (f v) ρ)
    {I I' : Finset CombinatoricsGraphNs16} (hI' : Disjoint I I')
    (wittSubspaceDef_1018 : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) Unit ((y v).step a))
    (wf : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I') Unit ((f v).step a)) :
    primeDef_176 A (fun v => y v ⊞₂ f v) = primeDef_176 A y ⊞₂ primeDef_176 A f := by
  obtain ⟨E, hg, hz, -, e⟩ := convex_measure_eq_lem_3620 hy
  obtain ⟨E', hg', hz', -, e'⟩ := convex_measure_eq_lem_3620 hf
  obtain ⟨E'', h_step_hyp_62804, h_step_hyp_31188, -, e''⟩ := convex_measure_eq_lem_3620 fun v => (hy v).box (hf v)
  rw [e, e', e'']
  exact A.convex_measure_eq_of_disjoint_lem_28 E E' E'' I I' hI' (hz ▸ wittSubspaceDef_1018) (hz' ▸ wf)
    ⟨funext fun v => (hg' v).trans (hg v).symm, funext fun v => (h_step_hyp_62804 v).trans (hg v).symm⟩
    (fun v => by rw [hz, hz', h_step_hyp_31188]) _ (prime_ne_zero_lem_44 ℚ)

theorem sum_le_lem_760 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (f v) ρ) (u : A.M.F) :
    ∑ v, CoreArithmeticNs3666.tensorLiouvilleDef_126 (f v) u ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (primeDef_176 A f) u := by
  obtain ⟨D, -, hz, -, e⟩ := convex_measure_eq_lem_3620 hf
  rw [e, ← hz]
  exact ConvexMeasureNs2026.nat_deg_exists_lem_2 D _ (prime_ne_zero_lem_44 ℚ) u

end PlacedTensorLiouville.Heights
