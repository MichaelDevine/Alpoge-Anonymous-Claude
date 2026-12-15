module

public import Proofs.ConvexMeasure.HeightsMatrixLinear14
import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart3
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs1622Zmod218
import Proofs.CoreArithmetic.CoreArithmeticNs1622CoreArithmeticTendsto

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666 CoreArithmeticNs1622
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
structure MatrixLinearNs1638 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_416) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjectiveVarieties
  combinatorics_graph_ne_zero_lem_238 : ∀ v, N v = 0 → g v = 1
  prop_fld_1164 : ∀ v δ, R.ConvexMeasureNs834 (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : convexMeasureDef_58) • Z γ) δ)
  hasDerivDef_8 : ℕ → S.A.M.F
  rep : S.CoreArithmeticNs42 hasDerivDef_8 (S.convex_measure_le_lem_8 a (S.K Z w)).1
  ht : S.ht hasDerivDef_8 ≤ S.D (S.K Z w)
  E : ℕ → MatrixLinearNs110.WittSubspaceNs624 S.A k
  submoduleZmodDef_2 : ∀ i v, (E i).submoduleZmodDef_2 v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • hasDerivDef_8 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  convex_measure_eq_lem_4866 : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem log_sum_ne_zero_lem (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : ProjectiveVarieties, (u = 0 → g = 1) ∧
      ∀ δ, R.ConvexMeasureNs834 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : convexMeasureDef_58) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have statement_type_bridge : Z α + (fun _ => u : convexMeasureDef_58) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [statement_type_bridge, Function.update_eq_self, one_smul]
    exact .core_arithmetic_eq_lem_114 _
  · have small : R.Below (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 γ).IsPolynomialRingsLePred.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
      refine measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ matrix_eq_zero_lem_168, ← Real.exp_log matrix_eq_zero_lem_168, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨val_fld_160, law⟩ := ConvexMeasureNs2052.convex_measure_eq_of_exp_lem_6 IsConvexMeasureExistsPred82 α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ coeff_ne_zero_of_val_lem.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := ConvexMeasureNs2052.convex_measure_prop_lem_606 IsConvexMeasureExistsPred82.1 val_fld_160.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩

theorem matrix_linear_nonempty_of_log_inj_lem (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.MatrixLinearNs1638 Z α γ w k N a) := by
  choose g combinatorics_graph_ne_zero_lem_238 prop_fld_1164 using fun v => log_sum_ne_zero_lem IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hz (N v)
  obtain ⟨y, rep, least⟩ := S.convex_measure_exists_lem_158 (S.K Z w)
  obtain ⟨hasDerivDef_8, coeff_deg_le_of_mvpoly_poly_lem, height, -, convexMeasureDef_462⟩ := rep.convex_measure_le_lem_8 a
  let D : ℕ → ConvexMeasureNs2026.Data2 S.A.M k := fun i =>
    { g := fun v => matrixMatrixDef_262 ℚ (coreArithmeticDef_22 (N v))
      det := fun v => by simp [matrixMatrixDef_262, Matrix.det_fin_two]
      IsMatrixLePred24 := fun v v' h => by simpa [matrixMatrixDef_262] using hN.ne h.symm
      z := fun v => g v i • hasDerivDef_8 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => CoreArithmeticNs1618.convex_measure_le_lem_210 (convexMeasureDef_462 i) (g v i) }
  let E : ℕ → MatrixLinearNs110.WittSubspaceNs624 S.A k := fun i =>
    { D i with
      submoduleZmodDef_2 := fun v => coreArithmeticDef_22 (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (coeff_deg_le_of_mvpoly_poly_lem.1.fin i).matrix_linear_eq_lem_120 (g v i)
      H := Finset.univ.sup fun v => matrixMatrixDef_2 (coreArithmeticDef_22 (N v))
      bound := fun v => Finset.le_sup (f := fun v => matrixMatrixDef_2 (coreArithmeticDef_22 (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, combinatorics_graph_ne_zero_lem_238, prop_fld_1164, hasDerivDef_8, coeff_deg_le_of_mvpoly_poly_lem, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩

namespace MatrixLinearNs1638
variable {S} (F : S.MatrixLinearNs1638 Z α γ w k N a)

private theorem matrix_linear_eq_lem_1594 (v : Fin k) : S.CoreArithmeticNs42 (fun i => (F.E i).z v) (F.g v • S.convex_measure_le_lem_8 a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.matrix_linear_eq_lem_120 (F.g v)).1

private theorem IsConvexMeasureExistsPred58 : ConvexMeasureNs544 S F.E N F.H (k * (2 * a + 1)) where
  submoduleZmodDef_2 := F.submoduleZmodDef_2
  adm v := (F.matrix_linear_eq_lem_1594 v).1
  range := (core_arithmetic_eventually_lem S (2 * a)).mono fun i hi => by
    simp only [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  convex_measure_eq_lem_4866 := F.convex_measure_eq_lem_4866

private theorem matrix_linear_prop_lem_902 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) {E} (hE : R.ConvexMeasureNs1482 Z E) (v : Fin k) :
    S.PolynomialRingsNs6 (F.g v • S.K Z w) (zmodDef_218 S E α γ w (N v)) := by
  rw [S.convex_measure_eq_lem_6206 Z _ w fun δ => ⟨_, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 δ⟩]
  exact S.convex_measure_eq_lem_6842 (fun δ => ⟨_, (IsConvexMeasureExistsPred82.smul (F.g v)).core_arithmetic_prop_lem_3572 δ⟩)
    ((zmod_eq_lem_370 hE coeff_ne_zero_of_val_lem (N v)).convex_measure_eq_lem_7200 fun δ => (F.prop_fld_1164 v δ).symm) w

private theorem tendsto_sum_eq_lem_2 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) {E} (hE : R.ConvexMeasureNs1482 Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.primeDef_126 p.2 ((F.E p.1).z v)) (zmodDef_218 S E α γ w (N v) p)) / S.lam p.1) R.primeDef_32
      (𝓝 (k * dist (S.K Z w) (S.convex_measure_le_lem_8 a (S.K Z w)))) := by
  have artin_galois_eq_lem_548 : ∀ v, Tendsto (fun p => dist (S.A.primeDef_126 p.2 ((F.E p.1).z v)) (zmodDef_218 S E α γ w (N v) p) / S.lam p.1)
      R.primeDef_32 (𝓝 (dist (S.K Z w) (S.convex_measure_le_lem_8 a (S.K Z w)))) := fun v =>
    ((S.matrixLinearDef_14.convex_measure_eq_zero_lem_1068 (F.g v) _ _).trans (dist_comm _ _)) ▸
      (convex_measure_eq_lem_5120 (F.matrix_linear_eq_lem_1594 v)).tendsto_eq_lem_554 (F.matrix_linear_prop_lem_902 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => artin_galois_eq_lem_548 v

private theorem tendsto_prime_sum_eq_lem : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.A.primeDef_126 p.2 ((F.E p.1).z v))) / S.lam p.1) R.primeDef_32 (𝓝 (k * norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a (S.K Z w)))) := by
  have artin_galois_eq_lem_548 : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.A.primeDef_126 p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.primeDef_32 (𝓝 (norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a (S.K Z w)))) := fun v => by
    rw [norm_integral_eq_of_measurable_lem, ← S.matrixLinearDef_14.convex_measure_eq_zero_lem_1068 (F.g v), S.matrixLinearDef_14.convex_measure_eq_zero_lem_972]
    exact (convex_measure_eq_lem_5120 (F.matrix_linear_eq_lem_1594 v)).tendsto_eq_lem_524
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => artin_galois_eq_lem_548 v
end MatrixLinearNs1638

theorem matrix_linear_prop_of_coprime_inj_lem (hn : 0 < R.n) (F : S.MatrixLinearNs1638 Z α γ w k N a)
    (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : convexMeasureDef_58) (h₁ : R.ConvexMeasureNs88 s₁) (h₂ : R.ConvexMeasureNs88 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ submoduleZmodSubmoduleDef, R.ConvexMeasureNs40 (s₂ • Z α + s₁ • Z γ) submoduleZmodSubmoduleDef) :
    let z₀ := S.K Z w
    let IsMatrixLinearExistsPred212 := dist z₀ (S.convex_measure_le_lem_8 a z₀)
    let m := mass_2 R.n S.κ (fun j => w (α, j)) - mass_2 R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.CoreArithmeticNs42 y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i)) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (F.E i).PolynomialRingsNs1248) ∧
      k * norm_integral_eq_of_measurable_lem z₀ ^ 2 - m - k * IsMatrixLinearExistsPred212 * norm_integral_eq_of_measurable_lem z₀ ≤ norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem z₀ ∧ norm_integral_eq_of_measurable_lem x ≤ k * norm_integral_eq_of_measurable_lem z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ IsMatrixLinearExistsPred212 + √(2 * m / k) := by
  intro z₀ IsMatrixLinearExistsPred212 m
  have unit := hs.mono fun _ hi => hi.1
  have lin_indep_exists_lem := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 IsConvexMeasureExistsPred82.1 lin_indep_exists_lem.2
  obtain ⟨x, y, rep, fibre⟩ := F.IsConvexMeasureExistsPred58.matrix_linear_eq_lem_11928 h₁ h₂ hs
  have hx := F.IsConvexMeasureExistsPred58.zmodZmodDef hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.PolynomialRingsNs6 _ (zmodDef_14 S E α γ w s₁ s₂) := S.convex_measure_eq_lem_6842 (lin_indep_exists_lem.wittSubspaceDef_454 coeff_ne_zero_of_val_lem h₂ unit hL).1 (hE.wittSubspaceDef_454 coeff_ne_zero_of_val_lem h₂ unit) w
  have norm : norm_integral_eq_of_measurable_lem (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = norm_integral_eq_of_measurable_lem z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem]
    exact (S.matrixLinearDef_14.convex_measure_prop_of_sum_lem_8 (lin_indep_exists_lem.wittSubspaceDef_454 coeff_ne_zero_of_val_lem h₂ unit hL) w w).trans (S.matrixLinearDef_14.convex_measure_prop_of_sum_lem_8 lin_indep_exists_lem w w).symm
  have IsSumZmodLePred8 := sum_eventually_of_inj_lem S hN (fun v p => S.A.primeDef_126 p.2 ((F.E p.1).z v)) (fun v => zmodDef_218 S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, sum_ne_zero_of_abs_lem⟩ := tensor_liouville_iff_of_ideal_lem hk hx hz (IsSumZmodLePred8.mono fun _ hp => hp.1) (F.tendsto_sum_eq_lem_2 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hE)
    (by simpa only [← sub_div] using (tendsto_eq_lem_452 S fun j => w (α, j)).sub (tendsto_eq_lem_452 S fun j => w (γ, j)))
    (combinatorics_graph_eventually_of_inj_lem_2 S w hE coeff_ne_zero_of_val_lem hN h₂ unit) (combinatorics_graph_eventually_of_inj_lem S w hn hE coeff_ne_zero_of_val_lem hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, sum_ne_zero_of_abs_lem⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (ConvexMeasureNs1358.abs_le_lem_606 _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendsto_eq_lem_524 F.tendsto_prime_sum_eq_lem (IsSumZmodLePred8.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.convex_measure_le_lem_1958 a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
