module

public import Proofs.ConvexMeasure.HeightsMatrixLinear14
import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart6
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1622Zmod218
import Proofs.CoreArithmetic.CoreArithmeticNs1622CoreArithmeticTendstoPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666 CoreArithmeticNs1622
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
structure MatrixLinearNs1638 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_416) (α γ : σ)
    (w : σ × Fin R.n → ℝ≥0) (k : ℕ) (N : Fin k → ℤ) (a : ℝ≥0) where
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

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem log_sum_ne_zero_lem (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) :
    ∃ g : ProjectiveVarieties, (u = 0 → g = 1) ∧
      ∀ δ, R.ConvexMeasureNs834 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : convexMeasureDef_58) • Z γ) δ) := by
  have hb : ∃ C : ℝ, R.Below (fun i ω => u * Z γ i ω) fun i => C * Real.exp (z α i) / R.J i := by
    refine ⟨|(u : ℝ)|, ConvexMeasureNs2052.ConvexMeasureNs178.mono' (IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 γ).IsPolynomialRingsLePred
      (.of_forall fun _ => measureReal_nonneg) ?_⟩
    filter_upwards [hz, R.hU (R.matrix_eq_zero_lem_168.eventually_gt_atTop 0)] with i hi matrix_eq_zero_lem_168
    refine measureReal_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, Int.cast_mul, abs_mul] at hω
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hω) (abs_nonneg (u : ℝ))
    rw [le_div_iff₀ matrix_eq_zero_lem_168, mul_assoc]
    gcongr
    rwa [← Real.exp_log matrix_eq_zero_lem_168, ← Real.exp_add, Real.exp_le_exp]
  obtain ⟨val_fld_160, statement_type_bridge⟩ := ConvexMeasureNs2052.convex_measure_eq_of_exp_lem_6 IsConvexMeasureExistsPred82 α (fun _ x => u * x γ)
    (fun _ x y h => congrArg (u * ·) (h γ coeff_ne_zero_of_val_lem.symm)) hb
  obtain ⟨g, hg⟩ := ConvexMeasureNs2052.convex_measure_prop_lem_606 IsConvexMeasureExistsPred82.1 val_fld_160.1 statement_type_bridge
  refine ⟨if u = 0 then 1 else g, fun h => if_pos h, fun δ => ?_⟩
  split_ifs with h
  · subst h
    convert ConvexMeasureNs2052.ConvexMeasureNs834.core_arithmetic_eq_lem_114 (Z δ) using 2 <;> funext i ω <;> by_cases hδ : δ = α <;> simp [hδ]
  · exact hg δ
theorem matrix_linear_nonempty_of_log_inj_lem (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w)
    (hN : Function.Injective N) (a) : Nonempty (S.MatrixLinearNs1638 Z α γ w k N a) := by
  choose g combinatorics_graph_ne_zero_lem_238 prop_fld_1164 using fun v => log_sum_ne_zero_lem IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hz (N v)
  let H := Finset.univ.sup fun v => matrixMatrixDef_2 (coreArithmeticDef_22 (N v))
  obtain ⟨y, rep, least⟩ := S.convex_measure_exists_lem_158 (S.K Z w)
  obtain ⟨hasDerivDef_8, coeff_deg_le_of_mvpoly_poly_lem, le, -, convexMeasureDef_462⟩ := rep.convex_measure_le_lem_8 a
  exact ⟨{ g, combinatorics_graph_ne_zero_lem_238, prop_fld_1164, hasDerivDef_8, rep := coeff_deg_le_of_mvpoly_poly_lem, ht := le.trans_eq least
           E := fun i =>
             { g := fun v => matrixMatrixDef_262 ℚ (coreArithmeticDef_22 (N v))
               det := fun v => by simp [matrixMatrixDef_262, Matrix.det_fin_two]
               IsMatrixLePred24 := fun v v' core_arithmetic_eq_lem_15176 e => core_arithmetic_eq_lem_15176 (hN (by simp [matrixMatrixDef_262] at e; exact_mod_cast e.symm))
               z := fun v => g v i • hasDerivDef_8 i
               R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
               int := fun v => CoreArithmeticNs1618.convex_measure_le_lem_210 (convexMeasureDef_462 i) _
               submoduleZmodDef_2 := fun v => coreArithmeticDef_22 (N v)
               cast := fun _ => rfl
               one := fun _ => by simp [Matrix.det_fin_two]
               fin := fun v => (coeff_deg_le_of_mvpoly_poly_lem.1.fin i).matrix_linear_eq_lem_120 _
               H
               bound := fun v => Finset.le_sup (f := fun v => matrixMatrixDef_2 (coreArithmeticDef_22 (N v)))
                 (Finset.mem_univ v) }
           submoduleZmodDef_2 := fun _ _ => rfl, z := fun _ _ => rfl, range := fun _ _ => rfl
           H, convex_measure_eq_lem_4866 := fun _ => rfl }⟩
namespace MatrixLinearNs1638
variable {S} (F : S.MatrixLinearNs1638 Z α γ w k N a)

private theorem matrix_linear_eq_lem_1594 (v : Fin k) :
    S.CoreArithmeticNs42 (fun i => (F.E i).z v) (F.g v • S.convex_measure_le_lem_8 a (S.K Z w)).1 := by
  have e : (fun i => (F.E i).z v) = fun i => F.g v i • F.hasDerivDef_8 i := funext fun i => F.z i v
  rw [e]
  exact (F.rep.matrix_linear_eq_lem_120 (F.g v)).1
private theorem IsConvexMeasureExistsPred58 : ConvexMeasureNs544 S F.E N F.H (k * (2 * a + 1)) where
  submoduleZmodDef_2 := F.submoduleZmodDef_2
  adm v := (F.matrix_linear_eq_lem_1594 v).1
  range := by
    filter_upwards [CoreArithmeticNs1622.core_arithmetic_eventually_lem S (2 * a)] with i hi
    simp only [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.range, Fin.sum_const, smul_eq_mul]
    push_cast at hi ⊢
    nlinarith [hi, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  convex_measure_eq_lem_4866 := F.convex_measure_eq_lem_4866
private theorem matrix_linear_prop_lem_902 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) {E} (hE : R.ConvexMeasureNs1482 Z E) (v : Fin k) :
    S.PolynomialRingsNs6 (F.g v • S.K Z w) (zmodDef_218 S E α γ w (N v)) := by
  rw [S.convex_measure_eq_lem_6206 Z (F.g v) w fun δ => ⟨_, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 δ⟩]
  exact S.convex_measure_eq_lem_6842 (fun δ => ⟨_, (IsConvexMeasureExistsPred82.smul (F.g v)).core_arithmetic_prop_lem_3572 δ⟩)
    ((zmod_eq_lem_370 hE coeff_ne_zero_of_val_lem (N v)).convex_measure_eq_lem_7200 fun δ => (F.prop_fld_1164 v δ).symm) w
private theorem tendsto_sum_eq_of_prime_lem {f : Fin k → ℕ × Nat.Primes → ℝ} {c : ℝ}
    (h : ∀ v, Tendsto (fun p => f v p / S.lam p.1) R.primeDef_32 (𝓝 c)) :
    Tendsto (fun p => (∑ v, f v p) / S.lam p.1) R.primeDef_32 (𝓝 (k * c)) := by
  simpa only [Finset.sum_div, Fin.sum_const, nsmul_eq_mul] using
    tendsto_finset_sum Finset.univ fun v _ => h v
private theorem tendsto_sum_eq_lem_2 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) {E} (hE : R.ConvexMeasureNs1482 Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.primeDef_126 p.2 ((F.E p.1).z v)) (zmodDef_218 S E α γ w (N v) p)) /
      S.lam p.1) R.primeDef_32 (𝓝 (k * dist (S.K Z w) (S.convex_measure_le_lem_8 a (S.K Z w)))) := by
  refine tendsto_sum_eq_of_prime_lem fun v => ?_
  rw [dist_comm, ← ConvexMeasureNs1562.convex_measure_eq_zero_lem_1068 S.matrixLinearDef_14 (F.g v)]
  exact (S.convex_measure_eq_lem_5120 (F.matrix_linear_eq_lem_1594 v)).tendsto_eq_lem_554 (F.matrix_linear_prop_lem_902 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hE v)
private theorem tendsto_prime_sum_eq_lem : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.A.primeDef_126 p.2 ((F.E p.1).z v))) / S.lam p.1) R.primeDef_32
      (𝓝 (k * norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a (S.K Z w)))) := by
  refine tendsto_sum_eq_of_prime_lem fun v => ?_
  have e := ConvexMeasureNs1562.convex_measure_eq_zero_lem_1068 S.matrixLinearDef_14 (F.g v) (S.convex_measure_le_lem_8 a (S.K Z w)) 0
  rw [ConvexMeasureNs1562.convex_measure_eq_zero_lem_972] at e
  simpa only [e] using (S.convex_measure_eq_lem_5120 (F.matrix_linear_eq_lem_1594 v)).tendsto_eq_lem_524
end MatrixLinearNs1638

theorem matrix_linear_prop_of_coprime_inj_lem (hn : 0 < R.n) (F : S.MatrixLinearNs1638 Z α γ w k N a)
    (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : convexMeasureDef_58) (h₁ : R.ConvexMeasureNs88 s₁)
    (h₂ : R.ConvexMeasureNs88 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ submoduleZmodSubmoduleDef, R.ConvexMeasureNs40 (s₂ • Z α + s₁ • Z γ) submoduleZmodSubmoduleDef) :
    let z₀ := S.K Z w
    let IsMatrixLinearExistsPred212 := dist z₀ (S.convex_measure_le_lem_8 a z₀)
    let m := mass_2 R.n S.κ (fun j => w (α, j)) - mass_2 R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.CoreArithmeticNs42 y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i)) ∧
        ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (F.E i).PolynomialRingsNs1248) ∧
      k * norm_integral_eq_of_measurable_lem z₀ ^ 2 - m - k * IsMatrixLinearExistsPred212 * norm_integral_eq_of_measurable_lem z₀ ≤ norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem z₀ ∧ norm_integral_eq_of_measurable_lem x ≤ k * norm_integral_eq_of_measurable_lem z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤
        IsMatrixLinearExistsPred212 + √(2 * m / k) := by
  intro z₀ IsMatrixLinearExistsPred212 m
  have unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 := hs.mono fun _ hi => hi.1
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.convex_measure_eq_lem_3992
  have h_exp_le_hyp_114 := hE.wittSubspaceDef_454 coeff_ne_zero_of_val_lem (χ := s₁) h₂ unit
  have sizes : ∀ δ, ∃ h_step_hyp_29942, R.ConvexMeasureNs40 (Function.update Z α (s₂ • Z α + s₁ • Z γ) δ) h_step_hyp_29942 :=
    fun δ => by by_cases hδ : δ = α <;> simp [hδ, hL, Exists.intro _ (IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 δ)]
  have hzs := S.convex_measure_eq_lem_6842 sizes h_exp_le_hyp_114 w
  have witt_subspace_eq_of_matrix_zmod_lem : norm_integral_eq_of_measurable_lem (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = norm_integral_eq_of_measurable_lem z₀ := by
    refine tendsto_nhds_unique hzs.tendsto_eq_lem_524
      ((S.convex_measure_eq_lem_6842 (fun δ => ⟨_, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 δ⟩) hE w).tendsto_eq_lem_524.congr' ?_)
    filter_upwards [S.convex_measure_prop_lem_1608, hE.1, h_exp_le_hyp_114.1] with p zeta deriv_norm_eventually_lem point
    rw [core_arithmetic_eq_of_zmod_lem_60 zeta deriv_norm_eventually_lem point w]
  obtain ⟨x, y, rep, statement_type_bridge⟩ := F.IsConvexMeasureExistsPred58.matrix_linear_eq_lem_11928 h₁ h₂ hs
  have red := F.IsConvexMeasureExistsPred58.zmodZmodDef hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep
    (statement_type_bridge.mono fun _ hi => hi.1)
  have polynomial_rings_prop_of_finrank_lem := CoreArithmeticNs1622.tensor_liouville_iff_of_ideal_lem hk red hzs ((sum_eventually_of_inj_lem S hN _ _ s₁ s₂).mono fun _ hp => hp.1)
    (F.tendsto_sum_eq_lem_2 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hE)
    (((tendsto_eq_lem_452 S _).sub (tendsto_eq_lem_452 S _)).congr fun p => (sub_div _ _ _).symm)
    (combinatorics_graph_eventually_of_inj_lem_2 S w hE coeff_ne_zero_of_val_lem hN h₂ unit) (combinatorics_graph_eventually_of_inj_lem S w hn hE coeff_ne_zero_of_val_lem hN hw h₂ unit)
  rw [witt_subspace_eq_of_matrix_zmod_lem] at polynomial_rings_prop_of_finrank_lem
  refine ⟨x, y, rep, statement_type_bridge, polynomial_rings_prop_of_finrank_lem.1.trans ((le_abs_self _).trans
    ((ConvexMeasureNs1358.abs_le_lem_606 x _).trans_eq (by rw [witt_subspace_eq_of_matrix_zmod_lem]))), ?_, polynomial_rings_prop_of_finrank_lem.2⟩
  refine (le_of_tendsto_of_tendsto red.tendsto_eq_lem_524 F.tendsto_prime_sum_eq_lem
    ((sum_eventually_of_inj_lem S hN _ 0 s₁ s₂).mono fun p hp =>
      div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (S.convex_measure_le_lem_1958 a _) (Nat.cast_nonneg k))
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
