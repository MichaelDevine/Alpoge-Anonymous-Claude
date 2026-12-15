module

public import Proofs.ConvexMeasure.MatrixLinearNs370TwoConvexMeasureNs90
public import Proofs.ConvexMeasure.MatrixLinearNs370AbsExistsPred256
import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart2
import Proofs.CoreArithmetic.ConvexMeasureNs2046CoreArithmeticMem
import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

omit [W.IsDense] in
private theorem convex_measure_exists_lem_112 (D : ConvexMeasureNs90 W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod p}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : convexMeasureDef_312, ∀ γ, ConvexMeasureNs1140 p γ → ∀ α, g • D.zmod_eq_of_measurable_lem_2 γ (artinGaloisDef_50 p (n α)) = D.zmod_eq_of_measurable_lem_2 γ (E α) := by
  have names := convex_measure_eq_lem_5760 (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((convex_measure_iff_lem_316.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

set_option linter.unusedSectionVars false in
theorem ConvexMeasureNs90.power_2 (D : ConvexMeasureNs90 W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → towerBound → ZMod p} {E' : (Σ α, Fin (q α)) → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω a => E' a ω) : ∃ (M₀ : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (φ ψ : M₀.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170)
      (hφ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
      (hψ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (ψ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // ConvexMeasureNs1140 p γ} → M₀.F), FilteredRingGrading.ConvexMeasureNs1104 x x' ∧ ∀ α γ,
        ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x (α, γ)) = D.zmod_eq_of_measurable_lem_2 γ.1 (E α) ∧ ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => D.zmod_eq_of_measurable_lem_2 (γ.1 ∘ IsAbsExistsPred256 p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := ConvexMeasureNs2046.core_arithmetic_eq_lem_20384 σ
  obtain ⟨t, ht⟩ := ConvexMeasureNs2046.core_arithmetic_eq_lem_20384 (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := ConvexMeasureNs2046.core_arithmetic_exists_lem_1154 hq hs ht D
  obtain ⟨g, hg⟩ := convex_measure_exists_lem_112 D hE hs.inj_exists_lem
  obtain ⟨g', hg'⟩ := convex_measure_exists_lem_112 D h_exp_le_hyp_114 ht.inj_exists_lem
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.prop_fld_1460 g Unit _).trans (hφ S),
    fun S => (W.prop_fld_1460 g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', abs_eq_lem_178, hg' _ (ConvexMeasureNs2046.convex_measure_eq_zero_lem_632 γ.2 pos)]
theorem convex_measure_eq_of_log_lem_8 (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (IsAbsExistsPred256 p √2) = m) : m = zmodDef_38 p :=
  ConvexMeasureNs2046.convex_measure_eq_of_log_lem_4 hp m h0 h1 h

private theorem prime_eq_lem_254 (n : ℕ) : MatrixLinearNs1134 (artinGaloisDef_50 p n) :=
  (convex_measure_iff_lem_316.1 (convex_measure_eq_lem_5760 (Fact.out : p.Prime).two_le ⟨fun _ : Unit => n, fun _ _ _ => rfl⟩)).1 ()
private theorem prime_integral_eq_lem : MatrixLinearNs1134 fun ω (l : Fin 2) => artinGaloisDef_50 p l ω :=
  convex_measure_eq_lem_5760 (Fact.out : p.Prime).two_le Fin.valEmbedding

private theorem integral_eq_lem_474 (D : ConvexMeasureNs90 W) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin 2 => D.zmod_eq_of_measurable_lem_2 γ (artinGaloisDef_50 p l)) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat prime_integral_eq_lem
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ (artinGaloisDef_50 p 0)) (D.zmod_eq_of_measurable_lem_2 γ (artinGaloisDef_50 p 1)) = 0 := by
    have := (D.B ConvexMeasureNs2046.all).integral_ne_zero_of_lin_indep_zmod_lem hγ hγ (ConvexMeasureNs2046.lin_indep_zmod_eq_lem_4 zero_ne_one)
    rwa [D.link _ _ _ hγ (matrix_linear_ne_zero_lem _), D.link _ _ _ hγ (matrix_linear_ne_zero_lem _), e, e, matrix_linear_eq_lem_716, matrix_linear_eq_lem_716] at this
  have IsCombinatoricsGraphLtPred14 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.convex_measure_eq_lem_4176 zero_ne_one fun l => mem γ l hγ, IsCombinatoricsGraphLtPred14, convex_measure_eq_zero_lem_830, convex_measure_eq_lem_2852, convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266,
    D.integral_eq_lem_164 hγ hγ (prime_eq_lem_254 _), D.integral_eq_lem_164 hγ hγ (prime_eq_lem_254 _)]
  exact (congrArg (_ + 2 * ·) matrix_linear_eq_zero_lem_1342).trans (by ring)

private theorem integral_eq_lem_452 (D : ConvexMeasureNs90 W) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, (γ (IsAbsExistsPred256 p √2 μ) * γ (IsAbsExistsPred256 p √2 μ) : ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := D.power_2 (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => artinGaloisDef_50 p 0)
    (E' := fun a => artinGaloisDef_50 p a.2) ((prime_eq_lem_254 0).comp (convex_measure_eq_lem_4216 (Equiv.funUnique Unit _).symm))
    (prime_integral_eq_lem.comp (convex_measure_eq_lem_4216 ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((convex_measure_eq_lem_3402 φ hφ (x ((), ⟨γ, hγ⟩))).trans (convex_measure_eq_lem_3402 ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← convex_measure_eq_zero_lem_266, D.integral_eq_lem_164 hγ hγ (prime_eq_lem_254 0), convex_measure_eq_lem_6884, mul_pow, integral_eq_lem_474 D (ConvexMeasureNs2046.convex_measure_eq_zero_lem_632 hγ (by positivity))] at e
  simpa using e

theorem ConvexMeasureNs90.convex_measure_eq_lem_2316 (D : ConvexMeasureNs90 W) (hp : 3 ≤ p) : D.m = zmodDef_38 p := by
  obtain ⟨fin, supp, mass⟩ := D.log_eq_zero_lem_28
  refine convex_measure_eq_of_log_lem_8 hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := integral_eq_lem_452 D ((ConvexMeasureNs1140.const 1).convex_measure_prop_of_measurable_lem_4 hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (ConvexMeasureNs2046.measurable_eq_lem_40 _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (ConvexMeasureNs2046.measurable_eq_lem_40 _ hA)]
  rfl

end PlacedTensorLiouville.MatrixLinearNs370
