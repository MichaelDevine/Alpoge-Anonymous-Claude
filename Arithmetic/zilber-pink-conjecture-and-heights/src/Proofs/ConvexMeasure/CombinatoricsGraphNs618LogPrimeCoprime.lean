module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart36
public import Proofs.WittSubspace.PlacedTensorLiouvilleSubmoduleLeWittPart2
public import Proofs.WittSubspace.PlacedTensorLiouvilleLogSumLePart2
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemCoprimePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogAbsLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
public import Proofs.WittSubspace.AnalyticZeroFreePadicPrimeLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableSuppIntegralPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ConvexMeasureNs806
open MatrixLinearNs110 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k)

theorem log_prime_coprime_lt_lem {Q : ℕ} (hQ : 1 ≤ Q) : ht ((Q : ℤ), (1 : ℤ)) = Real.log Q := by
  simp [ht, Int.natAbs_natCast, Nat.max_eq_left hQ]

theorem submodule_le_of_witt_mvpoly_lem {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.MatrixLinearNs2764 (primeDef p)) {j : ℕ} (hj : j < 2 * E.PolynomialRingsNs1248)
    (s : Finset Nat.Primes) :
    d.deg (E.polynomialRingsDef_1168 (j + 1)) - d.deg (E.polynomialRingsDef_1168 j) + ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) * ht p -
        j * ht p * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) +
        ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (matrixDef_770 p (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) -
        2 * coreArithmeticDef_2634 (2 * j + 1) - 3 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1) ≤
      d.deg ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) := by
  have hw : ∀ e, A.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) := fun e => MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin e
  have h1 := d.log_sum_le_of_matrix_prime_lem (ν := ConvexMeasureNs.triv A) (matrixDef_770 p (j + 1)) (hw (j + 1)) s
    (by simp [ConvexMeasureNs.triv])
  have h2 := WittSubspaceNs838.matrix_linear_le_of_coprime_lem_4 d (ConvexMeasureNs.triv A) hc (hw j)
  have h3 := WittSubspaceNs838.witt_subspace_le_of_coprime_lem_2 d E hc hp hj
  rw [WittSubspaceNs838.matrix_linear_eq_lem_1350 E hp j, WittSubspaceNs838.matrix_linear_eq_lem_11474 E hp j] at h1
  simp only [ConvexMeasureNs62.convex_measure_eq_lem_5944] at h1 h2
  linarith

theorem artin_galois_eq_lem_1562 {p : ℤ × ℤ} (hp : E.MatrixLinearNs2764 (primeDef p)) (j : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) = E.rho (j + 1) := by
  rw [← WittSubspaceNs838.matrix_linear_eq_lem_11474 E hp j]
  have h0 : primeDef p ≠ 0 := hp.1
  have := (E.toData2.matrixLinearDef_1052 (j + 1)).convex_measure_ne_zero_lem_90 h0
  rw [E.toData2.matrix_le_lem_62 (j + 1) hp, E.toData2.matrix_linear_eq_lem_7864] at this
  simpa [MatrixLinearNs110.IsAbsExistsPred156, WittSubspaceNs838.matrix_linear_eq_lem_1740] using this

theorem artin_galois_eq_lem_6542 (j : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1)) = ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) + E.rho (j + 1) := by
  simp [ConvexMeasureNs2026.Data2.rho]

theorem artin_galois_le_lem_2312 (e : ℕ) : e * E.rho e - (E.toData2.matrixLinearDef_1052 e).matrix_linear_le_lem_12 ≤ ConvexMeasureNs826.matrixLinearDef_900 (E.toData2.matrix_linear_le_lem_2438 e e) := by
  have hm := (E.toData2.matrixLinearDef_1052 e).convex_measure_eq_of_mono_lem_38
  have ht := (E.toData2.matrix_linear_le_lem_1820 e).tendsto_prop_of_matrix_lem
  have := hm.ge_of_tendsto ht e
  rw [E.toData2.matrix_linear_eq_lem_7864] at this
  have hb : (E.toData2.matrixLinearDef_1052 e).b e = E.toData2.matrix_linear_le_lem_2438 e e := rfl
  rw [hb] at this
  linarith

theorem sum_mem_of_coprime_lem_2 {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.MatrixLinearNs2764 (primeDef p)) :
    d.D (E.convex_measure_eq_lem_120 (primeDef p)) = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), -d.deg ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) := by
  have := CombinatoricsGraphSumsNs.sum_mem_of_coprime_lem_6 d E hc
  rwa [E.toData2.convex_measure_ne_zero_lem_170 hp] at this

theorem sum_le_lem_52 {p : ℚ × ℚ} (hp : p ≠ 0) :
    E.matrixLinearDef_38.matrix_linear_le_lem_12 ≤ ∑ v, tensorLiouvilleDef_126 (E.z v) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (-(E.g v 0 1), E.g v 0 0)) - norm_integral_eq_of_measurable_lem (E.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 := by
  have h1 := E.toData2.convex_measure_eq_lem_2138
  have h2 := E.matrixLinearDef_38.matrix_linear_le_lem_1108 hp
  have h3 : ∀ v, E.matrixLinearDef_38.matrixDef_630 (E.g v) (E.z v) (E.R v) ≤ tensorLiouvilleDef_126 (E.z v) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (ConvexMeasureNs2026.matrix_linear_le_lem_220 (E.det v) E.matrixLinearDef_38 (E.z v) (E.R v) (E.int v)).2
  simp only [ConvexMeasureNs2026.Data2.PolynomialRingsLemmasNs] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem log_sum_le_lem_60 (hR : 1 ≤ E.PolynomialRingsNs1248) :
    ∑ v, -d.D (E.z v) - 90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ d.deg (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) := by
  have := CoreArithmeticFieldNs48.log_sum_le_of_prime_lem_22 E d hR (e := 2 * E.PolynomialRingsNs1248) (by omega) ∅
  simpa using this

theorem convex_measure_eq_zero_lem_1106 : d.deg (E.polynomialRingsDef_1168 0) = 0 := by
  have : E.polynomialRingsDef_1168 0 = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  rw [this, ← ConvexMeasureNs62.convex_measure_eq_lem_5944 d, ConvexMeasureNs62.convex_measure_eq_zero_lem_26]

theorem convex_measure_eq_lem_7574 (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]) (Q : ℕ) (v : Fin k) :
    E.u v ((Q : ℤ), (1 : ℤ)) = (Q : ℤ) + (v : ℕ) := by
  simp [MatrixLinearNs110.WittSubspaceNs624.u, hg v]

theorem log_prime_sum_le_lem_12 (d : ConvexMeasureNs62 A) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e)
    (he : e ≤ 2 * E.PolynomialRingsNs1248) :
    ∃ s : Finset Nat.Primes, Real.log Q * (ConvexMeasureNs826.matrixLinearDef_900 (E.matrix_linear_le_lem_2438 e e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) ≤
      ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (matrixDef_770 ((Q : ℤ), (1 : ℤ)) e) (E.polynomialRingsDef_1168 e) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.MatrixLinearNs2764 (primeDef ((Q : ℤ), (1 : ℤ))) := ConvexMeasureNs64.convex_measure_prop_lem_1652 E hg hQ
  obtain ⟨c, hc0, hcs, hτ⟩ := padic_val_prime_le_of_coprime_lem E hc hp he₁ he
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (WittSubspaceNs838.padic_val_prime_abs_ne_zero_lem_2 (WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp v)).toFinset with hs
  refine ⟨s, ?_⟩
  have hw : A.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) := MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin e
  have hfin : ∀ ℓ : Nat.Primes, A.matrixMatrixPrimeDef ℓ (matrixDef_770 ((Q : ℤ), (1 : ℤ)) e) (E.polynomialRingsDef_1168 e) ≠ ⊤ :=
    fun ℓ => MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v ≤
      A.matrixMatrixPrimeDef_2 ℓ (matrixDef_770 ((Q : ℤ), (1 : ℤ)) e) (E.polynomialRingsDef_1168 e) := fun ℓ => by
    rw [MatrixLinearNs110.matrix_ne_lem_22]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have diff_on_diff_exists_lem_8 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ := by
    intro v
    rw [WittSubspaceNs838.log_sum_mem_of_prime_lem_4 (s := s) (u := E.u v ((Q : ℤ), (1 : ℤ))) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    rw [convex_measure_eq_lem_7574 E hg Q v]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  calc Real.log Q * (ConvexMeasureNs826.matrixLinearDef_900 (E.matrix_linear_le_lem_2438 e e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) = ∑ v, c v * Real.log Q := by
        rw [← hcs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (matrixDef_770 ((Q : ℤ), (1 : ℤ)) e) (E.polynomialRingsDef_1168 e) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (diff_on_diff_exists_lem_8 ℓ)

theorem mono_abs_le_lem_30 {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') : coreArithmeticDef_2634 m ≤ coreArithmeticDef_2634 m' := by
  unfold coreArithmeticDef_2634
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
  have hl : Real.log (2 * m) ≤ Real.log (2 * m') := Real.log_le_log (by positivity) (by linarith)
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  exact mul_le_mul hmm hl h_ne_zero_hyp_608 (by linarith)

theorem log_le_lem_1224 (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {j : ℕ}
    (hj : j < 2 * E.PolynomialRingsNs1248) :
    d.deg (E.polynomialRingsDef_1168 (j + 1)) - d.deg (E.polynomialRingsDef_1168 j) - Real.log Q * (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 -
        5 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1) ≤ d.deg ((E.convex_measure_eq_lem_120 (primeDef ((Q : ℤ), (1 : ℤ)))).step (E.PolynomialRingsNs1248 - j)) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.MatrixLinearNs2764 (primeDef ((Q : ℤ), (1 : ℤ))) := ConvexMeasureNs64.convex_measure_prop_lem_1652 E hg hQ
  obtain ⟨s, hs⟩ := log_prime_sum_le_lem_12 E d hg hQ (e := j + 1) (by omega) (by omega)
  have h := submodule_le_of_witt_mvpoly_lem d E hc hp hj s
  rw [artin_galois_eq_lem_1562 E hp j, log_prime_coprime_lt_lem hQ] at h
  have h3 := artin_galois_le_lem_2312 E (j + 1)
  have h4 := artin_galois_eq_lem_6542 E j
  have hm : coreArithmeticDef_2634 (2 * j + 1) ≤ coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1) := mono_abs_le_lem_30 (by omega) (by omega)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  push_cast at h5 h
  nlinarith

theorem convex_measure_eq_lem_6566 {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.PolynomialRingsNs1248 : ℝ) - j - 1) (E.PolynomialRingsNs1248 - j)) :
    E.toData2.IsArtinGaloisLtPred2 a = j + 1 := by
  have hc : ⌈a⌉ = (E.PolynomialRingsNs1248 : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, hc]
  omega

theorem sum_le_lem_614 : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 ≤ E.matrixLinearDef_38.matrix_linear_le_lem_12 := by
  set f : ℝ → ℝ := fun a => (E.matrixLinearDef_38.step a).matrix_linear_le_lem_12 with hf
  have core_arithmetic_eq_zero_lem_46 : ∀ a, 0 ≤ f a := fun a => ConvexMeasureNs2026.MatrixLinearNs1896.tendsto_le_lem_40 _
  have hint : Integrable f := ConvexMeasureNs2026.ConvexMeasureNs2050.integrable_mono_eq_lem E.matrixLinearDef_38
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.PolynomialRingsNs1248 : ℝ) - j - 1) (E.PolynomialRingsNs1248 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.PolynomialRingsNs1248)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have zmodDef_48 : ∀ j, ∫ a in s j, f a = (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12)
      (fun a ha => by simp only [hf]; rw [show E.matrixLinearDef_38.step a = E.toData2.matrixLinearDef_1052 (E.toData2.IsArtinGaloisLtPred2 a) from rfl,
        convex_measure_eq_lem_6566 E ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12
      = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (zmodDef_48 j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall core_arithmetic_eq_zero_lem_46)
    _ = E.matrixLinearDef_38.matrix_linear_le_lem_12 := rfl

end ConvexMeasureNs806

theorem log_sum_le_lem_66 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} (hA : d.IsLogLePred30 2000) {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k)
    {R Q : ℕ} (hk : 1 ≤ k) (hR1 : 1 ≤ R) (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R) (hH : E.H = k)
    (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.convex_measure_eq_lem_120 (primeDef (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (∑ v, tensorLiouvilleDef_126 (E.z v) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef (-((v : ℕ) : ℤ), 1))) -
        norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))) ^ 2) +
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
  classical
  set p : ℤ × ℤ := ((Q : ℤ), (1 : ℤ)) with h_step_hyp_13888
  have hc : IsCoprime p.1 p.2 := isCoprime_one_right
  have hp : E.MatrixLinearNs2764 (primeDef p) := ConvexMeasureNs64.convex_measure_prop_lem_1652 E hg hQ
  have h_eq_hyp_1778 : E.PolynomialRingsNs1248 = k * R := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h_step_hyp_14040 : 1 ≤ E.PolynomialRingsNs1248 := by rw [h_eq_hyp_1778]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have hD := ConvexMeasureNs806.sum_mem_of_coprime_lem_2 d E hc hp
  have hsum : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), -d.deg ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) ≤
      ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (-(d.deg (E.polynomialRingsDef_1168 (j + 1)) - d.deg (E.polynomialRingsDef_1168 j)) +
        Real.log Q * (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 + 5 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1)) :=
    Finset.sum_le_sum fun j hj => by
      have := ConvexMeasureNs806.log_le_lem_1224 d E hg hQ (Finset.mem_range.1 hj)
      linarith
  have h_finrank_sum_mem_hyp : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (d.deg (E.polynomialRingsDef_1168 (j + 1)) - d.deg (E.polynomialRingsDef_1168 j)) =
      d.deg (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) - d.deg (E.polynomialRingsDef_1168 0) := Finset.sum_range_sub (fun j => d.deg (E.polynomialRingsDef_1168 j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (-(d.deg (E.polynomialRingsDef_1168 (j + 1)) - d.deg (E.polynomialRingsDef_1168 j)) +
        Real.log Q * (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 + 5 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1)) =
      -(d.deg (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) - d.deg (E.polynomialRingsDef_1168 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 +
        ((2 * E.PolynomialRingsNs1248 : ℕ) : ℝ) * (5 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, h_finrank_sum_mem_hyp, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD] at hsum
  have hΓ := ConvexMeasureNs806.log_sum_le_lem_60 d E h_step_hyp_14040
  rw [Finset.sum_neg_distrib] at hΓ
  have h_le_hyp_12266 := ConvexMeasureNs806.convex_measure_eq_zero_lem_1106 d E
  have matrix_linear_eq_lem_5466 := ConvexMeasureNs806.sum_le_lem_614 E
  have h_le_hyp_6706 := ConvexMeasureNs806.sum_le_lem_52 E (p := primeDef p) hp.1
  rw [E.toData2.convex_measure_ne_zero_lem_170 hp] at h_le_hyp_6706
  have coreArithmeticDef_2740 : ∀ v, (-(E.g v 0 1), E.g v 0 0) = primeDef (-((v : ℕ) : ℤ), 1) := fun v => by
    simp [E.cast v, hg v, matrixMatrixDef_262, primeDef]
  simp only [coreArithmeticDef_2740] at h_le_hyp_6706
  have h_finrank_eq_hyp_24 := WittSubspaceNs838.log_abs_le_lem_158 E.PolynomialRingsNs1248
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_12870 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have h_eq_hyp_4054 : (E.PolynomialRingsNs1248 : ℝ) = k * R := by exact_mod_cast h_eq_hyp_1778
  have h_ne_zero_hyp_174 : (E.H : ℝ) = k := by exact_mod_cast hH
  have h_log_le_hyp_508 : 0 ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := Real.log_nonneg (by nlinarith)
  have h_log_le_hyp_1004 : Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [h_ne_zero_hyp_174, h_eq_hyp_4054]; exact Real.log_le_log (by positivity) (by nlinarith)
  have h_log_le_hyp_1030 : Real.log (2 * E.PolynomialRingsNs1248) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [h_eq_hyp_4054]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hcast : ((2 * E.PolynomialRingsNs1248 : ℕ) : ℝ) = 2 * (E.PolynomialRingsNs1248 : ℝ) := by push_cast; ring
  rw [hcast] at h_finrank_eq_hyp_24 hsum
  have prop_fld_1940 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hsq : (E.PolynomialRingsNs1248 : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [h_eq_hyp_4054]; ring
  have hA : 90 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤
      90 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left h_log_le_hyp_1004 (by positivity)
  have hB : 200 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) ≤
      200 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left h_log_le_hyp_1030 (by positivity)
  have hC : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) ≤
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    have : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) ≤ 2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 := by
      have h_le_hyp_668 : 0 ≤ (R : ℝ) ^ 2 := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this h_log_le_hyp_508
  have h_eq_hyp_6578 := mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_5466.trans h_le_hyp_6706) hL
  rw [h_le_hyp_12266] at hsum
  linarith

end AnalyticZeroFree
