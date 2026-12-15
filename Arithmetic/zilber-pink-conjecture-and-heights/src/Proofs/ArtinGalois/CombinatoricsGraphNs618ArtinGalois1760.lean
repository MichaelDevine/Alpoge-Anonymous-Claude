module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart77
import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNe
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNePart2
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart96
import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticIff
import Proofs.CombinatoricsGraph.ConvexMeasureNs72ConvexMeasureNe
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
import Proofs.CombinatoricsGraph.ConvexMeasureNs72ShiftZmodLe72Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart24
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field



open ArtinGaloisNs3180

namespace CombinatoricsGraphNs232.ArtinGaloisNs2816
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}
  (T : w.ArtinGaloisNs2816 ω Y ζ)

theorem artin_galois_prop_lem_1760 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    MatrixLinearNs1134 (T.artinGaloisDef_634 β N') := by
  have hM := card_exists_lem_74 w hY hN
  haveI : NeZero (w.cardDef_12 Y N') := ⟨by omega⟩
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 Y 0) (artinGaloisDef_50 (w.cardDef_12 Y N') 1)) :=
    convex_measure_iff_lem_102.2 ⟨ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 hY 0, ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 hM 1, ConvexMeasureNs72.combinatorics_graph_le_lem_1764 (core_arithmetic_ne_lem_32 (by norm_num))⟩
  exact convex_measure_eq_lem_4042 h (T.IsSuppAbsLePred β N')

theorem artin_galois_prop_lem_3030 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    MatrixLinearNs1134 (T.artinGaloisDef_460 β N') := by
  have hM := card_exists_lem_74 w hY hN
  haveI : NeZero (w.cardDef_12 Y N') := ⟨by omega⟩
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 Y 0) (artinGaloisDef_50 (w.cardDef_12 Y N') 2)) :=
    convex_measure_iff_lem_102.2 ⟨ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 hY 0, ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 hM 2, ConvexMeasureNs72.combinatorics_graph_le_lem_1764 (core_arithmetic_ne_lem_32 (by norm_num))⟩
  exact convex_measure_eq_lem_4042 h (T.IsSuppAbsLePred β N')

theorem combinatorics_graph_eq_lem_6060 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    IsConvexMeasureEqPred184 (IsPrimeLePred116 (w.artinGaloisDef_768 Y N')) (mvpoly_poly_eq_lem_28 (T.artinGaloisDef_634 β N') (T.artinGaloisDef_460 β N')) := by
  have hM := card_exists_lem_74 w hY hN
  haveI : NeZero (w.cardDef_12 Y N') := ⟨by omega⟩
  intro o o' h
  have h1 : T.artinGaloisDef_634 β N' o = T.artinGaloisDef_634 β N' o' := congrArg Prod.fst h
  have h2 : T.artinGaloisDef_460 β N' o = T.artinGaloisDef_460 β N' o' := congrArg Prod.snd h
  have e1 : (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 (w.cardDef_12 Y N') 1 o) = (artinGaloisDef_50 Y 0 o', artinGaloisDef_50 (w.cardDef_12 Y N') 1 o') :=
    (T.IsSuppAbsLePred β N').injective h1
  have e2 : (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 (w.cardDef_12 Y N') 2 o) = (artinGaloisDef_50 Y 0 o', artinGaloisDef_50 (w.cardDef_12 Y N') 2 o') :=
    (T.IsSuppAbsLePred β N').injective h2
  simp only [Prod.mk.injEq] at e1 e2
  funext ⟨m, hm⟩
  simp only [CombinatoricsGraphNs232.artinGaloisDef_768, AnalyticZeroFree.coreArithmeticDef_112, Finset.mem_insert, Finset.mem_singleton] at hm
  show o m = o' m
  rcases hm with rfl | rfl | rfl
  · have e := e1.1
    rw [ConvexMeasureNs72.combinatorics_graph_le_lem_650 hY, ConvexMeasureNs72.combinatorics_graph_le_lem_650 hY] at e
    exact (ConvexMeasureNs72.coreArithmeticDef_646 _ _).injective e
  · have e := e1.2
    rw [ConvexMeasureNs72.combinatorics_graph_le_lem_650 hM, ConvexMeasureNs72.combinatorics_graph_le_lem_650 hM] at e
    exact (ConvexMeasureNs72.coreArithmeticDef_646 _ _).injective e
  · have e := e2.2
    rw [ConvexMeasureNs72.combinatorics_graph_le_lem_650 hM, ConvexMeasureNs72.combinatorics_graph_le_lem_650 hM] at e
    exact (ConvexMeasureNs72.coreArithmeticDef_646 _ _).injective e

theorem artin_galois_eq_lem_5080 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (i : Fin 2) : Loc (T.V β N' i) := by
  have hU := artin_galois_prop_lem_1272 T β N'
  have hU' := artin_galois_prop_lem_2026 T β N'
  fin_cases i
  · exact (galois_le_lem_6 Y (w.cardDef_12 Y N')).convex_measure_eq_lem_7476 hU
  · refine (galois_le_lem_6 Y (w.cardDef_12 Y N')).convex_measure_eq_lem_7476 fun o o' h => ?_
    simp only [CombinatoricsGraphNs232.ArtinGaloisNs2816.V, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hU o o' h, hU' o o' h]

theorem artin_galois_prop_lem_3050 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) : IsConvexMeasureEqPred184 (T.ConvexMeasureSitesNs β N' l) (IsPrimeLePred116 (w.artinGaloisDef_768 Y N')) := by
  have hf := artin_galois_prop_lem_1318 T β N' l
  intro o o' h
  refine hf o o' ?_
  have g : ∀ (q k : ℕ), val_iff_lem_8 q k ∈ w.artinGaloisDef_768 Y N' → artinGaloisDef_50 q k o = artinGaloisDef_50 q k o' := by
    intro q k hk
    have := congrFun h ⟨val_iff_lem_8 q k, hk⟩
    simp only [artinGaloisDef_50]
    exact congrArg (fun x : Fin _ => ((x : ℕ) : ZMod q)) this
  have m0 : val_iff_lem_8 Y 0 ∈ w.artinGaloisDef_768 Y N' := by simp [CombinatoricsGraphNs232.artinGaloisDef_768, AnalyticZeroFree.coreArithmeticDef_112]
  have m1 : val_iff_lem_8 (w.cardDef_12 Y N') 1 ∈ w.artinGaloisDef_768 Y N' := by simp [CombinatoricsGraphNs232.artinGaloisDef_768, AnalyticZeroFree.coreArithmeticDef_112]
  have log_sum_prod_exists_lem : val_iff_lem_8 (w.cardDef_12 Y N') 2 ∈ w.artinGaloisDef_768 Y N' := by simp [CombinatoricsGraphNs232.artinGaloisDef_768, AnalyticZeroFree.coreArithmeticDef_112]
  simp only [det_eq_lem_342, mvpoly_poly_eq_lem_28, g _ _ m0, g _ _ m1, g _ _ log_sum_prod_exists_lem]

open Heights.ConvexMeasureNs320 in
theorem log_sqrt_le_lem_48 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (l : Bool × 𝓞 L) :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (T.ConvexMeasureSitesNs β N' l)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.cardDef_12 Y N')) := by
  have hM := card_exists_lem_74 w hY hN
  haveI : NeZero (w.cardDef_12 Y N') := ⟨by omega⟩
  set M := w.cardDef_12 Y N' with h_step_hyp_22732
  have hloc := galois_le_lem_6 Y M
  have hf := artin_galois_prop_lem_1318 T β N' l
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hH : PlacedTensorLiouville.MatrixLinearNs370.H (det_eq_lem_342 Y M) ≤ 2 * Real.log ((Y : ℝ) * M) := by
    have h := log_card_le_lem_28 hloc
    have hc : (Fintype.card (ZMod Y × ZMod M × ZMod M) : ℝ) = (Y : ℝ) * M * M := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * M * M) = Real.log Y + Real.log M + Real.log M := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * M) = Real.log Y + Real.log M :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg h_le_hyp_11368, Real.log_nonneg hM1]
  have e := convex_measure_eq_lem_5852 (W := W) (hloc.convex_measure_eq_lem_7476 hf)
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (log_card_sum_le_lem_82 hloc hf).trans hH))

theorem disjoint_eq_lem_2 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (T.V β N' 0) = (fun o => T.V β N' 0 o + T.V β N' 1 o) ∧
      convex_measure_eq_lem_1760 g (T.V β N' 1) = fun o => -T.V β N' 1 o := by
  classical
  set M := w.cardDef_12 Y N' with h_step_hyp_22732
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = M - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, convexMeasureDef_94 τ (convexMeasureDef_94 τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = M - 2
    · (simp only [convexMeasureDef_94, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [convexMeasureDef_94, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({val_iff_lem_8 M 1, val_iff_lem_8 M 2} : Finset CombinatoricsGraphNs16), convexMeasureDef_94 τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = M - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [convexMeasureDef_94, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [convexMeasureDef_94, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : convexMeasureDef_312 := ⟨convexMeasureDef_264 τ, ⟨_, CombinatoricsGraphNs104.combinatorics_graph_prop_lem_314 inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : towerBound), convex_measure_eq_lem_1760 g (artinGaloisDef_50 q l) o = ((o (convexMeasureDef_94 τ (val_iff_lem_8 q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [convex_measure_eq_lem_1760, Function.comp, artinGaloisDef_50, g]
    rw [CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152]
  have e1 : convexMeasureDef_94 τ (val_iff_lem_8 M 1) = val_iff_lem_8 M 2 := by
    (simp only [convexMeasureDef_94, val_iff_lem_8, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : convexMeasureDef_94 τ (val_iff_lem_8 M 2) = val_iff_lem_8 M 1 := by
    (simp only [convexMeasureDef_94, val_iff_lem_8, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : convexMeasureDef_94 τ (val_iff_lem_8 Y 0) = val_iff_lem_8 Y 0 := by
    by_cases h : Y - 2 = M - 2
    · (simp only [convexMeasureDef_94, val_iff_lem_8, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [convexMeasureDef_94, val_iff_lem_8, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, artinGaloisDef_50 M 1 (g.1.symm o) = artinGaloisDef_50 M 2 o := by
    intro o
    have := hc M 1 o
    rw [e1] at this
    rw [show artinGaloisDef_50 M 1 (g.1.symm o) = convex_measure_eq_lem_1760 g (artinGaloisDef_50 M 1) o from rfl, this]
    rfl
  have h2 : ∀ o, artinGaloisDef_50 M 2 (g.1.symm o) = artinGaloisDef_50 M 1 o := by
    intro o
    have := hc M 2 o
    rw [e2] at this
    rw [show artinGaloisDef_50 M 2 (g.1.symm o) = convex_measure_eq_lem_1760 g (artinGaloisDef_50 M 2) o from rfl, this]
    rfl
  have h0 : ∀ o, artinGaloisDef_50 Y 0 (g.1.symm o) = artinGaloisDef_50 Y 0 o := by
    intro o
    have := hc Y 0 o
    rw [e0] at this
    rw [show artinGaloisDef_50 Y 0 (g.1.symm o) = convex_measure_eq_lem_1760 g (artinGaloisDef_50 Y 0) o from rfl, this]
    rfl
  have hU : ∀ o, T.U β N' (g.1.symm o) = T.U' β N' o := by
    intro o
    show core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 (g.1.symm o), artinGaloisDef_50 M 1 (g.1.symm o))) =
      core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 M 2 o))
    rw [h0 o, h1 o]
  have hU' : ∀ o, T.U' β N' (g.1.symm o) = T.U β N' o := by
    intro o
    show core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 (g.1.symm o), artinGaloisDef_50 M 2 (g.1.symm o))) =
      core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 M 1 o))
    rw [h0 o, h2 o]
  refine ⟨g, ?_, ?_⟩
  · funext o
    show T.V β N' 0 (g.1.symm o) = T.V β N' 0 o + T.V β N' 1 o
    simp only [CombinatoricsGraphNs232.ArtinGaloisNs2816.V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU]
    ring
  · funext o
    show T.V β N' 1 (g.1.symm o) = -T.V β N' 1 o
    simp only [CombinatoricsGraphNs232.ArtinGaloisNs2816.V, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU, hU']
    ring

theorem prime_exists_lem_16 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes}
    (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (h_step_hyp_31808 : Y < (P : ℕ)) {n : ℕ} (hmN : (P : ℕ) ^ n ≤ N') :
    ∃ E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E 0) (E 1)) ∧
      Indep (E 1) (mvpoly_poly_eq_lem_28 (T.V β N' 0) (E 0)) ∧
      ∀ i, card_abs_prod_le_lem (fun o => E i o ≠ w.matrix_linear_exists_lem_470 P n (T.V β N' i o)) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  have hM := card_exists_lem_74 w hY hN
  haveI : NeZero (w.cardDef_12 Y N') := ⟨by omega⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set M := w.cardDef_12 Y N' with h_step_hyp_22732
  obtain ⟨h_step_hyp_6476, h_step_hyp_27840⟩ := (CombinatoricsGraphNs232.prime_exists_lem_16 w hP (n := n) (β := β) (T.artin_galois_prop_lem_1760 β hY hN)).choose_spec
  set E₀ := (CombinatoricsGraphNs232.prime_exists_lem_16 w hP (n := n) (β := β) (T.artin_galois_prop_lem_1760 β hY hN)).choose
  set R₀ : towerBound → ZMod ((P : ℕ) ^ n) := fun o => w.matrix_linear_exists_lem_470 P n (T.U β N' o) with hR₀
  have h_step_hyp_47318 : IsConvexMeasureEqPred184 R₀ (det_eq_lem_342 Y M) := fun o o' h => by
    simp only [hR₀]
    rw [artin_galois_prop_lem_1272 T β N' o o' h]
  have h_step_hyp_6732 : Loc R₀ := (galois_le_lem_6 Y M).convex_measure_eq_lem_7476 h_step_hyp_47318
  obtain ⟨PolynomialRingsNs1206, U₁, hdis, h_step_hyp_132, -, h_step_hyp_15652, h_finite_hyp_56⟩ :=
    ConvexMeasureNs72.disjoint_exists_lem_30 (Z := fun _ : towerBound => ()) h_step_hyp_6732 h_step_hyp_6476 (ConvexMeasureNs72.convex_measure_eq_lem_6748 h_step_hyp_6476.1) (w.artinGaloisDef_768 Y N')
  set W := mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 Y 0) (artinGaloisDef_50 M 1)) (IsPrimeLePred116 U₁) with h_eq_hyp_5796
  have h_step_hyp_27062 : DependsOn W ((({val_iff_lem_8 Y 0} ∪ {val_iff_lem_8 M 1}) ∪ U₁ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_56
      (CombinatoricsGraphNs104.convex_measure_prop_lem_56 (ConvexMeasureNs72.zmod_le_lem_72 Y 0) (ConvexMeasureNs72.zmod_le_lem_72 M 1))
      (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 U₁)
  have h_step_hyp_50406 : Loc W := ⟨_, h_step_hyp_27062⟩
  have h_card_ne_zero_hyp_2 : val_iff_lem_8 M 2 ∈ w.artinGaloisDef_768 Y N' := by simp [CombinatoricsGraphNs232.artinGaloisDef_768, AnalyticZeroFree.coreArithmeticDef_112, h_step_hyp_22732]
  have h2U : val_iff_lem_8 M 2 ∉ U₁ := Finset.disjoint_left.1 hdis h_card_ne_zero_hyp_2
  have h_le_hyp_4652 : Indep (artinGaloisDef_50 M 2) W := by
    refine convex_measure_prop_of_disjoint_lem_2 (ConvexMeasureNs72.zmod_le_lem_72 M 2) h_step_hyp_27062 ?_
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨core_arithmetic_ne_lem_32 (by norm_num), core_arithmetic_ne_lem_32 (by norm_num)⟩, h2U⟩
  have h_step_hyp_32010 : IsConvexMeasureEqPred184 R₀ W := fun o o' h => by
    have h0 : artinGaloisDef_50 Y 0 o = artinGaloisDef_50 Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : artinGaloisDef_50 M 1 o = artinGaloisDef_50 M 1 o' := congrArg (fun x => x.1.2) h
    show w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 M 1 o))) =
      w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 o', artinGaloisDef_50 M 1 o')))
    rw [h0, h1]
  have hZW : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (T.V β N' 0) PolynomialRingsNs1206) W := fun o o' h => by
    have h0 : artinGaloisDef_50 Y 0 o = artinGaloisDef_50 Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : artinGaloisDef_50 M 1 o = artinGaloisDef_50 M 1 o' := congrArg (fun x => x.1.2) h
    have ht : IsPrimeLePred116 U₁ o = IsPrimeLePred116 U₁ o' := congrArg Prod.snd h
    have hV : T.V β N' 0 o = T.V β N' 0 o' := by
      show core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 M 1 o)) =
        core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 o', artinGaloisDef_50 M 1 o'))
      rw [h0, h1]
    have hE : PolynomialRingsNs1206 o = PolynomialRingsNs1206 o' := h_finite_hyp_56 o o' (by
      show (((), R₀ o), IsPrimeLePred116 U₁ o) = (((), R₀ o'), IsPrimeLePred116 U₁ o')
      rw [h_step_hyp_32010 o o' h, ht])
    show (T.V β N' 0 o, PolynomialRingsNs1206 o) = (T.V β N' 0 o', PolynomialRingsNs1206 o')
    rw [hV, hE]
  let G : (ZMod Y × ZMod M) × ((m : U₁) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) → ZMod M → ZMod ((P : ℕ) ^ n) :=
    fun v t => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (v.1.1, t))) - w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (v.1.1, v.1.2)))
  have hG : ∀ (v : (ZMod Y × ZMod M) × ((m : U₁) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16)))) (S : Finset (ZMod ((P : ℕ) ^ n))),
      ((Finset.univ.filter fun x => G v x ∈ S).card : ℝ) / Fintype.card (ZMod M) ≤
        (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
    intro v S
    have := ConvexMeasureNs2088.card_zmod_le_of_prime_lem_2 T β hY hN hP h_step_hyp_31808 v.1.1 (w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (v.1.1, v.1.2)))) S
    convert this using 4
  obtain ⟨CoreArithmeticNs3744, h_step_hyp_23562, h_step_hyp_41124, h_step_hyp_19016⟩ :=
    ConvexMeasureNs2088.convex_measure_ne_of_card_lem h_step_hyp_50406 (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 hM 2) h_le_hyp_4652 hZW G hG
  have h_mem_hyp_686 : ∀ o, G (W o) (artinGaloisDef_50 M 2 o) = w.matrix_linear_exists_lem_470 P n (T.V β N' 1 o) := by
    intro o
    show w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 M 2 o))) -
        w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 M 1 o))) = w.matrix_linear_exists_lem_470 P n (T.U' β N' o - T.U β N' o)
    rw [map_sub]
    rfl
  have val_fld_4070 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hm0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
  have polynomial_rings_eq_lem_496 : (((P : ℕ) ^ n : ℕ) : ℝ) / ((Y * N' : ℕ) : ℝ) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) val_fld_4070]
    nlinarith [mul_nonneg hm0 val_fld_4070.le]
  have hb1 : ((P : ℕ) ^ n : ℝ) / N' ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    rw [div_le_div_iff_of_pos_right val_fld_4070]
    linarith
  refine ⟨![PolynomialRingsNs1206, CoreArithmeticNs3744], ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact convex_measure_iff_lem_102.2 ⟨h_step_hyp_132, h_step_hyp_23562, (ConvexMeasureNs72.convex_measure_eq_lem_5114 h_step_hyp_41124 (inj_eq_lem_156 _ _)).symm⟩
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h_step_hyp_41124
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (h_step_hyp_15652.trans h_step_hyp_27840).trans polynomial_rings_eq_lem_496
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine le_trans (le_of_eq ?_) (h_step_hyp_19016.trans hb1)
      refine CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => ?_
      rw [h_mem_hyp_686 o]

theorem artin_galois_prop_lem_952 (β : L ≃ₐ[ℚ] L) {S ζ' : ℝ} {n N' : ℕ} [NeZero Y] [NeZero N'] [NeZero (Y * N')] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hS : 1 ≤ S) (h_sum_eq_hyp_14 : S ^ 5 ≤ (Y : ℝ)) (hIn : w.ArtinGaloisNs846 ω) (h_step_hyp_14172 : ω.CoreArithmeticNs198 Y ζ') (hζ : ζ' ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    w.IsZmodExistsPred4 ω S n (T.V β N') β (Y * N') := by
  have h_mem_hyp_2608 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_mem_hyp_2592 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨T.artin_galois_eq_lem_5080 β, ⟨T.artinGaloisDef_634 β N', T.artin_galois_prop_lem_1760 β hY hN, rfl⟩, T.disjoint_eq_lem_2 β hY hN, ?_⟩
  intro P hP
  obtain ⟨h_step_hyp_31808, h_step_hyp_49020⟩ := h_step_hyp_14172 P hP
  have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
  have h_lt_hyp_200 : 0 < (P : ℕ) := P.2.pos
  have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hP2 n
  have h_lt_hyp_424 : (1 : ℝ) ≤ 2 * Y := by linarith
  have h_dvd_hyp_110 : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
  have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := h_dvd_hyp_110 ▸ hq
  have h_le_hyp_1950 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have h_eq_hyp_322 : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
  have hmN : (P : ℕ) ^ n ≤ N' := by
    have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (Y : ℝ) ≤ 2 * Y := by linarith
        _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ h_lt_hyp_424 (by norm_num)
    have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
      have := h1.trans h_eq_hyp_322
      nlinarith
    exact_mod_cast h_mem_hyp_3346.trans h2
  have h_sum_hyp_8 : 2 * ((P : ℕ) ^ n : ℝ) / N' ≤ tau_2 S := by
    have h_le_hyp_6028 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
      calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
        _ = (S ^ 5) ^ 5 := by ring
        _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h_sum_eq_hyp_14 5
    have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
      have h_le_hyp_118 : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
      rw [h_le_hyp_118] at h_eq_hyp_322
      nlinarith [pow_pos h_mem_hyp_2608 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
    rw [tau_2, div_le_iff₀ h_le_hyp_1950]
    rw [inv_pow]
    calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
      _ ≤ (S ^ 20)⁻¹ * N' := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_left h_le_hyp_6028 (by positivity)
          _ ≤ N' := hA
  obtain ⟨E, hU, hI, he⟩ := T.prime_exists_lem_16 β hY hN h_step_hyp_36616 h_step_hyp_31808 hmN
  have hE : E = ![E 0, E 1] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨E, ⟨?_, fun α => (he α).trans h_sum_hyp_8⟩, hI⟩
  rw [hE]
  exact core_arithmetic_iff_lem_186.2 hU

end CombinatoricsGraphNs232.ArtinGaloisNs2816

end AnalyticZeroFree.Field.Quantitative
