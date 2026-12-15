module

public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
import Proofs.CoreArithmetic.CoreArithmeticNs1632CardLe272
import Proofs.CoreArithmetic.CoreArithmeticNs2128CoreArithmeticIff
import Proofs.ConvexMeasure.ConvexMeasureNs1488ConvexMeasureCard
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasureEqPart2
import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40Part2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

private theorem convex_measure_eq_lem_6976 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 m b) (hmn : m ≤ n) :
    AnalyticZeroFree.ConvexMeasureNs1910 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

private def zmodDef_50 (q m : ℕ) : (Unit × Fin (m + 1) → ZMod q) ≃ (Fin (m + 1) → ZMod q) where
  toFun x l := x ((), l)
  invFun y u := y u.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem abs_ne_zero_of_zmod_lem_2 (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : Node2, s.IsSubmoduleIffPred p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [Node2.IsSubmoduleIffPred]⟩

private theorem convex_measure_ne_of_abs_lem_2 {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    Node2.IsSubmoduleIffPred p (some x) ≠ Node2.IsSubmoduleIffPred p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem convex_measure_eq_of_inj_lem_4 {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => Node2.IsSubmoduleIffPred p (some (primeDef_168 v)) := by
  intro a b hab
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ a b : Fin 3, |primeDef_168 b - primeDef_168 a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, primeDef_168 b - primeDef_168 a = 0 → a = b := by decide
  by_contra coeff_ne_zero_of_val_lem
  exact convex_measure_ne_of_abs_lem_2 hp (fun h => coeff_ne_zero_of_val_lem (hinj a b h)) (polynomial_rings_eq_of_mvpoly_poly_lem_560 a b) hab

private theorem convex_measure_prop_of_prime_zmod_lem_36 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {m n : ℕ} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (a : Unit → AbsAbsStruct m)
    (E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) (v : Node2) :
    CoreArithmeticNs32.primeZmodDef_48 (w := w) P n a E v = IsAbsZmodPropPred8 (w.sys P hP) n (a ()) (fun o l => E o ((), l)) v := by
  unfold CoreArithmeticNs32.primeZmodDef_48
  rw [dif_pos hP, Finset.univ_unique]
  exact convex_measure_mem_lem_64 _ _

private theorem convex_measure_prop_lem_758 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    CoreArithmeticNs32.IsZmodEqPred6 (2 * r : ℝ≥0) (fun b : Unit × Fin (convexMeasureDef_68 β r + 1) => convexMeasureDef_680 h η β r k₀ i (b.2 : ℕ)) () =
      ArtinGaloisNs38.coreArithmeticDef_1914 (convexMeasureDef_68 β r) ((IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η)
        ((mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η) := by
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((convexMeasureDef_68 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [CoreArithmeticNs32.IsZmodEqPred6, convexMeasureDef_680, convexMeasureDef_458, AbelianHeightsNs136.convex_measure_eq_lem_2594, ArtinGaloisNs38.coreArithmeticDef_1914, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem convex_measure_eq_of_prime_zmod_lem_22 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n m : ℕ} {a : AbsAbsStruct m} (ha : IsConvexMeasureEqPred56 n a) (g : convexMeasureDef_312) {E : towerBound → Fin (m + 1) → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 E) (u : Node2) : g • IsAbsZmodPropPred8 S n a E u = IsAbsZmodPropPred8 S n a (convex_measure_eq_lem_1760 g E) u := by
  cases u with
  | none => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S (fun i => ha _)).eqv g E hE
  | some v => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha).eqv g _ (MatrixLinearNs532.zmod_eq_lem_1144 hE _)

theorem convex_measure_eq_lem_4100 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      IsConvexMeasureLePred118 (ConvexMeasureNs1482.tendstoDef sc 1) (primeZmodDef_2 h η β r k₀ w sc.n i P)
              (fun E => (((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ •
                CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (fun _ : Unit => IsExpPrimeLePred h η β r k₀ i) E (some 0)) ∧
        IsConvexMeasureLePred118 (ConvexMeasureNs1482.tendstoDef sc 1) (primeZmodDef_2 h η β r k₀ w sc.n i P)
          (fun E => CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (fun _ : Unit => fun _ => IsConvexMeasureLtPred18 h η r k₀) E (some 0)) ∧
        Eqv (primeZmodDef_2 h η β r k₀ w sc.n i P) ∧
        (∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs2 E (primeZmodDef_2 h η β r k₀ w sc.n i P E)) := by
  classical
  obtain ⟨c, hc⟩ := CoreArithmeticNs1632.card_le_lem_272
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U h_step_hyp_43606 US zc hN h_le_hyp_14146 P hP i
  obtain ⟨h_exp_hyp_66, h_step_hyp_3212, h_step_hyp_47430, h_poly_hyp_56, h_sum_hyp_8⟩ := hc hN h_le_hyp_14146 P hP
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := h_le_hyp_14146.r_le
  obtain ⟨L, h_le_hyp_5712, -, h_le_hyp_1704, h_ne_zero_hyp_1758, hLc, h_le_hyp_4390, h_step_hyp_15548, h_step_hyp_33158, h_ne_zero_hyp_806, hc₀, h_step_hyp_7346⟩ :=
    convex_measure_eq_of_exp_prime_lem_2 hN (p := (P : ℕ)) (n := sc.n) h_exp_hyp_66 h_step_hyp_3212 hrn le_rfl h_step_hyp_47430 i
  have h_le_hyp_10326 : 1 ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; have := hN.prop_fld_2116; omega
  have hρ : (0 : ℝ) < (convexMeasureDef_276 β r : ℝ) := by exact_mod_cast h_le_hyp_10326
  have h_step_hyp_27878 : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; have := hN.h_pos; positivity
  have val_fld_5668 : L.a = convexMeasureDef_648 h β r * ((convexMeasureDef_276 β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, convexMeasureDef_648,
      Real.coe_toNNReal _ (mul_nonneg h_step_hyp_27878.le hρ.le), h_le_hyp_5712]
    field_simp
  have h_step_hyp_30752 : ((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    unfold convexMeasureDef_648
    exact (Real.toNNReal_pos.2 (mul_pos h_step_hyp_27878 hρ)).ne'
  let N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v : Fin 3 => Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v))
  let ℓ : OnePoint (ZMod (P : ℕ)) → Node2 := fun u =>
    if hu : ∃ v : Fin 3, Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v)) = u then some (primeDef_168 hu.choose)
    else (abs_ne_zero_of_zmod_lem_2 (P : ℕ) u).choose
  have hℓ : ∀ u, (ℓ u).IsSubmoduleIffPred (P : ℕ) = u := by
    intro u
    simp only [ℓ]
    split_ifs with hu
    · exact hu.choose_spec
    · exact (abs_ne_zero_of_zmod_lem_2 (P : ℕ) u).choose_spec
  have hNcard : N.card = 3 := by
    simp only [N]
    rw [Finset.card_image_of_injective _ (convex_measure_eq_of_inj_lem_4 h_step_hyp_8564)]
    simp
  have h_step_hyp_10486 : IsConvexMeasureEqPred56 sc.n (ArtinGaloisNs38.coreArithmeticDef_1914 (convexMeasureDef_68 β r) L.b L.c) := fun l =>
    convex_measure_eq_lem_6976 (ArtinGaloisNs38.ConvexMeasureNs2076.convex_measure_prop_lem_170 L.val_fld_794 L.val_fld_3512 l) (by rw [h_le_hyp_1704]; exact hrn)
  have h_step_hyp_20522 : IsConvexMeasureEqPred56 sc.n ((L.a : ℝ≥0) • ArtinGaloisNs38.coreArithmeticDef_1914 (convexMeasureDef_68 β r) L.b L.c) := fun l =>
    ArtinGaloisNs38.ConvexMeasureNs2076.convex_measure_eq_lem_4526 (h_step_hyp_10486 l) L.a
  have h_step_hyp_58072 : ∀ E : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
      MatrixLinearNs1134 fun o l => E o ((), l) :=
    fun E hE => hE.comp (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 (zmodDef_50 ((P : ℕ) ^ sc.n) (convexMeasureDef_68 β r)))
  have h_step_hyp_26934 : ∀ E : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
      primeZmodDef_2 h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ •
        ConvexMeasureNs1488.zmodDef_202 (w.sys P h_step_hyp_8564) L (convexMeasureDef_68 β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) (some 0) := by
    intro E hE
    have IsConvexMeasureExistsPred82 := h_step_hyp_58072 E hE
    have matrix_linear_exists_lem_288 : CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (0, 1) = Node2.IsSubmoduleIffPred (P : ℕ) (some 0) := by
      simp [CoreArithmeticNs32.primeZmodDef_54, Node2.IsSubmoduleIffPred]
    unfold primeZmodDef_2 ConvexMeasureNs1488.zmodDef_202
    rw [matrix_linear_exists_lem_288]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹)) ?_
    refine ConvexMeasureNs524.convex_measure_eq_lem_7684 _ (fun u hu => ?_) _
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ v' : Fin 3, Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v')) = Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v)) :=
      ⟨v, rfl⟩
    have h_step_hyp_8132 : ℓ (Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v))) = some (primeDef_168 hex.choose) := dif_pos hex
    simp only [CoreArithmeticNs32.zmodPrimeZmodDef_4, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    rw [dif_pos hex, h_step_hyp_8132, convex_measure_eq_lem_6202 (w.sys P h_step_hyp_8564) h_step_hyp_10486 L.a IsConvexMeasureExistsPred82, convex_measure_prop_of_prime_zmod_lem_36 P h_step_hyp_8564, convex_measure_prop_lem_758 hN.prop_fld_2116,
      ← h_ne_zero_hyp_1758, ← hLc, val_fld_5668]
  have key : ∀ CoreArithmeticNs1920 : AbsAbsStruct (convexMeasureDef_68 β r), IsConvexMeasureEqPred56 sc.n CoreArithmeticNs1920 →
      (∀ l j μ, μ ∈ ConvexMeasureNs1488.IsAbsLePred30 L.a → ConvexMeasureNs1488.convexMeasureDef_196 (convexMeasureDef_68 β r) L.a L.b L.c l j μ ≤ CoreArithmeticNs1920 l j μ) →
      (∀ l j μ, μ ∉ ConvexMeasureNs1488.IsAbsLePred30 L.a → CoreArithmeticNs1920 l j μ = CoreArithmeticNs1920 0 j μ) →
      (∀ j μ, μ ∉ ConvexMeasureNs1488.IsAbsLePred30 L.a → j < L.PolynomialRingsNs1632 → L.c 0 μ ≠ 0 →
        3 * (L.a : ℝ) * ((2 * r : ℝ) + convexMeasureDef_68 β r / 2) + μ * convexMeasureDef_68 β r / 2 ≤ CoreArithmeticNs1920 0 j μ) →
      ∀ E E' : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') →
        dist (primeZmodDef_2 h η β r k₀ w sc.n i P (fun ω => E ω + E' ω) ⊞₂
            (((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ • IsAbsZmodPropPred8 (w.sys P h_step_hyp_8564) sc.n CoreArithmeticNs1920 (fun o l => E' o ((), l)) (some 0))
          (primeZmodDef_2 h η β r k₀ w sc.n i P E ⊞₂
            (((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ • IsAbsZmodPropPred8 (w.sys P h_step_hyp_8564) sc.n CoreArithmeticNs1920 (fun o l => E' o ((), l)) (some 0)) ≤
          ConvexMeasureNs1482.tendstoDef sc 1 := by
    intro CoreArithmeticNs1920 h_step_hyp_62226 hhi hcst polynomial_rings_le_of_mvpoly_poly_lem_152 E E' h_step_hyp_336
    rw [h_step_hyp_26934 _ (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphVarNs.convex_measure_eq_lem_792 h_step_hyp_336)), h_step_hyp_26934 _ (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_336),
      ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    have h_step_hyp_33202 : MatrixLinearNs1134 fun ω => ((fun l => E ω ((), l)), (fun l => E' ω ((), l))) :=
      CombinatoricsGraphVarNs.combinatorics_graph_prop_lem_866 h_step_hyp_336 (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 (zmodDef_50 _ _))
        (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 (zmodDef_50 _ _))
    have h_step_hyp_30152 := ConvexMeasureNs1488.convex_measure_prop_of_card_zmod_lem_34 (w.sys P h_step_hyp_8564) w.matrix_linear_mem_lem_64 sc.core_arithmetic_le_lem_838 h_step_hyp_8564 h_poly_hyp_56 L hNcard ℓ hℓ h_step_hyp_33202 h_le_hyp_4390 h_step_hyp_62226 hhi hcst
      hc₀ polynomial_rings_le_of_mvpoly_poly_lem_152 (some 0)
    calc _ ≤ (((((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(ConvexMeasureNs1488.core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n)) :=
          mul_le_mul_of_nonneg_left h_step_hyp_30152 (NNReal.coe_nonneg _)
      _ ≤ ConvexMeasureNs1482.tendstoDef sc 1 := h_sum_hyp_8
  have h_step_hyp_4828 : Eqv (primeZmodDef_2 h η β r k₀ w sc.n i P) := by
    intro g E hE
    rw [h_step_hyp_26934 E hE, h_step_hyp_26934 _ (hE.convex_measure_eq_lem_1760 g), smul_comm g]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹)) ?_
    unfold ConvexMeasureNs1488.zmodDef_202
    rw [abs_mem_of_zmod_lem_2]
    refine ConvexMeasureNs524.convex_measure_eq_lem_7684 _ (fun u _ => ?_) _
    simp only [CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    exact convex_measure_eq_of_prime_zmod_lem_22 (w.sys P h_step_hyp_8564) h_step_hyp_20522 g (h_step_hyp_58072 E hE) (ℓ u)
  have h_eq_hyp_4536 : AnalyticZeroFree.ConvexMeasureNs1910 sc.n (IsConvexMeasureLtPred18 h η r k₀) := by
    unfold IsConvexMeasureLtPred18
    refine convex_measure_eq_lem_6976 (AbelianHeightsNs136.measurable_lt_lem_22 (k₀ := k₀) (k₁ := logDef_50 η) ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩ h η) hrn
    · intro a b hab
      dsimp only
      split_ifs with hb ha
      · exact le_rfl
      · exact absurd ⟨lt_of_le_of_lt hab hb.1, hb.2⟩ ha
      · simp
      · exact le_rfl
    · split_ifs <;> simp
    · exact if_neg fun hh => absurd hh.1 (not_lt.2 hj)
    · split_ifs at hjk with hh
      · exact hh.2
      · exact absurd rfl hjk
  have hle : ∀ l j μ, IsExpPrimeLePred h η β r k₀ i l j μ ≤
      ((((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r) • fun _ : Fin (convexMeasureDef_68 β r + 1) => IsConvexMeasureLtPred18 h η r k₀) l j μ := by
    intro l j μ
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using CoreArithmeticNs2128.core_arithmetic_le_lem_2360 hN i l j μ
  refine ⟨?_, ?_, h_step_hyp_4828, fun E hE => h_step_hyp_4828.polynomial_rings_exists_lem hE⟩
  · intro E E' h_step_hyp_336
    simp only [convex_measure_prop_of_prime_zmod_lem_36 P h_step_hyp_8564]
    exact key _ h_step_hyp_15548 h_step_hyp_33158 h_ne_zero_hyp_806 h_step_hyp_7346 E E' h_step_hyp_336
  · intro E E' h_step_hyp_336
    have hZ' := h_step_hyp_58072 E' (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_336)
    have h_exists_hyp_210 : CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (fun _ : Unit => fun _ => IsConvexMeasureLtPred18 h η r k₀) E' (some 0) =
        (((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ • IsAbsZmodPropPred8 (w.sys P h_step_hyp_8564) sc.n
          ((((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r) • fun _ : Fin (convexMeasureDef_68 β r + 1) => IsConvexMeasureLtPred18 h η r k₀)
          (fun o l => E' o ((), l)) (some 0) := by
      rw [convex_measure_prop_of_prime_zmod_lem_36 P h_step_hyp_8564, convex_measure_eq_lem_6202 (w.sys P h_step_hyp_8564) (fun _ => h_eq_hyp_4536) _ hZ', smul_smul, inv_mul_cancel₀ h_step_hyp_30752,
        one_smul]
    simp only [h_exists_hyp_210]
    exact key _ (fun l => ArtinGaloisNs38.ConvexMeasureNs2076.convex_measure_eq_lem_4526 h_eq_hyp_4536 _)
      (fun l j μ hμ => (h_step_hyp_33158 l j μ hμ).trans (hle l j μ)) (fun _ _ _ _ => rfl)
      (fun j μ hμ hj hc => (h_step_hyp_7346 j μ hμ hj hc).trans (NNReal.coe_le_coe.2 (hle 0 j μ))) E E' h_step_hyp_336

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398
