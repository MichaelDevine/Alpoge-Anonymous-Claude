module

public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
import Proofs.CoreArithmetic.CoreArithmeticNs1632CardLe272
import Proofs.ConvexMeasure.ConvexMeasureNs1488ConvexMeasureCard
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasureEqPart2
import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1444

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398 ArtinDedekindLSeries.ConvexMeasureNs1488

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
  have hpos : (((convexMeasureDef_68 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [CoreArithmeticNs32.IsZmodEqPred6, convexMeasureDef_680, convexMeasureDef_458, AbelianHeightsNs136.convex_measure_eq_lem_2594, ArtinGaloisNs38.coreArithmeticDef_1914, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem convex_measure_eq_lem_6976 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 m b) (hmn : m ≤ n) :
    AnalyticZeroFree.ConvexMeasureNs1910 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

theorem card_zmod_exists_lem_16 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∃ (h7 : 7 ≤ (P : ℕ)) (L : ConvexMeasureStruct52 (P : ℕ) sc.n) (B : Set ℝ)
      (N : Finset (OnePoint (ZMod (P : ℕ)))) (ℓ : OnePoint (ZMod (P : ℕ)) → Node2) (s : Node2),
      1 ≤ sc.n ∧ convexMeasureDef_68 β r < (P : ℕ) ∧ N.card = 3 ∧ (∀ v, (ℓ v).IsSubmoduleIffPred (P : ℕ) = v) ∧ IsMeasurableZmodLtPred L B ∧
      ∀ E : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
        primeZmodDef_2 h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ •
          zmodDef_202 (w.sys P h7) L (convexMeasureDef_68 β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s := by
  classical
  obtain ⟨c, hc⟩ := CoreArithmeticNs1632.card_le_lem_272
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U h_step_hyp_43606 US zc hN h_le_hyp_14146 P hP i
  obtain ⟨h_exp_hyp_66, h_step_hyp_3212, h_step_hyp_47430, h_poly_hyp_56, -⟩ := hc hN h_le_hyp_14146 P hP
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := h_le_hyp_14146.r_le
  obtain ⟨L, h_le_hyp_5712, -, h_le_hyp_1704, h_ne_zero_hyp_1758, hLc, h_le_hyp_4390, -⟩ :=
    convex_measure_eq_of_exp_prime_lem_2 hN (p := (P : ℕ)) (n := sc.n) h_exp_hyp_66 h_step_hyp_3212 hrn le_rfl h_step_hyp_47430 i
  have h_le_hyp_10326 : 1 ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; have := hN.prop_fld_2116; omega
  have hρ : (0 : ℝ) < (convexMeasureDef_276 β r : ℝ) := by exact_mod_cast h_le_hyp_10326
  have h_step_hyp_27878 : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; have := hN.h_pos; positivity
  have val_fld_5668 : L.a = convexMeasureDef_648 h β r * ((convexMeasureDef_276 β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, convexMeasureDef_648,
      Real.coe_toNNReal _ (mul_nonneg h_step_hyp_27878.le hρ.le), h_le_hyp_5712]
    field_simp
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
  refine ⟨h_step_hyp_8564, L, IsExpAbsLePred6 h η k₀, N, ℓ, some 0, sc.core_arithmetic_le_lem_838, h_poly_hyp_56, hNcard, hℓ, h_le_hyp_4390, fun E hE => ?_⟩
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o l => E o ((), l) :=
    hE.comp (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.arrowCongr (Equiv.punitProd (Fin (convexMeasureDef_68 β r + 1))) (Equiv.refl _)))
  have matrix_linear_exists_lem_288 : CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (0, 1) = Node2.IsSubmoduleIffPred (P : ℕ) (some 0) := by
    simp [CoreArithmeticNs32.primeZmodDef_54, Node2.IsSubmoduleIffPred]
  unfold primeZmodDef_2 ConvexMeasureNs1488.zmodDef_202
  rw [matrix_linear_exists_lem_288]
  refine congrArg (fun x => (((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ • x) ?_
  refine ConvexMeasureNs524.convex_measure_eq_lem_7684 _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v')) = Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v)) :=
    ⟨v, rfl⟩
  have h_step_hyp_8132 : ℓ (Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v))) = some (primeDef_168 hex.choose) := dif_pos hex
  simp only [CoreArithmeticNs32.zmodPrimeZmodDef_4, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  rw [dif_pos hex, h_step_hyp_8132, convex_measure_eq_lem_6202 (w.sys P h_step_hyp_8564) h_step_hyp_10486 L.a IsConvexMeasureExistsPred82, convex_measure_prop_of_prime_zmod_lem_36 P h_step_hyp_8564, convex_measure_prop_lem_758 hN.prop_fld_2116,
    ← h_ne_zero_hyp_1758, ← hLc, val_fld_5668]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1444
