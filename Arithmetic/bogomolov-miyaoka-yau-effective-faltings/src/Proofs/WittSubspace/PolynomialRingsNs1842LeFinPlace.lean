module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
import Proofs.WittSubspace.DivisorialModelsWittSubspaceEq
import Proofs.CoreArithmetic.DivisorialModelsWittSubspace740
import Proofs.PolynomialRings.DivisorialModelsWittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.CompleteVarieties Arithmetic2.DivisorialModels Real
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (artin_galois_prop_lem_3028 polynomial_rings_eq_lem_4206 artin_galois_mem_lem_24)

namespace WittSubspaceNs1040

variable {a : ℕ} {G : ℕ → ℕ}

theorem val_le_of_fin_place_lem_2 {s : ℕ} {N : ℕ+} {E : ℝ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {F : Type} [Field F]
    [NumberField F] {z : CoreArithmeticNs62 P.K F} (hz : ArtinGaloisNs20 s N E P T z) (w : FinitePlace F)
    (hw : Place.bound (.inr w) N = 1) : ∃ O : ValuationSubring P.K, (∀ q : ℚ, (q : P.K) ∈ O) ∧
      ∀ x, AlgOfSize s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1) := by
  let A : Set P.K := {x | AlgOfSize s (P.x ∘ T) x ∧ w (z.val x) ≤ 1}
  let B : Set P.K := {x | AlgOfSize s (P.x ∘ T) x ∧ w (z.val x) < 1}
  have key : ¬ ∀ O : ValuationSubring P.K, SchemesCurvesSchemeNs O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b := by
    intro h
    obtain ⟨b, hb, hb1⟩ := hz.transfer A B (fun x hx => hx.elim (fun h => h.1) (fun h => h.1)) h (.inr w)
      (fun x hx => hx.2)
    rw [hw, one_mul] at hb1
    exact absurd hb.2 (not_lt.mpr hb1)
  push_neg at key
  obtain ⟨O, h_step_hyp_57086, h_mem_hyp_3058⟩ := key
  exact ⟨O, h_step_hyp_57086.1, fun x hx => ⟨fun h => h_step_hyp_57086.2 ⟨x, hx, h⟩, fun h => h_mem_hyp_3058 x ⟨hx, h⟩⟩⟩

theorem val_iff_of_fin_place_lem_4 (hG : ArtinGaloisNs2378 a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsPolynomialRingsLePred166 a P T)
    {F : Type} [Field F] [NumberField F] {z : CoreArithmeticNs62 P.K F} (hz : IsWittSubspaceMemPred14 s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, AlgOfSize s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : AlgOfSize h (P.x ∘ T) x) :
    (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) := by
  have h_step_hyp_47188 : h ≤ G h := by have := hG.log_le_lem_14 h; omega
  have hxs : AlgOfSize s (P.x ∘ T) x := artin_galois_prop_lem_3028 (h_step_hyp_47188.trans hs) hx
  have hxi : AlgOfSize s (P.x ∘ T) x⁻¹ :=
    artin_galois_prop_lem_3028 hs (hG.core_arithmetic_eq_lem_13166 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩ h x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x hxs
  have h_mem_hyp_786 : x⁻¹ ∈ z.A := hz _ hxi
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z hxA h_mem_hyp_786, mul_inv_cancel₀ h0, PolynomialRingsNs1128.tensor_liouville_eq_zero_lem_2]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have h_step_hyp_8582 : w (z.val 0) = 0 := by rw [PolynomialRingsNs1128.artin_galois_eq_zero_lem_6, map_zero]
  refine ⟨⟨fun h_eq_hyp_5250 => ?_, (hO x hxs).1⟩, ⟨fun core_arithmetic_eq_lem_15176 => ?_, (hO x hxs).2⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_step_hyp_8582] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact PolynomialRingsNs1128.polynomial_rings_not_of_val_lem_4 O h0 ((O.valuation_le_one_iff x).mpr h_eq_hyp_5250) ((hO _ hxi).2 hlt)
  · by_contra IsSumExistsPred28
    push_neg at IsSumExistsPred28
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_step_hyp_8582] at IsSumExistsPred28
      exact absurd IsSumExistsPred28 (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ IsSumExistsPred28
    exact PolynomialRingsNs1128.polynomial_rings_not_of_val_lem_4 O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr ((hO _ hxi).1 hle))
      (by rwa [inv_inv])

theorem val_iff_of_fin_place_lem (hG : ArtinGaloisNs2378 a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsPolynomialRingsLePred166 a P T)
    {F : Type} [Field F] [NumberField F] {z : CoreArithmeticNs62 P.K F} (hz : IsWittSubspaceMemPred14 s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, AlgOfSize s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : AlgOfSize h (P.x ∘ T) x) : O.valuation x = 1 ↔ w (z.val x) = 1 := by
  obtain ⟨hm, hl⟩ := val_iff_of_fin_place_lem_4 hG hT hz w hO hs hx
  constructor
  · intro h1
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  · intro h1
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)

theorem witt_subspace_prop_of_fin_place_val_lem (hG : ArtinGaloisNs2378 a G) (h_ideal_hyp_70 : IsValExistsPred66 a G) {s k : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsPolynomialRingsLePred166 a P T) {e r : ℕ} {t : Fin r → P.K} {b : P.K} (hreg : IsValExistsPred56 k P T e t b)
    {F : Type} [Field F] [NumberField F] {z : CoreArithmeticNs62 P.K F} (hz : IsWittSubspaceMemPred14 s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K} (h_step_hyp_24546 : ∀ q : ℚ, (q : P.K) ∈ O)
    (hO : ∀ x, AlgOfSize s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G^[8] k ≤ s) (ht : ∀ j, w (z.val (t j)) ≤ 1) {v : Fin P.n → P.K} (core_arithmetic_eq_lem_15176 : IsFrame k P T v)
    (hv1 : ∀ l, w (z.val (v l)) = 1) :
    1 ≤ w (z.val b) * w (z.val (P.matrixDetDef_90 v)) ^ e ∨ ∃ v', IsFrame (G k) P T v' ∧
      (∀ l, w (z.val (v' l)) = 1) ∧
        exp (Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 v)) ≤ w (z.val (P.matrixDetDef_90 v')) := by
  have mvpoly_poly_ideal_exists_lem_42 : ∀ i, i ≤ 8 → G^[i] k ≤ s := fun i hi => (hG.combinatorics_graph_le_lem_1586 hi le_rfl).trans hs
  have h_coeff_eq_hyp_48 : ∀ i, i ≤ 7 → G (G^[i] k) ≤ s := fun i hi => by
    rw [← Function.iterate_succ_apply' G i k]
    exact mvpoly_poly_ideal_exists_lem_42 (i + 1) (by omega)
  have hA : ∀ i, i ≤ 8 → ∀ x, AlgOfSize (G^[i] k) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (artin_galois_prop_lem_3028 (mvpoly_poly_ideal_exists_lem_42 i hi) hx)
  have hiff : ∀ i, i ≤ 7 → ∀ x, AlgOfSize (G^[i] k) (P.x ∘ T) x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) :=
    fun i hi x hx => val_iff_of_fin_place_lem_4 hG hT hz w hO (h_coeff_eq_hyp_48 i hi) hx
  have hunit : ∀ i, i ≤ 7 → ∀ x, AlgOfSize (G^[i] k) (P.x ∘ T) x → (O.valuation x = 1 ↔ w (z.val x) = 1) :=
    fun i hi x hx => val_iff_of_fin_place_lem hG hT hz w hO (h_coeff_eq_hyp_48 i hi) hx
  have hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T := hreg.2.1
  have hb : AlgOfSize k (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have ht' : ∀ j, AlgOfSize k (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have h_step_hyp_50426 : SchemesCurvesSchemeNs O t := ⟨h_step_hyp_24546, fun j => ((hiff 0 (by norm_num) _ (ht' j)).1).mpr (ht j)⟩
  have h_step_hyp_49218 : ∀ l, O.valuation (v l) = 1 := fun l => (hunit 0 (by norm_num) _ (core_arithmetic_eq_lem_15176.1 l)).mpr (hv1 l)
  have matrix_eq_zero_lem_168 : AlgOfSize (G^[4] k) (P.x ∘ T) (P.matrixDetDef_90 v) := hG.artin_galois_prop_of_card_lem_76 hT hD core_arithmetic_eq_lem_15176.1
  rcases h_ideal_hyp_70 k P T e r t b O v hT hreg h_step_hyp_50426 core_arithmetic_eq_lem_15176 h_step_hyp_49218 with h_eq_hyp_6070 | ⟨v', hv', h_step_hyp_55756, hlt⟩
  · left
    have hc : AlgOfSize (G^[5] k) (P.x ∘ T) (b * P.matrixDetDef_90 v ^ e) := by
      have hw' : ∀ l, AlgOfSize (G^[4] k) (P.x ∘ T) (![b, P.matrixDetDef_90 v] l) := by
        intro l
        fin_cases l
        · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 4 k) hb
        · exact matrix_eq_zero_lem_168
      have h_step_hyp_18768 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
        rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
      have hq : aeval ![b, P.matrixDetDef_90 v] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.matrixDetDef_90 v ^ e) =
          aeval ![b, P.matrixDetDef_90 v] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
        simp
      have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
        rw [Fintype.card_fin]
        exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)
      rw [Function.iterate_succ_apply']
      refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot _ (Fin 2) _ _ hcard hw'
        ⟨X 0 * X 1 ^ e, 1, WittSubspaceNs1068.witt_subspace_prop_of_mvpoly_poly_lem_108 _ h_step_hyp_18768 ?_,
          WittSubspaceNs1068.witt_subspace_prop_of_mvpoly_poly_lem_108 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      have := hG.artin_galois_le_lem_3310 4 k
      have := hreg.2.2.2.1
      omega
    have h1 : 1 ≤ w (z.val (b * P.matrixDetDef_90 v ^ e)) :=
      not_lt.mp fun h_step_hyp_47216 => not_lt.mpr h_eq_hyp_6070 (((hiff 5 (by norm_num) _ hc).2).mpr h_step_hyp_47216)
    have h_mvpoly_poly_mem_hyp_4 := hA 0 (by norm_num) b hb
    have h_mem_hyp_3576 := hA 4 (by norm_num) _ matrix_eq_zero_lem_168
    rwa [artin_galois_mem_lem_24 z h_mvpoly_poly_mem_hyp_4 (z.A.pow_mem h_mem_hyp_3576 e), WittSubspaceNs1068.artin_galois_eq_zero_lem_8 z h_mem_hyp_3576, map_mul, map_pow] at h1
  · right
    have hJ' : AlgOfSize (G^[5] k) (P.x ∘ T) (P.matrixDetDef_90 v') := by
      rw [Function.iterate_succ_apply]
      exact hG.artin_galois_prop_of_card_lem_76 hT hD hv'.1
    have h_ne_zero_hyp_1926 : P.matrixDetDef_90 v' ≠ 0 := hv'.2
    have am := hG.core_arithmetic_eq_lem_13166 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
    set q := P.matrixDetDef_90 v / P.matrixDetDef_90 v' with hq
    have h_step_hyp_56280 : AlgOfSize (G^[7] k) (P.x ∘ T) q := by
      have hinv : AlgOfSize (G^[6] k) (P.x ∘ T) (P.matrixDetDef_90 v')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (am _ _ _ hJ' hJ').2.2.2.1
      have h_step_hyp_31484 : AlgOfSize (G^[6] k) (P.x ∘ T) (P.matrixDetDef_90 v) :=
        artin_galois_prop_lem_3028 (hG.combinatorics_graph_le_lem_1586 (by norm_num) le_rfl) matrix_eq_zero_lem_168
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (am _ _ _ h_step_hyp_31484 hinv).2.1
    have h_le_hyp_120 : O.valuation q < 1 := by
      by_contra IsSumExistsPred28
      push_neg at IsSumExistsPred28
      have h2 : O.valuation (P.matrixDetDef_90 v') ≤ O.valuation q * O.valuation (P.matrixDetDef_90 v') :=
        le_mul_of_one_le_left' IsSumExistsPred28
      rw [← map_mul, hq, div_mul_cancel₀ _ h_ne_zero_hyp_1926] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hiff 7 le_rfl _ h_step_hyp_56280).2).mp h_le_hyp_120
    have zmodDef_48 : z.val (P.matrixDetDef_90 v) = z.val q * z.val (P.matrixDetDef_90 v') := by
      rw [← artin_galois_mem_lem_24 z (hA 7 (by norm_num) _ h_step_hyp_56280) (hA 5 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ h_ne_zero_hyp_1926]
    refine ⟨v', hv', fun l => (hunit 1 (by norm_num) _ (hv'.1 l)).mp (h_step_hyp_55756 l), ?_⟩
    have hN := WittSubspaceNs1068.ideal_norm_ideal_le_of_fin_place_lem_20 w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show Place.logNorm (Sum.inr w : Place F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Real.exp_log hpos, zmodDef_48, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end WittSubspaceNs1040

open WittSubspaceNs1040 in
theorem witt_subspace_eq_lem_1180 : PolynomialRingsNs1842.WittSubspaceNs1040 := by
  intro a G G' hS h_ideal_hyp_70 g L s N E P T e r t b u hT hreg hu hs F _ _ z w hz hw ht hu1
  have hG := hS.1
  obtain ⟨O, h_step_hyp_24546, hO⟩ := val_le_of_fin_place_lem_2 hz w hw
  have key : ∀ j ≤ L, ∃ u', IsFrame (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.matrixDetDef_90 u')) ^ e ∨
        exp (j * Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 u)) ≤ w (z.val (P.matrixDetDef_90 u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, core_arithmetic_eq_lem_15176, hv1, matrix_eq_of_mvpoly_poly_lem_14⟩ := ih (by omega)
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.combinatorics_graph_le_lem_1586 (by omega) le_rfl
      rcases matrix_eq_of_mvpoly_poly_lem_14 with hstop | h_finrank_le_hyp_142
      · exact ⟨v, Arithmetic2.DivisorialModels.WittSubspaceNs1040.witt_subspace_prop_lem_740 hmono core_arithmetic_eq_lem_15176, hv1, Or.inl hstop⟩
      · have h_sum_le_hyp_66 : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have h_dvd_hyp_98 : G^[8] (G^[j] g) ≤ s := by
          rw [← Function.iterate_add_apply]
          exact (hS.core_arithmetic_le_lem_2330 (by omega : 8 + j ≤ 99 * L) g).trans hs
        rcases witt_subspace_prop_of_fin_place_val_lem hG h_ideal_hyp_70 hT (Arithmetic2.DivisorialModels.WittSubspaceNs1040.core_arithmetic_prop_lem_2676 (hG.core_arithmetic_le_lem_262 j g) hreg) hz.generic
          w h_step_hyp_24546 hO h_dvd_hyp_98 ht core_arithmetic_eq_lem_15176 hv1 with hstop | ⟨v', hv', h_step_hyp_55756, h_step_hyp_59408⟩
        · exact ⟨v, Arithmetic2.DivisorialModels.WittSubspaceNs1040.witt_subspace_prop_lem_740 hmono core_arithmetic_eq_lem_15176, hv1, Or.inl hstop⟩
        · refine ⟨v', h_sum_le_hyp_66 ▸ hv', h_step_hyp_55756, Or.inr ?_⟩
          calc exp (((j + 1 : ℕ) : ℝ) * Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 u))
              = exp (Place.logNorm (.inr w)) *
                  (exp ((j : ℝ) * Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 v)) :=
                mul_le_mul_of_nonneg_left h_finrank_le_hyp_142 (exp_pos _).le
            _ ≤ w (z.val (P.matrixDetDef_90 v')) := h_step_hyp_59408
  obtain ⟨u', hu', h_step_hyp_16400, matrix_eq_of_mvpoly_poly_lem_14⟩ := key L le_rfl
  exact ⟨u', Arithmetic2.DivisorialModels.WittSubspaceNs1040.witt_subspace_prop_lem_740 ((hS.core_arithmetic_le_lem_2330 (by omega : L ≤ 99 * L) g).trans hs) hu',
    h_step_hyp_16400, matrix_eq_of_mvpoly_poly_lem_14⟩

end Arithmetic2.PolynomialRingsNs1842
