module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
import Proofs.NumberField.NumberFieldPlaceMvpolyEq24
import Proofs.NumberField.NumberFieldExp
import Proofs.NumberField.NumberFieldMvpolyCardEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs416 aux_sym_5167.aux_sym_6159 Real
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_10705 aux_sym_6400 aux_lem_585)

namespace aux_sym_9399

variable {a : ℕ} {G : ℕ → ℕ}

theorem le_of_number_field_place_lem_6 {s : ℕ} {N : ℕ+} {E : ℝ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {F : Type} [Field F]
    [NumberField F] {z : AuxStruct13 P.K F} (hz : AuxNs168 s N E P T z) (w : FinitePlace F)
    (hw : aux_sym_9762.bound (.inr w) N = 1) : ∃ O : ValuationSubring P.K, (∀ q : ℚ, (q : P.K) ∈ O) ∧
      ∀ x, aux_sym_9536 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1) := by
  let A : Set P.K := {x | aux_sym_9536 s (P.x ∘ T) x ∧ w (z.val x) ≤ 1}
  let B : Set P.K := {x | aux_sym_9536 s (P.x ∘ T) x ∧ w (z.val x) < 1}
  have key : ¬ ∀ O : ValuationSubring P.K, AuxNs711 O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b := by
    intro h
    obtain ⟨b, hb, hb1⟩ := hz.transfer A B (fun x hx => hx.elim (fun h => h.1) (fun h => h.1)) h (.inr w)
      (fun x hx => hx.2)
    rw [hw, one_mul] at hb1
    exact absurd hb.2 (not_lt.mpr hb1)
  push_neg at key
  obtain ⟨O, h_step_50526, h_step_39395⟩ := key
  exact ⟨O, h_step_50526.1, fun x hx => ⟨fun h => h_step_50526.2 ⟨x, hx, h⟩, fun h => h_step_39395 x ⟨hx, h⟩⟩⟩

theorem iff_of_number_field_place_lem_3 (hG : AuxNs5212 a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : auxDef_11380 a P T)
    {F : Type} [Field F] [NumberField F] {z : AuxStruct13 P.K F} (hz : auxDef_12161 s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, aux_sym_9536 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : aux_sym_9536 h (P.x ∘ T) x) :
    (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) := by
  have h_step_41708 : h ≤ G h := by have := hG.aux_sym_266 h; omega
  have hxs : aux_sym_9536 s (P.x ∘ T) x := aux_sym_10705 (h_step_41708.trans hs) hx
  have hxi : aux_sym_9536 s (P.x ∘ T) x⁻¹ :=
    aux_sym_10705 hs (hG.aux_sym_5779 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩ h x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x hxs
  have h_step_9631 : x⁻¹ ∈ z.A := hz _ hxi
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← aux_lem_585 z hxA h_step_9631, mul_inv_cancel₀ h0, AuxNs3362.aux_lem_319]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have h_step_7558 : w (z.val 0) = 0 := by rw [AuxNs3362.aux_sym_290, map_zero]
  refine ⟨⟨fun h_step_30374 => ?_, (hO x hxs).1⟩, ⟨fun aux_sym_6589 => ?_, (hO x hxs).2⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_step_7558] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact AuxNs3362.aux_lem_14323 O h0 ((O.valuation_le_one_iff x).mpr h_step_30374) ((hO _ hxi).2 hlt)
  · by_contra aux_sym_1561
    push_neg at aux_sym_1561
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_step_7558] at aux_sym_1561
      exact absurd aux_sym_1561 (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ aux_sym_1561
    exact AuxNs3362.aux_lem_14323 O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr ((hO _ hxi).1 hle))
      (by rwa [inv_inv])

theorem iff_of_number_field_place_lem (hG : AuxNs5212 a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : auxDef_11380 a P T)
    {F : Type} [Field F] [NumberField F] {z : AuxStruct13 P.K F} (hz : auxDef_12161 s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, aux_sym_9536 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : aux_sym_9536 h (P.x ∘ T) x) : O.valuation x = 1 ↔ w (z.val x) = 1 := by
  obtain ⟨hm, hl⟩ := iff_of_number_field_place_lem_3 hG hT hz w hO hs hx
  constructor
  · intro h1
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  · intro h1
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)

theorem aux_sym_6402 (hG : AuxNs5212 a G) (h_step_23503 : auxDef_7884 a G) {s k : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : auxDef_11380 a P T) {e r : ℕ} {t : Fin r → P.K} {b : P.K} (hreg : auxDef_6837 k P T e t b)
    {F : Type} [Field F] [NumberField F] {z : AuxStruct13 P.K F} (hz : auxDef_12161 s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K} (h_step_21732 : ∀ q : ℚ, (q : P.K) ∈ O)
    (hO : ∀ x, aux_sym_9536 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G^[8] k ≤ s) (ht : ∀ j, w (z.val (t j)) ≤ 1) {v : Fin P.n → P.K} (aux_sym_6589 : AuxNs564 k P T v)
    (hv1 : ∀ l, w (z.val (v l)) = 1) :
    1 ≤ w (z.val b) * w (z.val (P.aux_sym_10671 v)) ^ e ∨ ∃ v', AuxNs564 (G k) P T v' ∧
      (∀ l, w (z.val (v' l)) = 1) ∧
        exp (aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 v)) ≤ w (z.val (P.aux_sym_10671 v')) := by
  have aux_sym_10764 : ∀ i, i ≤ 8 → G^[i] k ≤ s := fun i hi => (hG.aux_le_lem_5421 hi le_rfl).trans hs
  have h_step_45126 : ∀ i, i ≤ 7 → G (G^[i] k) ≤ s := fun i hi => by
    rw [← Function.iterate_succ_apply' G i k]
    exact aux_sym_10764 (i + 1) (by omega)
  have hA : ∀ i, i ≤ 8 → ∀ x, aux_sym_9536 (G^[i] k) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (aux_sym_10705 (aux_sym_10764 i hi) hx)
  have hiff : ∀ i, i ≤ 7 → ∀ x, aux_sym_9536 (G^[i] k) (P.x ∘ T) x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) :=
    fun i hi x hx => iff_of_number_field_place_lem_3 hG hT hz w hO (h_step_45126 i hi) hx
  have hunit : ∀ i, i ≤ 7 → ∀ x, aux_sym_9536 (G^[i] k) (P.x ∘ T) x → (O.valuation x = 1 ↔ w (z.val x) = 1) :=
    fun i hi x hx => iff_of_number_field_place_lem hG hT hz w hO (h_step_45126 i hi) hx
  have hD : aux_sym_8946.auxDef_5423 P T := hreg.2.1
  have hb : aux_sym_9536 k (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have ht' : ∀ j, aux_sym_9536 k (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have h_step_44625 : AuxNs711 O t := ⟨h_step_21732, fun j => ((hiff 0 (by norm_num) _ (ht' j)).1).mpr (ht j)⟩
  have h_step_43541 : ∀ l, O.valuation (v l) = 1 := fun l => (hunit 0 (by norm_num) _ (aux_sym_6589.1 l)).mpr (hv1 l)
  have aux_sym_5952 : aux_sym_9536 (G^[4] k) (P.x ∘ T) (P.aux_sym_10671 v) := hG.aux_lem_26014 hT hD aux_sym_6589.1
  rcases h_step_23503 k P T e r t b O v hT hreg h_step_44625 aux_sym_6589 h_step_43541 with h_step_34892 | ⟨v', hv', h_step_49380, hlt⟩
  · left
    have hc : aux_sym_9536 (G^[5] k) (P.x ∘ T) (b * P.aux_sym_10671 v ^ e) := by
      have hw' : ∀ l, aux_sym_9536 (G^[4] k) (P.x ∘ T) (![b, P.aux_sym_10671 v] l) := by
        intro l
        fin_cases l
        · exact aux_sym_10705 (hG.aux_sym_582 4 k) hb
        · exact aux_sym_5952
      have h_step_16576 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
        rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
      have hq : aeval ![b, P.aux_sym_10671 v] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.aux_sym_10671 v ^ e) =
          aeval ![b, P.aux_sym_10671 v] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
        simp
      have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
        rw [Fintype.card_fin]
        exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)
      rw [Function.iterate_succ_apply']
      refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot _ (Fin 2) _ _ hcard hw'
        ⟨X 0 * X 1 ^ e, 1, AuxNs6029.of_mvpoly_lem_150 _ h_step_16576 ?_,
          AuxNs6029.of_mvpoly_lem_150 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      have := hG.aux_le_lem_9459 4 k
      have := hreg.2.2.2.1
      omega
    have h1 : 1 ≤ w (z.val (b * P.aux_sym_10671 v ^ e)) :=
      not_lt.mp fun h_step_41736 => not_lt.mpr h_step_34892 (((hiff 5 (by norm_num) _ hc).2).mpr h_step_41736)
    have h_step_11398 := hA 0 (by norm_num) b hb
    have h_step_46070 := hA 4 (by norm_num) _ aux_sym_5952
    rwa [aux_lem_585 z h_step_11398 (z.A.pow_mem h_step_46070 e), AuxNs6029.aux_lem_531 z h_step_46070, map_mul, map_pow] at h1
  · right
    have hJ' : aux_sym_9536 (G^[5] k) (P.x ∘ T) (P.aux_sym_10671 v') := by
      rw [Function.iterate_succ_apply]
      exact hG.aux_lem_26014 hT hD hv'.1
    have h_step_51567 : P.aux_sym_10671 v' ≠ 0 := hv'.2
    have am := hG.aux_sym_5779 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
    set q := P.aux_sym_10671 v / P.aux_sym_10671 v' with hq
    have h_step_49820 : aux_sym_9536 (G^[7] k) (P.x ∘ T) q := by
      have hinv : aux_sym_9536 (G^[6] k) (P.x ∘ T) (P.aux_sym_10671 v')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (am _ _ _ hJ' hJ').2.2.2.1
      have h_step_27776 : aux_sym_9536 (G^[6] k) (P.x ∘ T) (P.aux_sym_10671 v) :=
        aux_sym_10705 (hG.aux_le_lem_5421 (by norm_num) le_rfl) aux_sym_5952
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (am _ _ _ h_step_27776 hinv).2.1
    have h_step_508 : O.valuation q < 1 := by
      by_contra aux_sym_1561
      push_neg at aux_sym_1561
      have h2 : O.valuation (P.aux_sym_10671 v') ≤ O.valuation q * O.valuation (P.aux_sym_10671 v') :=
        le_mul_of_one_le_left' aux_sym_1561
      rw [← map_mul, hq, div_mul_cancel₀ _ h_step_51567] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hiff 7 le_rfl _ h_step_49820).2).mp h_step_508
    have aux_sym_1515 : z.val (P.aux_sym_10671 v) = z.val q * z.val (P.aux_sym_10671 v') := by
      rw [← aux_lem_585 z (hA 7 (by norm_num) _ h_step_49820) (hA 5 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ h_step_51567]
    refine ⟨v', hv', fun l => (hunit 1 (by norm_num) _ (hv'.1 l)).mp (h_step_49380 l), ?_⟩
    have hN := AuxNs6029.ideal_le_of_number_field_place_lem w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show aux_sym_9762.aux_sym_4393 (Sum.inr w : aux_sym_9762 F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Real.exp_log hpos, aux_sym_1515, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end aux_sym_9399

open aux_sym_9399 in
theorem aux_lem_11395 : AuxNs5494.aux_sym_9399 := by
  intro a G G' hS h_step_23503 g L s N E P T e r t b u hT hreg hu hs F _ _ z w hz hw ht hu1
  have hG := hS.1
  obtain ⟨O, h_step_21732, hO⟩ := le_of_number_field_place_lem_6 hz w hw
  have key : ∀ j ≤ L, ∃ u', AuxNs564 (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.aux_sym_10671 u')) ^ e ∨
        exp (j * aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 u)) ≤ w (z.val (P.aux_sym_10671 u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, aux_sym_6589, hv1, aux_sym_6598⟩ := ih (by omega)
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.aux_le_lem_5421 (by omega) le_rfl
      rcases aux_sym_6598 with hstop | h_step_47766
      · exact ⟨v, aux_sym_5167.aux_sym_6159.aux_sym_9399.aux_lem_24747 hmono aux_sym_6589, hv1, Or.inl hstop⟩
      · have h_step_26091 : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have h_step_21241 : G^[8] (G^[j] g) ≤ s := by
          rw [← Function.iterate_add_apply]
          exact (hS.aux_sym_3857 (by omega : 8 + j ≤ 99 * L) g).trans hs
        rcases aux_sym_6402 hG h_step_23503 hT (aux_sym_5167.aux_sym_6159.aux_sym_9399.aux_sym_7600 (hG.aux_sym_582 j g) hreg) hz.aux_sym_7162
          w h_step_21732 hO h_step_21241 ht aux_sym_6589 hv1 with hstop | ⟨v', hv', h_step_49380, h_step_52563⟩
        · exact ⟨v, aux_sym_5167.aux_sym_6159.aux_sym_9399.aux_lem_24747 hmono aux_sym_6589, hv1, Or.inl hstop⟩
        · refine ⟨v', h_step_26091 ▸ hv', h_step_49380, Or.inr ?_⟩
          calc exp (((j + 1 : ℕ) : ℝ) * aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 u))
              = exp (aux_sym_9762.aux_sym_4393 (.inr w)) *
                  (exp ((j : ℝ) * aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 v)) :=
                mul_le_mul_of_nonneg_left h_step_47766 (exp_pos _).le
            _ ≤ w (z.val (P.aux_sym_10671 v')) := h_step_52563
  obtain ⟨u', hu', h_step_14437, aux_sym_6598⟩ := key L le_rfl
  exact ⟨u', aux_sym_5167.aux_sym_6159.aux_sym_9399.aux_lem_24747 ((hS.aux_sym_3857 (by omega : L ≤ 99 * L) g).trans hs) hu',
    h_step_14437, aux_sym_6598⟩

end aux_sym_5167.AuxNs5494
