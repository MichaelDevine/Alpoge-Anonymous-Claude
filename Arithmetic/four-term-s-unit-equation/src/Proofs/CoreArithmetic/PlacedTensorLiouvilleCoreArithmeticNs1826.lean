module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCombinatoricsGraphNs350
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsSumExistsPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsLe1458

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def LogPlacedTensorCost.CoreArithmeticNs1826 {P : Type} (F : LogPlacedTensorCost P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * tensorPower l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (core_arithmetic_eq_lem_4396 D y) ≤ s * l

private theorem card_exists_lem_24 (Q : Type) [DecidableEq Q] (l : ℕ) : tensorPower l (coreArithmeticDef_1280 Q) = coreArithmeticDef_1280 (Fin l → Q) := by
  funext z
  simp only [tensorPower, coreArithmeticDef_1280, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff]
  exact if_congr forall_comm rfl rfl

private theorem log_card_le_lem_56 (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.IsTensorLiouvilleEqPred18 → ∀ s : ℝ,
      F.MatrixLinearExpansionNs (coreArithmeticDef_1280 Q) euclideanCrossFourSites (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq₀⟩ := log_card_abs_le_lem_4 K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s ⟨D, Z, h1, h2, h3⟩ => ?_⟩
  obtain ⟨G, hG, absDef_164⟩ := F.convex_measure_eq_lem_3302 (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num) fun p q => by
    rw [dist_add_left, dist_smul₀]
    norm_num
  have hpos : (fun p : EuclideanPlaneR2 => !₂[0, -3] + (8 : ℝ) • p) ∘ euclidDef_2 = euclideanCrossFourSites := funext fun l => by
    ext i
    by_cases hi : i = l.1 <;> cases hl : l.2 <;> simp [euclidDef_2, euclideanCrossFourSites, hi, hl]
  have zmodDef_48 := hG (core_arithmetic_eq_lem_4396 D euclidDef_2)
  rw [LogPlacedTensorCost.tensor_liouville_eq_lem_760, hpos] at zmodDef_48
  have := hq₀ Q hQ G (absDef_164 _ hF) D Z (fun z => by simpa only [one_div_mul_eq_div] using h1 z) h2
  linarith

private theorem core_arithmetic_prop_of_log_exp_lem_2 (F : Flat) (pos : Λ → EuclideanPlaneR2) (e : CoreArithmeticNs2748 → Λ) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b) {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ Real.exp (η * l))
    (h : TensorLiouvilleNs62 (1 / 2) acc J (tensorPower l (push e (coreArithmeticDef_1280 Q))) (tensorPower l (tensorKronecker x b)))
    (ha : ∀ θ, F.MatrixLinearExpansionNs (tensorPower l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.MatrixLinearExpansionNs (coreArithmeticDef_1280 (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (core_arithmetic_eq_lem_4396 b pos) + F.g pos * η) * l) := by
  have hcard := CoreArithmeticNs84.exp_card_le_of_log_lem_2 hX hY l
  have diff_on_diff_exists_lem_8 : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | h_lt_hyp_1466
    · simpa using mul_nonneg hη l.cast_nonneg
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 h_lt_hyp_1466)).2 matrix_eq_zero_lem_168
  have h_finrank_le_hyp_142 : ∀ a : ℝ, J * (Fintype.card (∀ v, Fin l → X v × Y v) * (Real.exp (a * l) * Real.exp B ^ l)) ≤
      Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by gcongr
      _ = _ := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
  have h1 := LogPlacedTensorCost.MatrixLinearExpansionNs.log_card_prop_lem_2 h fun θ => (ha θ).core_arithmetic_prop_lem_794 hb hb'
  have h2 := h1.core_arithmetic_prop_lem_12 (S := push e (coreArithmeticDef_1280 (Fin l → Q))) (fun _ w i convex_measure_eq_lem_6218 => w convex_measure_eq_lem_6218 i) fun z => by
    rw [← card_exists_lem_24]
    rfl
  refine (h2.tensor_liouville_prop_lem_108 e fun _ _ => Classical.arbitrary Q).mono ?_ (h_finrank_le_hyp_142 H) ?_
  · simpa only [sub_eq_add_neg] using add_le_add_right (h_finrank_le_hyp_142 (-c)) acc
  · linarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (F.log_le_lem_16 pos)]

theorem Flat.subst (F : Flat) (hF : F.IsTensorLiouvilleEqPred18) (pos : Λ → EuclideanPlaneR2) (e : CoreArithmeticNs2748 → Λ) (he : ∀ l, pos (e l) = euclideanCrossFourSites l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 (push e (coreArithmeticDef_1280 Q)) (tensorKronecker x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.CoreArithmeticNs1826 x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (core_arithmetic_eq_lem_4396 b pos) := by
  have h_le_hyp_5894 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log 2 ≤ Real.log (Fintype.card Q) := Real.log_le_log two_pos h_le_hyp_5894
  have hg := F.log_le_lem_16 pos
  have key : ∀ η, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * Real.log (Fintype.card Q)) ≤ s + F.val (core_arithmetic_eq_lem_4396 b pos) + F.g pos * η := fun η hη val_fld_128 => by
    obtain ⟨q₀, hq₀⟩ := log_card_le_lem_56 (|η + 3 * B + H| / Real.log 2) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, polynomial_rings_mem_of_mvpoly_poly_lem_170, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop q₀).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, matrix_eq_zero_lem_168, hrel⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have h_log_eq_hyp_10 : (2 : ℝ) ≤ l := by exact_mod_cast polynomial_rings_mem_of_mvpoly_poly_lem_170
    have hcard : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (Real.log (Fintype.card Q) * l) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      simp
    have h_step_hyp_47996 := core_arithmetic_prop_of_log_exp_lem_2 F pos e hb hX hY hb' hη.le matrix_eq_zero_lem_168 hrel hl
    rw [show pos ∘ e = euclideanCrossFourSites from funext he] at h_step_hyp_47996
    have h_eq_hyp_1326 := hq₀ (Fin l → Q) ?_ F hF _ (h_step_hyp_47996.mono ?_ ?_ le_rfl)
    · rw [hcard, Real.log_exp] at h_eq_hyp_1326
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < l)
      linarith
    · rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    ·
      have h_le_hyp_1738 : ∀ a : ℝ, a ≤ η - 7 * B → Real.exp (a * l) ≤ 1 / (Fintype.card (Fin l → Q) : ℝ) ^ 6 / 2 := by
        intro a ha
        rw [hcard, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_log two_pos, ← Real.exp_sub,
          Real.exp_le_exp]
        push_cast
        have h1 : (a + 6 * Real.log (Fintype.card Q)) * l ≤ -(Real.log 2 / 2) * l := by gcongr; linarith
        nlinarith
      linarith [h_le_hyp_1738 (-(7 * B + 1)) (by linarith), h_le_hyp_1738 (η + 3 * B - c) (by linarith)]
    · rw [hcard, ← Real.exp_mul, Real.exp_le_exp, mul_right_comm]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ h_log_eq_hyp_6, mul_comm]
      gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < 8 * Real.log (Fintype.card Q) + F.g pos := by linarith
  have h1 := key (min (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos))) (by positivity) (min_le_left ..)
  have h2 := (le_div_iff₀ hA).1 (min_le_right (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos)))
  linarith

private theorem prime_le_lem_64 (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.CoreArithmeticNs2866.core_arithmetic_prop_of_prime_lem_78 {F : Flat} {x : CoreArithmeticNs444 EuclideanPlaneR2} {S : Finset ℕ} {s H c : ℝ}
    (h : F.CoreArithmeticNs2866 x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    F.CoreArithmeticNs1826 x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (Frequently.and_eventually h ((prime_le_lem_64 (Real.log #S) hε).and
    (prime_le_lem_64 (F.g x.y * Real.log #S) hε))).mono ?_
  rintro m ⟨⟨b, w, hw, mvpoly_poly_tot_deg_le_lem_206⟩, hS1, hS2⟩ θ
  have hs0 : 0 ≤ max s 0 * m := mul_nonneg (le_max_right ..) m.cast_nonneg
  have key := LogPlacedTensorCost.MatrixLinearExpansionNs.log_prop_of_coprime_abs_lem (F := F.toLogPlacedTensorCost) (y := x.y) (δ := Real.exp (-c * m)) S (q := fun p => p ^ b p)
    (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' coeff_ne_zero_of_val_lem => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') coeff_ne_zero_of_val_lem) (hx.tensorPower m)
    (fun p hp z => by simpa only [Nat.cast_pow] using (hw p hp).2.2.1 z) (fun p hp => (hw p hp).2.1) hs0
    (fun p hp => ?_) (fun z => ?_) θ
  · refine key.mono le_rfl ?_ (by linarith)
    rw [add_mul, Real.exp_add, mul_comm]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hS1)
  · by_cases h0 : w p = 0
    · rwa [h0, F.zero]
    · exact ((hw p hp).2.2.2 h0).trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.cast_nonneg)
  · rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    simpa only [Nat.cast_pow] using mvpoly_poly_tot_deg_le_lem_206 z

theorem LogPlacedTensorCost.CoreArithmeticNs1826.core_arithmetic_prop_of_inj_lem {P : Type} {F : LogPlacedTensorCost P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c : ℝ}
    (h : F.CoreArithmeticNs1826 x y s H c) (A : ∀ v, Finset (X v)) :
    F.CoreArithmeticNs1826 (fun z : ∀ v, A v => x fun v => z v) y s H c :=
  Frequently.mono h fun _ hl θ => LogPlacedTensorCost.MatrixLinearExpansionNs.core_arithmetic_prop_lem_12 (hl θ) (fun _ w i => w i) fun _ => rfl

theorem LogPlacedTensorCost.CoreArithmeticNs1826.move {P : Type} {F : LogPlacedTensorCost P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c N r : ℝ}
    (h : F.CoreArithmeticNs1826 x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.CoreArithmeticNs1826 x y' (s + r * N) H c :=
  Frequently.mono h fun l hl θ =>
    (LogPlacedTensorCost.MatrixLinearExpansionNs.move (hl θ) (CoreArithmeticNs84.log_card_sum_le_lem_52 hN l) y' hr hy).mono le_rfl le_rfl (le_of_eq (by ring))

theorem LogPlacedTensorCost.CoreArithmeticNs1826.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : LogPlacedTensorCost P} {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.CoreArithmeticNs1826 x (y ∘ f) s H c) :
    F.CoreArithmeticNs1826 (PlacedTensorLiouville.push f x) y s H c :=
  Frequently.mono h fun _ hl θ => LogPlacedTensorCost.MatrixLinearExpansionNs.core_arithmetic_prop_lem_212 f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem LogPlacedTensorCost.CoreArithmeticNs1826.tensorPower {P : Type} {F : LogPlacedTensorCost P} {x : (∀ v, X v) → ℚ} (hx : Integral x) {y : Λ → P} {s H c : ℝ}
    (h : F.CoreArithmeticNs1826 x y s H c) {ϱ : ℕ} (h_lt_hyp_82 : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.CoreArithmeticNs1826 (PlacedTensorLiouville.tensorPower ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, hA, hxA⟩ := CoreArithmeticNs84.exp_abs_sum_le_lem x
  set K := ϱ * (|s| + |H| + |c| + A + F.val (core_arithmetic_eq_lem_4396 x y)) with hK
  obtain ⟨L₀, h_lt_hyp_1648⟩ := eventually_atTop.1 (prime_le_lem_64 K hε)
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨m, hm, h_step_hyp_47996⟩ := frequently_atTop.1 h (max L L₀ * ϱ)
  obtain ⟨l, r, hr, h_le_hyp_10594⟩ : ∃ l r, r ≤ ϱ ∧ m + r = l * ϱ :=
    ⟨m / ϱ + 1, ϱ - m % ϱ, Nat.sub_le .., by
      have := Nat.mod_lt m h_lt_hyp_82
      have := Nat.div_add_mod' m ϱ
      rw [add_mul]
      omega⟩
  have hl : max L L₀ ≤ l := Nat.le_of_mul_le_mul_right (hm.trans (Nat.le.intro h_le_hyp_10594)) h_lt_hyp_82
  have h_le_hyp_832 := h_lt_hyp_1648 l (le_of_max_le_right hl)
  have hm' : (m : ℝ) = l * ϱ - r := eq_sub_of_add_eq (by exact_mod_cast h_le_hyp_10594)
  have hF := F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 x y)
  have h_norm_le_hyp_162 : r * (|s| + |H| + |c| + A + F.val (core_arithmetic_eq_lem_4396 x y)) ≤ K := by
    rw [hK]
    gcongr
  have h_step_hyp_20100 : ∀ a : ℝ, a ≤ |s| + |H| + |c| + A + F.val (core_arithmetic_eq_lem_4396 x y) → r * a ≤ ε * l := fun a ha =>
    (mul_le_mul_of_nonneg_left ha r.cast_nonneg).trans (h_norm_le_hyp_162.trans h_le_hyp_832)
  have hs := abs_nonneg s
  have hH := abs_nonneg H
  have hc := abs_nonneg c
  refine ⟨l, le_of_max_le_left hl, fun θ => (LogPlacedTensorCost.MatrixLinearExpansionNs.IsWittSubspaceLtPred2 (h_step_hyp_47996 θ) hx hxA h_le_hyp_10594).mono ?_ ?_ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [h_step_hyp_20100 (c + A) (by linarith [le_abs_self c])]
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [h_step_hyp_20100 (-H + A) (by linarith [neg_le_abs H])]
  · rw [hm']
    linarith [h_step_hyp_20100 (-s + F.val (core_arithmetic_eq_lem_4396 x y)) (by linarith [neg_le_abs s])]

end PlacedTensorLiouville
