module

public import Proofs.CombinatoricsGraph.ConvexMeasureNs72ShiftZmodLe72Part2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72
open CombinatoricsGraphNs104 (convex_measure_exists_lem_434 convex_measure_eq_lem_7102 core_arithmetic_eq_lem_17244 convex_measure_eq_lem_6808 core_arithmetic_eq_lem_17486 sum_mem_lem_576
  convex_measure_eq_lem_6298 convex_measure_eq_lem_7358)

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem convex_measure_ne_lem_50 {X : towerBound → ZMod q} {V : towerBound → ℤ} (hX : MatrixLinearNs1134 X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    card_abs_prod_le_lem (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  classical
  refine (card_le_lem_1186 hX hi (fun (v : ℤ) (x : ZMod q) => ((x + v).val : ℤ) ≠ x.val + v)
    fun ω => ?_).trans_eq (by rw [ZMod.card])
  convert (card_abs_zmod_ne_lem q (V ω)).trans (hb ω)

theorem core_arithmetic_mem_of_zmod_lem_6 {X : towerBound → ZMod q} {Z : towerBound → Δ} (hX : MatrixLinearNs1134 X) (hi : Indep X Z) (c : ℤ)
    (P : Δ → ℤ → Prop) : card_abs_prod_le_lem (fun ω => P (Z ω) ((X ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + q), card_abs_prod_le_lem fun ω => P (Z ω) a :=
  (convex_measure_eq_lem_6512 hX hi fun z (x : ZMod q) => P z (x.val + c)).trans
    (zmod_mem_lem_20 q c fun a => card_abs_prod_le_lem fun ω => P (Z ω) a)

theorem core_arithmetic_mem_of_zmod_lem_2 {E : towerBound → ZMod m} {K : towerBound → ZMod k} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E K))
    (hi : Indep (mvpoly_poly_eq_lem_28 E K) Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    card_abs_prod_le_lem (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), card_abs_prod_le_lem fun ω => P (Z ω) a :=
  (convex_measure_eq_lem_6512 hE hi fun z (x : ZMod m × ZMod k) => P z (x.1.val + m * x.2.val + c)).trans
    (zmod_mem_lem_14 m k c fun a => card_abs_prod_le_lem fun ω => P (Z ω) a)

theorem convex_measure_eq_lem_3700 (hk : q / m = k) {X : towerBound → ZMod q} {Z : towerBound → Δ} (hX : MatrixLinearNs1134 X)
    (hi : Indep X Z) : ∃ (E : towerBound → ZMod m) (K : towerBound → ZMod k), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E K) ∧
      Indep (mvpoly_poly_eq_lem_28 E K) Z ∧ card_abs_prod_le_lem (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  classical
  have hN : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hm := NeZero.pos m
  have := NeZero.ne (q : ℝ); have := NeZero.ne (m : ℝ); have := NeZero.ne (k : ℝ)
  let d : ℕ → ZMod m × ZMod k := fun n => (n, (n / m : ℕ))
  have hd : ∀ n < m * k, (d n).1.val + m * (d n).2.val = n := fun n hn => by
    simp [d, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn), Nat.mod_add_div]
  have hc : ∀ c : ZMod m × ZMod k, c.1.val + m * c.2.val < m * k ∧ d (c.1.val + m * c.2.val) = c :=
    fun c => ⟨by nlinarith [ZMod.val_lt c.1, ZMod.val_lt c.2], by
      simp [d, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt c.1)]⟩
  obtain ⟨U, hU, h_step_hyp_61630⟩ := sum_eq_zero_of_submodule_card_lem (ZMod m × ZMod k) (hX.1.mvpoly_poly_eq_lem_28 hi.2.1)
  let W : towerBound → ZMod m × ZMod k := fun ω => if (X ω).val < m * k then d (X ω).val else U ω
  have hS : Loc fun ω => (X ω).val < m * k := hX.1.comp fun x => x.val < m * k
  have hW : Loc W := (hX.1.mvpoly_poly_eq_lem_28 hU.1).comp fun p => if p.1.val < m * k then d p.1.val else p.2
  have hcard : (Fintype.card (ZMod m × ZMod k) : ℝ) = m * k := by simp
  have h₁ : ∀ (B : Δ → Prop) c, card_abs_prod_le_lem (fun ω => W ω = c ∧ B (Z ω) ∧ (X ω).val < m * k) =
      card_abs_prod_le_lem (fun ω => B (Z ω)) / q := fun B c => by
    rw [convex_measure_eq_zero_lem_322 (B := fun ω => X ω = ((c.1.val + m * c.2.val : ℕ) : ZMod q) ∧ B (Z ω)) fun ω => ?_,
      convex_measure_eq_lem_6808 hi (· = _) B, hX.2, ZMod.card, one_div_mul_eq_div]
    have e := ZMod.val_natCast_of_lt (n := q) ((hc c).1.trans_le hN)
    constructor
    · rintro ⟨rfl, hB, h⟩
      simp only [W, h, ite_true, hd _ h, ZMod.natCast_zmod_val, hB, and_self]
    · rintro ⟨e', hB⟩
      simp only [W, e', e, (hc c).1, ite_true, (hc c).2, hB, and_self]
  have h₂ : ∀ (B : Δ → Prop) c, card_abs_prod_le_lem (fun ω => W ω = c ∧ B (Z ω) ∧ ¬(X ω).val < m * k) =
      card_abs_prod_le_lem (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) / (m * k) := fun B c => by
    rw [convex_measure_eq_zero_lem_322 (B := fun ω => U ω = c ∧ B (mvpoly_poly_eq_lem_28 X Z ω).2 ∧ ¬(mvpoly_poly_eq_lem_28 X Z ω).1.val < m * k)
      fun ω => by by_cases h : (X ω).val < m * k <;> simp [W, h],
      convex_measure_eq_lem_6808 h_step_hyp_61630 (· = c) fun p => B p.2 ∧ ¬p.1.val < m * k, hU.2, hcard, one_div_mul_eq_div]
  have h₃ : ∀ B : Δ → Prop, card_abs_prod_le_lem (fun ω => B (Z ω) ∧ (X ω).val < m * k) =
      m * k * (card_abs_prod_le_lem (fun ω => B (Z ω)) / q) := fun B => by
    rw [← sum_mem_lem_576 (A := fun ω => B (Z ω) ∧ (X ω).val < m * k) hW
      ((hi.2.1.mvpoly_poly_eq_lem_28 hX.1).comp fun p => B p.1 ∧ p.2.val < m * k) (s := .univ)
      fun _ _ => Finset.mem_univ _]
    simp only [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have key : ∀ (B : Δ → Prop) c, card_abs_prod_le_lem (fun ω => W ω = c ∧ B (Z ω)) =
      card_abs_prod_le_lem (fun ω => B (Z ω)) / (m * k) := fun B c => by
    have e := convex_measure_eq_lem_2982 (fun ω => B (Z ω)) hS
    rw [convex_measure_eq_lem_2982 _ hS]
    simp only [and_assoc, h₁, h₂]
    rw [show card_abs_prod_le_lem (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) =
      card_abs_prod_le_lem (fun ω => B (Z ω)) - m * k * (card_abs_prod_le_lem (fun ω => B (Z ω)) / q) by linarith [h₃ B]]
    field_simp
    ring
  have hu : ∀ c, card_abs_prod_le_lem (fun ω => W ω = c) = 1 / (m * k) := fun c => by
    simpa [convex_measure_le_lem_2948] using key (fun _ => True) c
  refine ⟨fun ω => (W ω).1, fun ω => (W ω).2, ⟨hW, fun c => (hu c).trans (by rw [hcard])⟩,
    ⟨hW, hi.2.1, fun c z => (key (· = z) c).trans (by rw [hu c]; ring)⟩, ?_⟩
  have e := convex_measure_eq_lem_2982 (fun _ => True) hS
  have h₄ := h₃ fun _ => True
  simp only [true_and, convex_measure_le_lem_2948] at e h₄
  have hq' : (q : ℝ) ≤ m * k + m := by
    exact_mod_cast (hk ▸ Nat.lt_mul_div_succ q hm).le.trans_eq (by ring)
  refine (convex_measure_iff_lem_124 (B := fun ω => ¬(X ω).val < m * k) fun ω hb h => hb (by
    simp only [W, h, ite_true]; exact_mod_cast (hd _ h).symm)).trans ?_
  calc _ = (1 : ℝ) - m * k * (1 / q) := by linarith
    _ = ((q : ℝ) - m * k) / q := by field_simp
    _ ≤ m / q := by gcongr; linarith

theorem abs_le_lem_580 (hm : m ≤ q) {X : towerBound → ZMod q} {Z : towerBound → Δ} (hX : MatrixLinearNs1134 X) (hi : Indep X Z) :
    ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧ Indep E Z ∧ card_abs_prod_le_lem (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hu, hi', h⟩ := convex_measure_eq_lem_3700 (k := q / m) rfl hX hi
  refine ⟨E, convex_measure_eq_lem_6298 hu, hi'.mono (convex_measure_eq_lem_7102 E K) (core_arithmetic_eq_lem_17244 Z),
    h.trans' (convex_measure_iff_lem_124 fun ω hE e => hE ?_)⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem zmod_exists_lem_66 {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : towerBound → ZMod q} {Y : towerBound → ZMod r}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) : ∃ (E : towerBound → ZMod Q) (Y' : towerBound → ZMod r) (K : towerBound → ZMod k),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E Y') ∧ MatrixLinearNs1134 K ∧ Indep K (mvpoly_poly_eq_lem_28 E Y') ∧
      card_abs_prod_le_lem (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤
        Q / q + k / r ∧
      card_abs_prod_le_lem (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨-, hY, hXY⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨E, K, hu, hi, h₁⟩ := convex_measure_eq_lem_3700 hk (convex_measure_eq_lem_6298 h) hXY
  obtain ⟨hE, hK, h_step_hyp_9670⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨hY', hi'⟩ := hi.symm.wittSubspaceDef_454 hY fun p => Equiv.addRight (((p.2.val : ℤ)) : ZMod r)
  have matrix_linear_eq_lem_2540 : ∀ {Γ Θ : Type} (Z : towerBound → Γ) (Z' : towerBound → Θ), IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z Z') (mvpoly_poly_eq_lem_28 Z' Z) :=
    fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have h₂ := convex_measure_ne_lem_50 hY (hi.symm.mono (core_arithmetic_eq_lem_17244 Y) (convex_measure_exists_lem_434 _ fun p => (p.2.val : ℤ)))
    (b := k) fun ω => by rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, _, K, convex_measure_iff_lem_102.2 ⟨hE, hY', (hi'.mono (core_arithmetic_eq_lem_17244 _) (convex_measure_eq_lem_7102 E K)).symm⟩, hK,
    ((hi'.mono (core_arithmetic_eq_lem_17244 _) (matrix_linear_eq_lem_2540 _ _)).convex_measure_eq_lem_18 h_step_hyp_9670.symm).2.mono (core_arithmetic_eq_lem_17244 K) (matrix_linear_eq_lem_2540 _ _),
    (convex_measure_le_lem_1206 fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.coe_addRight] at hC ⊢
      linear_combination hB - (Q : ℤ) * hC)).trans (add_le_add h₁ h₂), h₂⟩

section IsDerivEqZeroPred10
variable {A B Q : ℕ} [NeZero Q] {X : towerBound → ZMod (2 * A + 1)} {Y : towerBound → ZMod (2 * B + 1)}

open Classical in
theorem abs_le_lem_2016 (hk : (2 * A + 1) / Q = k) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {M : ℕ} (h₁ : Q * B ≤ M)
    (h₂ : M ≤ Q * B + Q) (S : Set ℤ) :
    |card_abs_prod_le_lem (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', K, hu, -, -, h₃, -⟩ := zmod_exists_lem_66 hk h
  have e := core_arithmetic_mem_of_zmod_lem_2 hu (convex_measure_eq_lem_6748 hu.1) (-(A + Q * B) : ℤ) fun _ a => a ∈ S
  have hb := abs_le_lem_392 (A := A) (f := fun a => if a ∈ S then (1 : ℝ) else 0)
    (NeZero.pos Q) h₁ h₂ (fun a => by split_ifs <;> norm_num) fun a => by split_ifs <;> norm_num
  rw [← Finset.expect_congr rfl fun a _ => show card_abs_prod_le_lem (fun _ => a ∈ S) = _ from by
    split_ifs with ha <;> simp [ha, convex_measure_le_lem_2948, abs_eq_zero_lem_78], ← e] at hb
  have := abs_ne_lem_44 (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (fun ω => (E ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ)) (· ∈ S)
  rw [convex_measure_eq_zero_lem_322 (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val)
    fun ω => not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩] at this
  exact (abs_sub_le _ _ _).trans (add_le_add (this.trans h₃) hb)

theorem zmod_ne_lem_12 (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E₀, Y', K, -, hK, hi, h₁, h₂⟩ := zmod_exists_lem_66 hk h
  obtain ⟨E₁, h_step_hyp_23638, hi₁, h₃⟩ := abs_le_lem_580 hm hK hi
  obtain ⟨hE, h_lt_hyp_1496⟩ := hi₁.wittSubspaceDef_454 h_step_hyp_23638 fun p => Equiv.subLeft (((p.2.val : ℤ) - B : ℤ) : ZMod m)
  obtain ⟨E, h_exp_le_hyp_114, h_step_hyp_13750, h₄⟩ := convex_measure_ne_lem_104
    (L := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (L' := fun ω => (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun p : ZMod (2 * A + 1) × ZMod (2 * B + 1) =>
      ((p.1.val : ℤ) - A + Q * ((p.2.val : ℤ) - B)))
    ((convex_measure_eq_lem_7358 h).1.comp fun y : ZMod (2 * B + 1) =>
      (((y.val : ℤ) - B : ℤ) : ZMod m)) hE
    (h_lt_hyp_1496.mono (core_arithmetic_eq_lem_17244 _) (convex_measure_exists_lem_434 _
      fun p : ZMod Q × ZMod (2 * B + 1) => (p.1.val + Q * p.2.val + (-(A + Q * B)) : ℤ)))
  have h₅ := (convex_measure_le_lem_1206 (A := fun ω => Equiv.subLeft
    ((((mvpoly_poly_eq_lem_28 E₀ Y' ω).2.val : ℤ) - B : ℤ) : ZMod m) (E₁ ω) ≠ (((Y ω).val - B : ℤ) : ZMod m))
    fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.subLeft_apply, hB, hC]
      push_cast; ring)).trans (add_le_add h₃ h₂)
  have hL := (convex_measure_eq_zero_lem_322 (A := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ≠
      (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E₀ ω).val + Q * (Y' ω).val) fun ω =>
    not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩).trans_le h₁
  exact ⟨E, h_exp_le_hyp_114, h_step_hyp_13750, by linarith⟩

theorem abs_ne_lem_40 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (v : ℤ) : ∃ g : convexMeasureDef_312,
    card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤
        |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨hX', hi'⟩ := hi.wittSubspaceDef_454 hX fun y => Equiv.addRight (((v * ((y.val : ℤ) - B)) : ℤ) : ZMod _)
  have hu := convex_measure_iff_lem_102.2 ⟨hX', hY, hi'⟩
  obtain ⟨g, hg⟩ := conj' h.1 hu.1 (core_arithmetic_eq_lem_17486 h hu)
  refine ⟨g, (convex_measure_ne_lem_50 hX (V := fun ω => v * ((Y ω).val - B))
    (hi.mono (core_arithmetic_eq_lem_17244 X) (convex_measure_exists_lem_434 Y fun y => v * ((y.val : ℤ) - B))) fun ω => ?_).trans'
    (convex_measure_iff_lem_124 fun ω hω e => hω ?_)⟩
  · have hy : ((Y ω).val : ℝ) ≤ 2 * B := by exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt (Y ω))
    push_cast; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(Y ω).val.cast_nonneg (α := ℝ)],
      by linarith⟩) (abs_nonneg _)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrFun hg _)
    simp only [convex_measure_eq_lem_1760, Function.comp_apply] at e₁ e₂ ⊢; rw [e₁, e₂, Equiv.coe_addRight]
    exact Prod.ext (by linear_combination e) rfl

end IsDerivEqZeroPred10

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72
