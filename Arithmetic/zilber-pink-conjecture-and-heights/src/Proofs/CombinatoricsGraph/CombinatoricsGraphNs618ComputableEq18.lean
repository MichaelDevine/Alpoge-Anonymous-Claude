module

public import Proofs.CoreArithmetic.MatrixLinearNs370GeneralPosition

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666

section ConvexMeasureNs564

variable {ι : Type} {n : ℕ}

def computable_eq_lem_18 (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 :=
  ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem convex_measure_eq_lem_4330 (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) :
    computable_eq_lem_18 (A + B) l m = computable_eq_lem_18 A l m + computable_eq_lem_18 B l m := by
  simp only [computable_eq_lem_18, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem combinatorics_graph_le_lem_932 (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) :
    A (l, j) ≤ computable_eq_lem_18 A l m := by
  simpa [h, computable_eq_lem_18] using Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j)
    else 0) (fun _ _ => zero_le) (Finset.mem_univ j)

theorem combinatorics_graph_eq_zero_lem_214 {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ}
    (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) : computable_eq_lem_18 A l m = 0 :=
  Finset.sum_eq_zero fun j _ => by split_ifs with hj; exacts [h j hj, rfl]

variable [DecidableEq ι]

theorem combinatorics_graph_le_lem_186 (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    computable_eq_lem_18 (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [computable_eq_lem_18, Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  by_cases hl : l = l₀ <;> by_cases hm : m ≤ (j₀ : ℕ) <;> simp [Pi.single_apply, hl, hm]

variable [Fintype ι]

private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card

private theorem split (C : ι × Fin n → ℝ≥0) (q : ι × Fin n) {t : ℝ≥0} (ht : t ≤ C q) :
    C = Pi.single q t + (C - Pi.single q t) ∧ size (C - Pi.single q t) ≤ size C ∧
      (t = C q → C q ≠ 0 → size (C - Pi.single q t) < size C) := by
  have sub : (Finset.univ.filter fun r => (C - Pi.single q t : ι × Fin n → ℝ≥0) r ≠ 0) ⊆
      Finset.univ.filter fun r => C r ≠ 0 := fun r => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h h0 => h (by simp [h0])
  refine ⟨funext fun r => ?_, Finset.card_le_card sub, fun e h0 =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [e]⟩)⟩
  by_cases hr : r = q
  · subst hr; simp [add_tsub_cancel_of_le ht]
  · simp [Pi.single_apply, hr]

theorem combinatorics_graph_prop_lem_924 (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, computable_eq_lem_18 A l (m + i) ≤ computable_eq_lem_18 B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ s ih =>
  by_cases hA : A = 0
  · exact hA ▸ zero B
  obtain ⟨⟨l, j⟩, hq⟩ : ∃ q, A q ≠ 0 := by by_contra! c; exact hA (funext c)
  obtain ⟨k, hk, top⟩ := Finset.exists_max_image (Finset.univ.filter fun k : Fin n => A (l, k) ≠ 0)
    (fun k => (k : ℕ)) ⟨j, by simpa using hq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk top
  have top' : ∀ k' : Fin n, (k : ℕ) < k' → A (l, k') = 0 := fun k' hk' => by_contra fun c => by
    have := top k' c; omega
  rcases lt_or_ge (k : ℕ) i with hki | hki
  · obtain ⟨e, -, lt⟩ := split A (l, k) le_rfl
    have key := add _ _ _ _ (low l k (A (l, k)) hki) (ih _ (hs ▸ Nat.add_lt_add_right (lt rfl hk) _)
      (B := B) (fun l' m => le_add_self.trans ((convex_measure_eq_lem_4330 _ _ _ _).symm.trans_le (e ▸ h l' m))) rfl)
    rwa [← e, zero_add] at key
  obtain ⟨k', hk', hB⟩ : ∃ k' : Fin n, (k : ℕ) - i ≤ k' ∧ B (l, k') ≠ 0 := by
    by_contra! c
    have := (combinatorics_graph_le_lem_932 A l (le_refl (k : ℕ))).trans (Nat.sub_add_cancel hki ▸ h l ((k : ℕ) - i))
    exact hk (le_antisymm (combinatorics_graph_eq_zero_lem_214 (fun j hj => c j hj) ▸ this) zero_le)
  obtain ⟨eA, coreArithmeticDef_2880, h_step_hyp_23838⟩ := split A (l, k) (min_le_left (A (l, k)) (B (l, k')))
  obtain ⟨eB, artin_galois_le_lem_508, h_step_hyp_55086⟩ := split B (l, k') (min_le_right (A (l, k)) (B (l, k')))
  set t := min (A (l, k)) (B (l, k'))
  have key := add _ _ _ _ (pair l k k' t (by omega)) (ih _ ?_ (A := A - Pi.single (l, k) t)
    (B := B - Pi.single (l, k') t) (fun l' m => ?_) rfl)
  · rwa [← eA, ← eB] at key
  · rcases min_choice (A (l, k)) (B (l, k')) with e | e
    · exact hs ▸ Nat.add_lt_add_of_lt_of_le (h_step_hyp_23838 e hk) artin_galois_le_lem_508
    · exact hs ▸ Nat.add_lt_add_of_le_of_lt coreArithmeticDef_2880 (h_step_hyp_55086 e hB)
  have hm := h l' m
  rw [eA, eB, convex_measure_eq_lem_4330, convex_measure_eq_lem_4330, combinatorics_graph_le_lem_186, combinatorics_graph_le_lem_186] at hm
  by_cases c1 : l' = l ∧ m + i ≤ k <;> by_cases c2 : l' = l ∧ m ≤ k'
  · rw [if_pos c1, if_pos c2] at hm; exact (add_le_add_iff_left t).1 hm
  · exact absurd ⟨c1.1, by omega⟩ c2
  · have : ¬m + i ≤ k := fun hh => c1 ⟨c2.1, hh⟩
    obtain rfl := c2.1
    rw [combinatorics_graph_eq_zero_lem_214 fun j' hj' => by simp [top' j' (by omega)]]; exact zero_le
  · rwa [if_neg c1, if_neg c2, zero_add, zero_add] at hm

end ConvexMeasureNs564

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def PolynomialRingsNs1658 (κ : ZMod (p ^ n)) (x y : ConvexMeasureNs1340 W n) : Prop :=
  ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem core_arithmetic_eq_lem_11714 {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (β : (ZMod (p ^ n))ˣ)
    (κ : ZMod (p ^ n)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => β * E ω + κ * E' ω) E') :=
  hE.wittSubspaceDef_454 fun c => (Units.mulLeft β).trans (Equiv.addRight (κ * c))

theorem combinatorics_graph_eq_of_zmod_lem_14 {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (κ : ZMod (p ^ n)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + κ * E' ω) E') :=
  hE.matrix_linear_eq_lem_2346 fun c => κ * c

theorem PolynomialRingsNs1658.smul {κ : ZMod (p ^ n)} {x y : ConvexMeasureNs1340 W n} (h : PolynomialRingsNs1658 κ x y) (t : ℝ≥0) :
    PolynomialRingsNs1658 κ (fun E => t • x E) fun E => t • y E :=
  fun E E' hE => by rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, h E E' hE]

theorem PolynomialRingsNs1658.mul {κ : ZMod (p ^ n)} {x y : ConvexMeasureNs1340 W n} (h : PolynomialRingsNs1658 κ x y) (χ : ZMod (p ^ n)) :
    PolynomialRingsNs1658 (κ * χ) x y := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have key : ∀ m : ℕ, PolynomialRingsNs1658 (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => intro E E' _; simp
    | succ m ih =>
      intro E E' hE
      have e : (fun ω => E ω + κ * ((m + 1 : ℕ) : ZMod (p ^ n)) * E' ω) =
          fun ω => E ω + κ * m * E' ω + κ * E' ω := by funext ω; push_cast; ring
      rw [e, h _ _ (combinatorics_graph_eq_of_zmod_lem_14 hE (κ * m)), ih E E' hE]
  simpa using key χ.val

theorem PolynomialRingsNs1658.congr {κ : ZMod (p ^ n)} {x y x' y' : ConvexMeasureNs1340 W n} (h : PolynomialRingsNs1658 κ x y)
    (hx : ∀ E, MatrixLinearNs1134 E → x' E = x E) (hy : ∀ E, MatrixLinearNs1134 E → y' E = y E) :
    PolynomialRingsNs1658 κ x' y' := fun E E' hE => by
  rw [hx _ (combinatorics_graph_eq_of_zmod_lem_14 hE κ).computable_eq_lem_10, hx _ hE.computable_eq_lem_10, hy _ hE.snd]; exact h E E' hE

theorem zmod_iff_lem_88 {x y : ConvexMeasureNs1340 W n} : PolynomialRingsNs1658 1 x y ↔ Le x y := by simp only [PolynomialRingsNs1658, Le, one_mul]

theorem zmod_prop_lem_50 {l : ℝ} (T : CoreArithmeticNs106 D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ}
    (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  have := i.2
  rcases le_or_gt j j' with h_step_hyp_38906 | h_step_hyp_38906
  · rw [← one_mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)]
    exact (zmod_iff_lem_88.2 (T.convex_measure_prop_lem_922 j j' h_step_hyp_38906 hj')).mul _
  · obtain rfl : j = j' + 1 := by omega
    rw [show (i : ℕ) = 1 by omega, pow_one]
    exact PolynomialRingsNs1658.mul (fun L L' hL => T.prop_fld_660 j' (by omega) L L' hL) χ

variable [W.IsDense] (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) (h : CoreArithmeticNs3062 p η Λ)

include h

omit T in
theorem convex_measure_eq_lem_5384 {T : ∀ l : Λ, CoreArithmeticNs106 D n η l} {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E'))
    {x x' y y' : W.M.F} (hx : x ∈ cone_2 T E) (hx' : x' ∈ cone_2 T E) (hy : y ∈ cone_2 T E')
    (hy' : y' ∈ cone_2 T E') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  have c := fun {E₀ : towerBound → ZMod (p ^ n)} (h₀ : MatrixLinearNs1134 E₀) {z} (hz : z ∈ cone_2 T E₀) => core_arithmetic_eq_lem_20042 h₀ h hz
  exact (convex_measure_eq_lem_7626 hE.mvpoly_poly_val_le_lem (c hE.computable_eq_lem_10 hx).1 (c hE.computable_eq_lem_10 hx').1
    (c hE.computable_eq_lem_10 ((core_arithmetic_eq_lem_1108 T hE.computable_eq_lem_10 h).box _ hx _ hx')).1
    (c hE.computable_eq_lem_10 hx).2 (c hE.computable_eq_lem_10 hx').2 (c hE.snd hy).2 (c hE.snd hy').2).2.2.symm

open Classical in
theorem zmod_prop_lem_68 (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0}
    (hAB : ∀ l m, computable_eq_lem_18 A l (m + i) ≤ computable_eq_lem_18 B l m) :
    PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (coreArithmeticDef_2094 T A) (coreArithmeticDef_2094 T B) := by
  refine combinatorics_graph_prop_lem_924 (i : ℕ)
    (P := fun A B => PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (coreArithmeticDef_2094 T A) (coreArithmeticDef_2094 T B)) ?_ ?_ ?_ ?_ hAB
  · intro A B A' B' hA hA' E E' hE
    have h1 := combinatorics_graph_eq_of_zmod_lem_14 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    rw [combinatorics_graph_eq_lem_6112 T h1.computable_eq_lem_10 h, combinatorics_graph_eq_lem_6112 T hE.snd h, combinatorics_graph_eq_lem_6112 T hE.computable_eq_lem_10 h,
      convex_measure_eq_lem_5384 h h1 (core_arithmetic_mem_lem_46 T _ A) (core_arithmetic_mem_lem_46 T _ A') (core_arithmetic_mem_lem_46 T _ B) (core_arithmetic_mem_lem_46 T _ B'),
      hA E E' hE, hA' E E' hE,
      ← convex_measure_eq_lem_5384 h hE (core_arithmetic_mem_lem_46 T _ A) (core_arithmetic_mem_lem_46 T _ A') (core_arithmetic_mem_lem_46 T _ B) (core_arithmetic_mem_lem_46 T _ B')]
  · intro B E E' _; rw [sum_eq_zero_lem_160, sum_eq_zero_lem_160]
  · intro l j t hj E E' _
    rw [core_arithmetic_eq_of_zmod_lem_92 T _ (E' := E) fun l' j' coeff_ne_zero_of_val_lem ω => ?_]
    obtain ⟨-, rfl⟩ : l' = l ∧ j' = j :=
      Prod.mk.inj (by by_contra c; exact coeff_ne_zero_of_val_lem (by simp [Pi.single_apply, c]))
    rw [show E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω - E ω =
      (p : ZMod (p ^ n)) ^ (i : ℕ) * (χ * E' ω) by ring]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  · intro l j j' t hj
    have := j.2; have := j'.2
    refine ((zmod_prop_lem_50 (T l) i χ (j := j + 1) (j' := j' + 1) (by omega) (by omega) (by omega)).smul
      t).congr (fun E hE => ?_) fun E hE => ?_
    · rw [combinatorics_graph_eq_lem_618 T hE h (l, j) fun q hq => by simp [Pi.single_apply, hq]]; simp
    · rw [combinatorics_graph_eq_lem_618 T hE h (l, j') fun q hq => by simp [Pi.single_apply, hq]]; simp

theorem combinatorics_graph_eq_lem_2834 (a : Λ × Fin n → ℝ≥0) : Le (coreArithmeticDef_2094 T a) (coreArithmeticDef_2094 T a) :=
  zmod_iff_lem_88.1 (by simpa using zmod_prop_lem_68 T h 0 1 (A := a) (B := a) fun _ _ => le_rfl)

private def zmodDef_146 (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 :=
  fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

theorem combinatorics_graph_eq_of_sum_lem_34 (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (coreArithmeticDef_2094 T a) fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E := by
  rcases n with _ | k
  · intro E E' _; simp only [show a = 0 from funext fun q => q.2.elim0, sum_eq_zero_lem_160]
  have hL : Le (coreArithmeticDef_2094 T a) (coreArithmeticDef_2094 T (zmodDef_146 Λ (k + 1) ϱ)) := zmod_iff_lem_88.1 (by
    simpa using zmod_prop_lem_68 T h 0 1 (A := a) (B := zmodDef_146 Λ (k + 1) ϱ) fun l m => by
      by_cases hm : m ≤ k
      · refine (Finset.sum_le_sum fun j _ => ?_).trans ((ha l).trans ?_)
        · split_ifs <;> simp
        · simpa [zmodDef_146] using combinatorics_graph_le_lem_932 (zmodDef_146 Λ (k + 1) ϱ) l (j := Fin.last k) hm
      · rw [combinatorics_graph_eq_zero_lem_214 fun j hj => absurd j.2 (by omega)]; exact zero_le)
  intro E E' hE
  have val_fld_2826 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') := hE.matrix_linear_eq_lem_2346 fun c => c
  have K := core_arithmetic_eq_lem_1108 T hE.snd h
  have hc : coreArithmeticDef_2094 T (zmodDef_146 Λ (k + 1) ϱ) E' = core_arithmetic_prop_lem_1546 Finset.univ fun l => ϱ • (T l).G (k + 1) E' := by
    show core_arithmetic_prop_lem_1546 Finset.univ
      (fun q : Λ × Fin (k + 1) => zmodDef_146 Λ (k + 1) ϱ q • (T q.1).G (q.2 + 1) E') = _
    refine (K.core_arithmetic_eq_lem_23568 ⟨fun l => (l, Fin.last k), by intro _ _ e; exact (Prod.mk.inj e).1⟩
      (fun q => K.smul _ _ (core_arithmetic_prop_of_zmod_lem_86 T _ _ (by have := q.2.2; omega))) fun q hq => ?_).trans
      (convex_measure_eq_lem_5068 fun l _ => ?_)
    · have : (q.2 : ℕ) ≠ k := fun e => hq ⟨q.1, Prod.ext rfl (Fin.ext e.symm)⟩
      simp [zmodDef_146, this]
    · show (if ((Fin.last k : Fin (k + 1)) : ℕ) + 1 = k + 1 then ϱ else 0) • _ = _
      rw [if_pos (by simp)]; rfl
  have hF : ϱ • IsMvpolyPolyIdealEqZeroPred12 W E' = coreArithmeticDef_2094 T (zmodDef_146 Λ (k + 1) ϱ) E' ⊞₂ ϱ • sumDef_450 D (k + 1) η Λ E' := by
    rw [hc, ← core_arithmetic_eq_lem_20100 T hE.snd h, convex_measure_eq_lem_5054, convex_measure_eq_lem_336]
  have hr : ϱ • sumDef_450 D (k + 1) η Λ E' ∈ cone_2 T E' := K.smul _ _ ⟨_, .gen .IsCombinatoricsGraphLtPred14⟩
  have mvpoly_poly_eq_lem_1986 := convex_measure_eq_lem_5384 h val_fld_2826 (core_arithmetic_mem_lem_46 T _ a) (core_arithmetic_eq_lem_1108 T val_fld_2826.computable_eq_lem_10 h).zero
    (core_arithmetic_mem_lem_46 T E' (zmodDef_146 Λ (k + 1) ϱ)) hr
  have polynomial_rings_eq_lem_4406 := convex_measure_eq_lem_5384 h hE (core_arithmetic_mem_lem_46 T _ a) (core_arithmetic_eq_lem_1108 T hE.computable_eq_lem_10 h).zero
    (core_arithmetic_mem_lem_46 T E' (zmodDef_146 Λ (k + 1) ϱ)) hr
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  beta_reduce; rw [hF, mvpoly_poly_eq_lem_1986, hL E E' hE, ← polynomial_rings_eq_lem_4406]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
