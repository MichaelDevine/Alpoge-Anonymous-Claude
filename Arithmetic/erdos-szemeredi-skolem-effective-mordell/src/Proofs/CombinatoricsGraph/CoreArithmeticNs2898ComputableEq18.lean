module

public import Proofs.CoreArithmetic.CoreArithmeticNs2898GeneralPosition

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
open CoreArithmeticNs3666

section ConvexMeasureNs564
variable {ι : Type} {n : ℕ}
def computable_eq_lem_18 (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 := ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem convex_measure_eq_lem_4330 (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : computable_eq_lem_18 (A + B) l m = computable_eq_lem_18 A l m + computable_eq_lem_18 B l m := by
  simp only [computable_eq_lem_18, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem combinatorics_graph_le_lem_932 (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) : A (l, j) ≤ computable_eq_lem_18 A l m :=
  (ite_eq_left h).ge.trans (Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j))
theorem combinatorics_graph_eq_zero_lem_214 {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ} (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) :
    computable_eq_lem_18 A l m = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 (h j)

variable [DecidableEq ι]
theorem combinatorics_graph_le_lem_186 (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    computable_eq_lem_18 (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [computable_eq_lem_18, Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  by_cases e : l = l₀ <;> simp [e]

private theorem combinatorics_graph_ne_lem_76 {κ : Type} [DecidableEq κ] (A : κ → ℝ≥0) (q : κ) {t : ℝ≥0} (h : t ≤ A q) :
    ∃ A' : κ → ℝ≥0, A = A' + Pi.single q t ∧ A' q = A q - t ∧ ∀ q' ≠ q, A' q' = A q' := by
  refine ⟨Function.update A q (A q - t), funext fun q' => ?_, by simp, fun q' e => by simp [e]⟩
  rcases eq_or_ne q' q with rfl | e
  · simp [tsub_add_cancel_of_le h]
  · simp [e]

variable [Fintype ι]
private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card
omit [DecidableEq ι] in
private theorem matrix_linear_le_lem_2 {A A' : ι × Fin n → ℝ≥0} {q t} (h : A' q = A q - t) (h' : ∀ q' ≠ q, A' q' = A q') :
    size A' ≤ size A ∧ (A q ≠ 0 → t = A q → size A' < size A) := by
  have sub : (Finset.univ.filter fun q => A' q ≠ 0) ⊆ Finset.univ.filter fun q => A q ≠ 0 :=
    Finset.monotone_filter_right _ fun q' _ hq' e => hq' (by
      rcases eq_or_ne q' q with rfl | ne
      · rw [h, e, zero_tsub]
      · rw [h' q' ne, e])
  exact ⟨Finset.card_le_card sub, fun h0 e => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [h, e]⟩)⟩

theorem combinatorics_graph_prop_lem_924 (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, computable_eq_lem_18 A l (m + i) ≤ computable_eq_lem_18 B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  rcases (Finset.univ.filter fun q => A q ≠ 0).eq_empty_or_nonempty with e | ne
  · rw [show A = 0 from funext fun q => by simpa using Finset.filter_eq_empty_iff.1 e (Finset.mem_univ q)]
    exact zero B
  obtain ⟨⟨l, j⟩, hq, max⟩ := Finset.exists_max_image _ (fun q : ι × Fin n => q.2) ne
  replace hq : A (l, j) ≠ 0 := by simpa using hq
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · obtain ⟨A', e, h₁, h₂⟩ := combinatorics_graph_ne_lem_76 A (l, j) le_rfl
    have lt := (matrix_linear_le_lem_2 h₁ h₂).2 hq rfl
    have := add _ _ _ _ (ih _ (by omega) (A := A') (B := B) (fun l' m => le_trans ?_ (h l' m)) rfl)
      (low l j (A (l, j)) hj)
    · rwa [← e, add_zero] at this
    · rw [e, convex_measure_eq_lem_4330]; exact le_self_add
  obtain ⟨j', hj', hB⟩ : ∃ j' : Fin n, (j : ℕ) - i ≤ j' ∧ B (l, j') ≠ 0 := by
    by_contra! none
    have := (combinatorics_graph_le_lem_932 A l (Nat.sub_add_cancel hj).le).trans (h l (j - i))
    exact hq (le_zero_iff.1 (this.trans_eq (combinatorics_graph_eq_zero_lem_214 none)))
  obtain ⟨A', eA, a₁, a₂⟩ := combinatorics_graph_ne_lem_76 A (l, j) (min_le_left _ (B (l, j')))
  obtain ⟨B', eB, b₁, b₂⟩ := combinatorics_graph_ne_lem_76 B (l, j') (min_le_right (A (l, j)) _)
  have lt : size A' + size B' < size A + size B := by
    rcases le_total (A (l, j)) (B (l, j')) with hle | hle
    · exact add_lt_add_of_lt_of_le ((matrix_linear_le_lem_2 a₁ a₂).2 hq (min_eq_left hle)) (matrix_linear_le_lem_2 b₁ b₂).1
    · exact add_lt_add_of_le_of_lt (matrix_linear_le_lem_2 a₁ a₂).1 ((matrix_linear_le_lem_2 b₁ b₂).2 hB (min_eq_right hle))
  have := add _ _ _ _ (ih _ (hs ▸ lt) (A := A') (B := B') (fun l' m => ?_) rfl)
    (pair l j j' (min (A (l, j)) (B (l, j'))) (by omega))
  · rwa [← eA, ← eB] at this
  rcases le_or_gt (m + i) j with hm | hm
  · have := h l' m
    generalize min (A (l, j)) (B (l, j')) = t at eA eB
    rw [eA, eB, convex_measure_eq_lem_4330, convex_measure_eq_lem_4330, combinatorics_graph_le_lem_186, combinatorics_graph_le_lem_186] at this
    simpa only [hm, show m ≤ j' by omega, add_le_add_iff_right] using this
  · refine (combinatorics_graph_eq_zero_lem_214 fun k hk => ?_).trans_le zero_le
    have hk' : j < k := hm.trans_le hk
    rw [a₂ _ fun e => hk'.ne' (congrArg Prod.snd e)]
    by_contra hA
    exact (max (l', k) (by simpa using hA)).not_gt hk'
end ConvexMeasureNs564

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def PolynomialRingsNs1658 (κ : ZMod (p ^ n)) (x y : ConvexMeasureNs1340 W n) : Prop :=
  ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem core_arithmetic_eq_lem_11714 {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => β * E ω + κ * E' ω) E') := by
  obtain ⟨h, h', ind⟩ := convex_measure_iff_lem_102.1 hE
  have := ind.wittSubspaceDef_454 h fun y => β.mulLeft.trans (Equiv.addRight (κ * y))
  exact convex_measure_iff_lem_102.2 ⟨this.1, h', this.2⟩
theorem combinatorics_graph_eq_of_zmod_lem_14 {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (κ : ZMod (p ^ n)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + κ * E' ω) E') := by simpa using core_arithmetic_eq_lem_11714 hE 1 κ

theorem PolynomialRingsNs1658.smul {κ : ZMod (p ^ n)} {x y : ConvexMeasureNs1340 W n} (h : PolynomialRingsNs1658 κ x y) (t : ℝ≥0) :
    PolynomialRingsNs1658 κ (fun E => t • x E) fun E => t • y E := fun E E' hE => by rw [← convex_measure_eq_lem_5054, h E E' hE, convex_measure_eq_lem_5054]
theorem PolynomialRingsNs1658.mul {κ : ZMod (p ^ n)} {x y : ConvexMeasureNs1340 W n} (h : PolynomialRingsNs1658 κ x y) (χ : ZMod (p ^ n)) : PolynomialRingsNs1658 (κ * χ) x y := by
  have nat : ∀ m : ℕ, PolynomialRingsNs1658 (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => exact fun E E' _ => by simp
    | succ m ih =>
      intro E E' hE
      rw [← ih E E' hE, ← h _ E' (combinatorics_graph_eq_of_zmod_lem_14 hE (κ * m))]
      simp only [Nat.cast_succ, mul_add, mul_one, add_mul, add_assoc]
  exact ZMod.natCast_zmod_val χ ▸ nat χ.val
theorem PolynomialRingsNs1658.congr {κ : ZMod (p ^ n)} {x y x' y' : ConvexMeasureNs1340 W n} (h : PolynomialRingsNs1658 κ x y) (hx : ∀ E, MatrixLinearNs1134 E → x' E = x E)
    (hy : ∀ E, MatrixLinearNs1134 E → y' E = y E) : PolynomialRingsNs1658 κ x' y' := fun E E' hE => by
  rw [hx _ (convex_measure_iff_lem_102.1 (combinatorics_graph_eq_of_zmod_lem_14 hE κ)).1, hx _ (convex_measure_iff_lem_102.1 hE).1, hy _ (convex_measure_iff_lem_102.1 hE).2.1,
    h E E' hE]
theorem zmod_iff_lem_88 {x y : ConvexMeasureNs1340 W n} : PolynomialRingsNs1658 1 x y ↔ Le x y := by simp only [PolynomialRingsNs1658, Le, one_mul]

theorem zmod_prop_lem_50 {l : ℝ} (T : CoreArithmeticNs106 D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : j ≤ j' + i) : PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (zmod_iff_lem_88.2 (T.convex_measure_prop_lem_922 j j' hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    simpa using PolynomialRingsNs1658.mul (κ := p) (T.prop_fld_660 j' hj) χ

variable [W.IsDense] (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) (h : CoreArithmeticNs3062 p η Λ)
include h
omit T in
theorem convex_measure_eq_lem_5384 {T : ∀ l : Λ, CoreArithmeticNs106 D n η l} {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) {x x' y y' : W.M.F}
    (hx : x ∈ cone_2 T E) (hx' : x' ∈ cone_2 T E) (hy : y ∈ cone_2 T E') (hy' : y' ∈ cone_2 T E') :
    (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1 hE
  exact (convex_measure_eq_lem_7626 ind (core_arithmetic_eq_lem_20042 h₁ h hx).1 (core_arithmetic_eq_lem_20042 h₁ h hx').1
    (core_arithmetic_eq_lem_20042 h₁ h ((core_arithmetic_eq_lem_1108 T h₁ h).box _ hx _ hx')).1 (core_arithmetic_eq_lem_20042 h₁ h hx).2 (core_arithmetic_eq_lem_20042 h₁ h hx').2
    (core_arithmetic_eq_lem_20042 h₂ h hy).2 (core_arithmetic_eq_lem_20042 h₂ h hy').2).2.2.symm

open Classical in
theorem zmod_prop_lem_68 (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0} (hAB : ∀ l m, computable_eq_lem_18 A l (m + i) ≤ computable_eq_lem_18 B l m) :
    PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (coreArithmeticDef_2094 T A) (coreArithmeticDef_2094 T B) := by
  have single : ∀ l j t E, MatrixLinearNs1134 E → coreArithmeticDef_2094 T (Pi.single (l, j) t) E = t • (T l).G (j + 1) E := fun l j t E hE => by
    rw [combinatorics_graph_eq_lem_618 T hE h (l, j) fun _ e => by simp [e], Pi.single_eq_same]
  refine combinatorics_graph_prop_lem_924 (P := fun A B => PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (coreArithmeticDef_2094 T A) (coreArithmeticDef_2094 T B)) i
    (fun A B A' B' s s' E E' hE => ?_) (fun B E E' _ => by rw [sum_eq_zero_lem_160, sum_eq_zero_lem_160]) (fun l j t hj => ?_)
    (fun l j j' t hj => ?_) hAB
  · have h_exp_le_hyp_114 := combinatorics_graph_eq_of_zmod_lem_14 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    have m := core_arithmetic_mem_lem_46 T
    rw [combinatorics_graph_eq_lem_6112 T (convex_measure_iff_lem_102.1 h_exp_le_hyp_114).1 h, combinatorics_graph_eq_lem_6112 T (convex_measure_iff_lem_102.1 hE).1 h,
      combinatorics_graph_eq_lem_6112 T (convex_measure_iff_lem_102.1 hE).2.1 h, convex_measure_eq_lem_5384 h h_exp_le_hyp_114 (m _ _) (m _ _) (m _ _) (m _ _),
      convex_measure_eq_lem_5384 h hE (m _ _) (m _ _) (m _ _) (m _ _), s E E' hE, s' E E' hE]
  · exact ((zmod_prop_lem_50 (T l) i χ j.2 n.zero_le (by omega)).smul t).congr (single l j t) fun E _ => by
      rw [sum_eq_zero_lem_160, (T l).convex_measure_eq_zero_lem_32, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  · exact ((zmod_prop_lem_50 (T l) i χ j.2 j'.2 (by omega)).smul t).congr (single l j t) (single l j' t)

theorem combinatorics_graph_eq_lem_2834 (a : Λ × Fin n → ℝ≥0) : Le (coreArithmeticDef_2094 T a) (coreArithmeticDef_2094 T a) := by
  simpa [zmod_iff_lem_88] using zmod_prop_lem_68 T h 0 1 (A := a) fun _ _ => le_rfl

private def zmodDef_146 (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 := fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

private theorem combinatorics_graph_eq_of_zmod_lem_28 (ϱ : ℝ≥0) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    coreArithmeticDef_2094 T (zmodDef_146 Λ n ϱ) E = ϱ • core_arithmetic_prop_lem_1546 Finset.univ fun l => (T l).G n E := by
  have flat := core_arithmetic_eq_lem_1108 T hE h
  rw [coreArithmeticDef_2094, flat.core_arithmetic_eq_lem_576 fun q => flat.smul _ _ (core_arithmetic_prop_of_zmod_lem_86 T E q.1 q.2.2), convex_measure_eq_lem_336]
  refine convex_measure_eq_lem_5068 fun l _ => ?_
  cases n with
  | zero => rw [(T l).convex_measure_eq_zero_lem_32, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, Finset.univ_eq_empty, convex_measure_eq_zero_lem_830]
  | succ m =>
    rw [flat.convex_measure_eq_lem_1656 (Finset.mem_univ (Fin.last m)) (flat.smul _ _ (core_arithmetic_prop_of_zmod_lem_86 T E l (Fin.last m).2))
      fun j _ e => by rw [zmodDef_146, ite_eq_right fun e' => e (Fin.ext (by simpa using e')), CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]]
    simp [zmodDef_146]

theorem combinatorics_graph_eq_of_sum_lem_34 (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (coreArithmeticDef_2094 T a) fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E := fun E E' hE => by
  have h₂ := (convex_measure_iff_lem_102.1 hE).2.1
  have top : coreArithmeticDef_2094 T a (fun ω => E ω + E' ω) ⊞₂ coreArithmeticDef_2094 T (zmodDef_146 Λ n ϱ) E' =
      coreArithmeticDef_2094 T a E ⊞₂ coreArithmeticDef_2094 T (zmodDef_146 Λ n ϱ) E' := by
    refine zmod_iff_lem_88.1 ?_ E E' hE
    simpa using zmod_prop_lem_68 T h 0 1 (A := a) (B := zmodDef_146 Λ n ϱ) fun l m => by
      rcases le_or_gt n m with hm | hm
      · exact (combinatorics_graph_eq_zero_lem_214 fun j hj => absurd (j.2.trans_le (hm.trans hj)) (lt_irrefl _)).trans_le zero_le
      · have last := combinatorics_graph_le_lem_932 (zmodDef_146 Λ n ϱ) l (j := ⟨n - 1, Nat.sub_one_lt hm.ne_zero⟩) (Nat.le_sub_one_of_lt hm)
        rw [zmodDef_146, ite_eq_left (Nat.sub_one_add_one hm.ne_zero)] at last
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((ha l).trans last)
        split_ifs <;> simp
  have assoc : ∀ L, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L E') → coreArithmeticDef_2094 T a L ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E' =
      (coreArithmeticDef_2094 T a L ⊞₂ coreArithmeticDef_2094 T (zmodDef_146 Λ n ϱ) E') ⊞₂ ϱ • sumDef_450 D n η Λ E' := fun L hL => by
    obtain ⟨h₁, -, ind⟩ := convex_measure_iff_lem_102.1 hL
    have mem := core_arithmetic_eq_lem_20042 h₁ h (core_arithmetic_mem_lem_46 T L a)
    rw [← core_arithmetic_eq_lem_20100 T h₂ h, convex_measure_eq_lem_5054, ← combinatorics_graph_eq_of_zmod_lem_28 T h ϱ h₂]
    exact (convex_measure_eq_lem_3186 ind mem.1 mem.2 (core_arithmetic_eq_lem_20042 h₂ h (core_arithmetic_mem_lem_46 T E' _)).2
      ((closed_abs_eq_lem_2 E').1.smul ϱ _ (zmod_eq_lem_544 h₂))).2
  beta_reduce
  rw [assoc E hE, assoc _ (by simpa using combinatorics_graph_eq_of_zmod_lem_14 hE 1), top]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
