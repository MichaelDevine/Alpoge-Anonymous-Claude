module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

private lemma core_arithmetic_le_lem_2020 {d : ℕ} (x : Fin d → ℤ) : 0 ≤ coreArithmeticDef_812 x := by
  unfold coreArithmeticDef_812 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma core_arithmetic_eq_lem_15718 {d : ℕ} (p q : Fin d → ℤ) :
    coreArithmeticDef_812 (p + q) + coreArithmeticDef_812 (p - q) = 2 * coreArithmeticDef_812 p + 2 * coreArithmeticDef_812 q := by
  simp only [coreArithmeticDef_812, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm q p]
  ring

private lemma core_arithmetic_le_lem_1060 {n : ℕ} {p q : Fin 4 → ℤ} (hp : p ∈ coreArithmeticDef_496 4 n)
    (hq : q ∈ coreArithmeticDef_496 4 n) :
    coreArithmeticDef_812 (p + q) ≤ ((4 * n : ℕ) : ℤ) ∧ coreArithmeticDef_812 (p - q) ≤ ((4 * n : ℕ) : ℤ) := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have h := core_arithmetic_eq_lem_15718 p q
  have h1 := core_arithmetic_le_lem_2020 (p + q)
  have h2 := core_arithmetic_le_lem_2020 (p - q)
  push_cast
  constructor <;> linarith

private lemma core_arithmetic_finite_lem (z : Fin 4 → ℤ) (S : Set (Fin 4 → ℤ)) (hS : ∀ y ∈ S, y ⬝ᵥ (z - y) = 0) :
    S.Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-coreArithmeticDef_812 z) (coreArithmeticDef_812 z)).finite_toSet.subset ?_
  intro y hy
  have h0 := hS y hy
  have hzy := core_arithmetic_le_lem_2020 (z - y)
  have hle : coreArithmeticDef_812 y ≤ coreArithmeticDef_812 z := by
    simp only [coreArithmeticDef_812, sub_dotProduct, dotProduct_sub, dotProduct_comm z y] at hzy h0 ⊢
    linarith
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_Icc, Set.mem_Icc]
  intro i
  have hi : y i * y i ≤ coreArithmeticDef_812 y := by
    unfold coreArithmeticDef_812 dotProduct
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  constructor <;> nlinarith

private lemma ncard_le_lem_106 {α : Type*} {C : ℝ → ℝ} (hP : IsNcardAbsNeZeroPred C) {ε : ℝ} (hε : 0 < ε)
    {B : ℕ} {e z : Fin 4 → ℤ} (hB : 1 ≤ B) (he : coreArithmeticDef_150 e = 1) (heB : coreArithmeticDef_812 e ≤ B) (h_step_hyp_35344 : coreArithmeticDef_812 z ≤ B)
    {A : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (mvpoly_poly_coeff_eq_lem_106 : ∀ u ∈ A, f u ≠ 0 ∧ z - f u ≠ 0 ∧ e ⬝ᵥ f u = 0 ∧ e ⬝ᵥ (z - f u) = 0 ∧ f u ⬝ᵥ (z - f u) = 0 ∧
      coreArithmeticDef_812 (coreArithmeticDef_130 (f u)) ≤ coreArithmeticDef_812 e ∧ coreArithmeticDef_812 (coreArithmeticDef_130 (z - f u)) ≤ coreArithmeticDef_812 e) :
    (A.ncard : ℝ) ≤ C ε * (B : ℝ) ^ ε := by
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn f mvpoly_poly_coeff_eq_lem_106 hf ?_)) (hP ε hε B e z hB he heB h_step_hyp_35344)
  exact core_arithmetic_finite_lem z _ fun y hy => hy.2.2.2.2.1

private lemma core_arithmetic_le_lem_250 {C : ℝ → ℝ} (hP : IsNcardAbsNeZeroPred C) (hL : CoreArithmeticNs3362) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → ℤ} (hp : p ∈ coreArithmeticDef_496 4 n) :
    0 ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
  have hp' : coreArithmeticDef_812 p = n := (Finset.mem_filter.mp hp).2
  have coeff_ne_zero_of_val_lem : p ≠ 0 := by
    rintro rfl
    simp [coreArithmeticDef_812] at hp'
    omega
  have h1 := (hL 4 p p).2.2.1 coeff_ne_zero_of_val_lem
  have h2 := (hL 4 p p).2.2.2.2.2.2
  refine le_trans (Nat.cast_nonneg _) (hP ε hε (4 * n) (coreArithmeticDef_130 p) 0 (by omega) h1.2 ?_ ?_)
  · push_cast; linarith
  · simp [coreArithmeticDef_812]

private lemma ncard_ne_zero_lem {α : Type*} {A : Set α} (h : ∀ u ∈ A, False) : A.ncard = 0 := by
  rw [Set.eq_empty_of_forall_notMem h]
  exact Set.ncard_empty α

private lemma core_arithmetic_eq_zero_lem_620 (hL : CoreArithmeticNs3362) {x y : Fin 4 → ℤ} (hx : x ≠ 0) (h : x ⬝ᵥ y = 0) :
    coreArithmeticDef_130 x ⬝ᵥ y = 0 :=
  ((hL 4 x y).2.2.2.2.2.1.mp h).resolve_right hx

private lemma core_arithmetic_eq_lem_23286 {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p + q - (p + r) = p - s := by
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  linarith

private lemma core_arithmetic_eq_lem_334 {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p - q = s - r := by
  funext i
  have := congrFun h i
  simp only [Pi.sub_apply] at this ⊢
  simp only [Pi.add_apply] at this
  linarith

private lemma core_arithmetic_eq_lem_24672 (p r s : Fin 4 → ℤ) : r + s - (p + r) = -(p - s) := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

theorem core_arithmetic_eq_lem_8460 (hS : CoreArithmeticNs110) (hO : IsCoreArithmeticEqZeroPred) (hL : CoreArithmeticNs3362) (hQ : IsCoreArithmeticLePred70) : IsCoreArithmeticLePred322 := by
  intro C hP ε hε n a hn
  have hK : C ε * 4 ^ ε * (n : ℝ) ^ ε = C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    ring
  have hB : 1 ≤ 4 * n := by omega
  rw [hK]
  refine le_trans (le_of_eq (hQ 4 n (fun p q r s => p + r = q + s ∧ IsCoreArithmeticNeZeroPred10 (p - q) (p + r) (p - s))
    (fun _ _ _ _ => True) a).2.2) ?_
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    by_cases hpq : p - q = 0
    · rw [ncard_ne_zero_lem fun u hu => hu.2.2.2.1 hpq, Nat.cast_zero]
      exact core_arithmetic_le_lem_250 hP hL hε hn hp
    have he := (hL 4 (p - q) 0).2.2.1 hpq
    have heB := le_trans (hL 4 (p - q) 0).2.2.2.2.2.2 (core_arithmetic_le_lem_1060 hp hq).2
    refine ncard_le_lem_106 hP hε hB he.2 heB (core_arithmetic_le_lem_1060 hp hq).1 (fun matrixLinearDef_666 => p + matrixLinearDef_666.1) ?_ ?_
    · rintro ⟨r, s⟩ h1 ⟨r', s'⟩ h2 heq
      have hr : r = r' := add_left_cancel heq
      subst hr
      have hs : s = s' := add_left_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hs]
    · rintro ⟨r, s⟩ ⟨hr, hs, hsum, -, hy, hw, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      rw [core_arithmetic_eq_lem_23286 hsum]
      refine ⟨hy, hw, core_arithmetic_eq_zero_lem_620 hL hpq (by rw [dotProduct_comm]; exact o.1),
        core_arithmetic_eq_zero_lem_620 hL hpq o.2.2, o.2.1, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩
  · intro r hr s hs
    by_cases hsr : s - r = 0
    · rw [ncard_ne_zero_lem fun u hu => hu.2.2.2.1 (by rw [core_arithmetic_eq_lem_334 hu.2.2.1]; exact hsr),
        Nat.cast_zero]
      exact core_arithmetic_le_lem_250 hP hL hε hn hr
    have he := (hL 4 (s - r) 0).2.2.1 hsr
    have heB := le_trans (hL 4 (s - r) 0).2.2.2.2.2.2 (core_arithmetic_le_lem_1060 hs hr).2
    refine ncard_le_lem_106 hP hε hB he.2 heB (core_arithmetic_le_lem_1060 hr hs).1 (fun polynomialRingsDef_1072 => polynomialRingsDef_1072.1 + r) ?_ ?_
    · rintro ⟨p, q⟩ h1 ⟨p', q'⟩ h2 heq
      have hp : p = p' := add_right_cancel heq
      subst hp
      have hq : q = q' := add_right_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hq]
    · rintro ⟨p, q⟩ ⟨hp, hq, hsum, -, hy, hw, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      have hd := core_arithmetic_eq_lem_334 hsum
      rw [hd] at o val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170
      rw [core_arithmetic_eq_lem_24672, dotProduct_neg, dotProduct_neg, (hL 4 (p - s) 0).2.2.2.2.1]
      refine ⟨hy, neg_ne_zero.mpr hw, core_arithmetic_eq_zero_lem_620 hL hsr (by rw [dotProduct_comm]; exact o.1),
        by rw [core_arithmetic_eq_zero_lem_620 hL hsr o.2.2, neg_zero], by rw [o.2.1, neg_zero], val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110
