import Proofs.PolynomialRings.TowerConstantsMvpolyPolyAbs

section

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.CoreArithmeticNs3706
open CountingFields _root_.AbcStatement

theorem abs_le_lem_50 (h x : ℕ) : tower h x + 1 ≤ tower h (x + 1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ tower h x + 1 ≤ 2 ^ tower h (x + 1)
    have h₁ : 1 ≤ 2 ^ tower h x := Nat.one_le_two_pow
    have h₂ : 2 ^ (tower h x + 1) ≤ 2 ^ tower h (x + 1) := Nat.pow_le_pow_right two_pos ih
    rw [pow_succ] at h₂
    omega

theorem core_arithmetic_le_lem_5722 {h x y : ℕ} (hxy : x ≤ y) : tower h x ≤ tower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem core_arithmetic_le_lem_5170 (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

theorem core_arithmetic_exists_lem_878 (h x : ℕ) : tower (h + 2) x ^ 2 ≤ tower (h + 2) (x + 1) := by
  show (2 ^ tower (h + 1) x) ^ 2 ≤ 2 ^ tower (h + 1) (x + 1)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  show 2 ^ tower h x * 2 ≤ 2 ^ tower h (x + 1)
  rw [← pow_succ]
  exact Nat.pow_le_pow_right two_pos (abs_le_lem_50 h x)

theorem core_arithmetic_le_lem_2078 (g : ℕ) : coreArithmeticDef_922 (fun g => tower 6 (7 * (g + 4) ^ 4)) g ≤
    tower 6 ((g + 2) ^ 27) := by
  show tower 6 (7 * ((g + 1) ^ 3 + 4) ^ 4) ≤ tower 6 ((g + 2) ^ 27)
  refine core_arithmetic_le_lem_5722 ?_
  have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
  have h₁ : (g + 1) ^ 3 + 4 ≤ (g + 2) ^ 3 := by ring_nf; omega
  have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
  have h₃ : (g + 2) ^ 15 ≤ (g + 2) ^ 24 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 7 * ((g + 1) ^ 3 + 4) ^ 4 ≤ (g + 2) ^ 3 * ((g + 2) ^ 3) ^ 4 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₁ 4)
    _ = (g + 2) ^ 15 := by ring
    _ ≤ (g + 2) ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem core_arithmetic_le_lem_3160 (g : ℕ) :
    torsionBound (coreArithmeticDef_922 fun g => tower 6 (7 * (g + 4) ^ 4)) g ≤ tower 6 ((g + 2) ^ 27) := by
  show (g + 1) ^ (g + 3) * tower 6 (7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4) ≤ tower 6 ((g + 2) ^ 27)
  have hb : (g ^ 2 + 1) ^ 3 + 4 ≤ (g + 2) ^ 6 := by
    have h₁ : (g ^ 2 + 1) ^ 3 + 4 ≤ (g ^ 2 + 4) ^ 3 := by ring_nf; omega
    have h₂ : g ^ 2 + 4 ≤ (g + 2) ^ 2 := by ring_nf; omega
    calc (g ^ 2 + 1) ^ 3 + 4 ≤ ((g + 2) ^ 2) ^ 3 := h₁.trans (Nat.pow_le_pow_left h₂ 3)
      _ = (g + 2) ^ 6 := by ring
  have hx : 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ (g + 2) ^ 27 := by
    have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
    have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
    have h₃ : 1 ≤ (g + 2) ^ 24 := Nat.one_le_pow _ _ (by omega)
    calc 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ 7 * ((g + 2) ^ 6) ^ 4 + (g + 2) ^ 24 :=
          Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hb 4)) h₃
      _ = 8 * (g + 2) ^ 24 := by ring
      _ ≤ (g + 2) ^ 3 * (g + 2) ^ 24 := Nat.mul_le_mul_right _ h₂
      _ = (g + 2) ^ 27 := by ring
  have ha : (g + 1) * (g + 3) ≤ 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := by
    have h₁ : g ^ 2 + 1 ≤ (g ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h₂ : (g ^ 2 + 1) ^ 3 + 4 ≤ ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
    nlinarith
  generalize 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 = x at hx ha
  have hp : (g + 1) ^ (g + 3) ≤ tower 6 x := by
    have h₁ : (g + 1) ^ (g + 3) ≤ 2 ^ ((g + 1) * (g + 3)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    have h₂ : 2 ^ ((g + 1) * (g + 3)) ≤ 2 ^ tower 5 x :=
      Nat.pow_le_pow_right two_pos (ha.trans (core_arithmetic_le_lem_5170 5 x))
    exact h₁.trans h₂
  calc (g + 1) ^ (g + 3) * tower 6 x ≤ tower 6 x * tower 6 x := Nat.mul_le_mul_right _ hp
    _ = tower (4 + 2) x ^ 2 := (sq _).symm
    _ ≤ tower (4 + 2) (x + 1) := core_arithmetic_exists_lem_878 4 x
    _ ≤ tower 6 ((g + 2) ^ 27) := core_arithmetic_le_lem_5722 hx

theorem core_arithmetic_prop_lem_902 {G G' : ℕ → ℕ} (hf : ∀ g, coreArithmeticDef_922 G g ≤ G' g)
    (ht : ∀ g, torsionBound (coreArithmeticDef_922 G) g ≤ G' g) (core : IsDiscrFinrankPrimeLePred G) :
        CountingFieldsBounds.AllCountsWith G' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := CountingFieldsBounds.WittSubspaceNs38.core_arithmetic_eq_lem_2052 core
  exact ⟨fun g d hd m hm => CountingFieldsBounds.WittSubspaceNs38.core_arithmetic_prop_lem_1748 (h₁ g d hd m hm) subset_rfl
    (CountingFieldsBounds.combinatorics_graph_le_lem_98 (hf g) (Nat.cast_nonneg m) _), fun g d hd D hD =>
    CountingFieldsBounds.WittSubspaceNs38.core_arithmetic_prop_lem_1748 (h₂ g d hd D hD) subset_rfl (CountingFieldsBounds.combinatorics_graph_le_lem_98 (hf g)
        (Nat.cast_nonneg D) _), fun g d hd X
    hX => CountingFieldsBounds.WittSubspaceNs38.core_arithmetic_prop_lem_1748 (h₃ g d hd X hX) subset_rfl
        (CountingFieldsBounds.combinatorics_graph_le_lem_98 (hf g) (zero_le_one.trans hX) _),
        fun g d a hd ha X hX => CountingFieldsBounds.WittSubspaceNs38.core_arithmetic_prop_lem_1748 (h₄ g d a hd ha X hX) subset_rfl
            (CountingFieldsBounds.combinatorics_graph_le_lem_98 (hf g) (zero_le_one.trans hX) _),
    fun g l hl hg K _ _ hK => (h₅ g l hl hg K hK).trans
        (CountingFieldsBounds.combinatorics_graph_le_lem_98 (ht g) (abs_nonneg _) _)⟩

end ExplicitBounds.CountingFieldsBounds.TowerConstants.CoreArithmeticNs3706

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem core_arithmetic_eq_lem_4372 : CoreArithmeticNs3706 :=
  CoreArithmeticNs3706.core_arithmetic_prop_lem_902 CoreArithmeticNs3706.core_arithmetic_le_lem_2078
      CoreArithmeticNs3706.core_arithmetic_le_lem_3160

end ExplicitBounds.CountingFieldsBounds.TowerConstants
