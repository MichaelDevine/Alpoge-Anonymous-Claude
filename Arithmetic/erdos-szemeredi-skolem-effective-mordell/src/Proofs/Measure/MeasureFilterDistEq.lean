module

public import Proofs.Measure.MeasureFilterContinuousEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_10020
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' x y z : X}
theorem dist_eq_lem_16 (h : n ⊞₂ n' = 0) : aux_sym_2804 n' = aux_sym_2804 n ∧ aux_sym_6129 n n' = -aux_sym_2804 n ^ 2 ∧ dist n n' = 2 * aux_sym_2804 n := by
  have h₁ : aux_sym_2804 n' = aux_sym_2804 n := by rw [← dist_eq_lem_127 n n', h, aux_sym_2804]
  have h₂ : aux_sym_6129 n n' = -aux_sym_2804 n ^ 2 := by
    have := aux_eq_lem_15214 n n'
    rw [h, h₁, aux_eq_zero_lem_2150] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (aux_sym_6881 n)) two_ne_zero, dist_lem, h₁, h₂]
  ring
theorem aux_eq_zero_lem_249 (h : aux_sym_2804 n' = aux_sym_2804 n) (h' : aux_sym_6129 n n' ≤ -aux_sym_2804 n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : aux_sym_2804 (n ⊞₂ n') ^ 2 ≤ 0 := by rw [aux_eq_lem_15214, h]; linarith
  exact aux_iff_lem_479.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem aux_lem_20007 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← aux_sym_7451, h, eq_zero_of_nnreal_lem]
theorem aux_le_lem_7342 (h : n ⊞₂ n' = 0) (z : X) : aux_sym_6129 z n + aux_sym_6129 z n' ≤ 0 := by simpa [h] using aux_lem_27896 z n n'
theorem aux_sym_5591.symm (h : aux_sym_5591 n n' z) : aux_sym_5591 n' n z := (add_comm _ _).trans h
theorem aux_lem_28813 (n n' : X) : aux_sym_5591 n n' 0 := by simp [aux_sym_5591]
theorem aux_lem_7677 (h : n ⊞₂ n' = 0) : aux_sym_5591 n n' n := by simp [aux_sym_5591, aux_sym_2604, (dist_eq_lem_16 h).2.1]
theorem aux_sym_5591.smul (hz : aux_sym_5591 n n' z) (a : ℝ≥0) : aux_sym_5591 n n' (a • z) := by
  rw [aux_sym_5591, aux_sym_1725, aux_sym_1725, ← mul_add, hz, mul_zero]
theorem aux_sym_5591.aux_lem_238 (hz : aux_sym_5591 n n' z) (a : ℝ≥0) : aux_sym_5591 (a • n) (a • n') z := by
  rw [aux_sym_5591, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add, hz, mul_zero]
theorem aux_sym_5591.box (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) : aux_sym_5591 n n' (x ⊞₂ y) := by
  have h₁ := aux_lem_27896 n x y
  have h₂ := aux_lem_27896 n' x y
  rw [aux_sym_876 n, aux_sym_876 n, aux_sym_876 n] at h₁
  rw [aux_sym_876 n', aux_sym_876 n', aux_sym_876 n'] at h₂
  exact le_antisymm (aux_le_lem_7342 h _) (by linarith [hx.ge, hy.ge])
theorem aux_lem_2706 (n n' : X) : IsClosed {z | aux_sym_5591 n n' z} :=
  isClosed_eq ((continuous_lem_125.comp (.prodMk_left n)).add (continuous_lem_125.comp (.prodMk_left n'))) continuous_const
theorem aux_lem_3139 (h : n ⊞₂ n' = 0) : AuxNs355.AuxNs2133 {z | aux_sym_5591 n n' z} :=
  ⟨aux_lem_2706 n n', of_nnreal_lem_23 (fun a _ hx => aux_sym_5591.smul hx a) fun _ hx _ hy => aux_sym_5591.box h hx hy, 0, aux_lem_28813 n n'⟩
theorem aux_sym_5591.aux_eq_lem_12972 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) :
    aux_sym_6129 n (x ⊞₂ y) = aux_sym_6129 n x + aux_sym_6129 n y := by
  have h₁ := aux_lem_27896 n' x y
  have h₂ := aux_le_lem_7342 h (x ⊞₂ y)
  rw [aux_sym_876 n', aux_sym_876 n', aux_sym_876 n'] at h₁
  refine le_antisymm ?_ (aux_lem_27896 n x y)
  rw [aux_sym_876 n, aux_sym_876 n, aux_sym_876 n]
  linarith [hx.ge, hy.ge]
theorem aux_sym_5591.aux_lem_114 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := dist_eq_lem_16 h
  have h₁ : aux_sym_2804 (x ⊞₂ n ⊞₂ n') ^ 2 = aux_sym_2804 x ^ 2 := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214, aux_sym_876 _ n', aux_sym_5591.aux_eq_lem_12972 ((aux_sym_7494 n' n).trans h) hx.symm (aux_lem_7677 h).symm,
      aux_sym_876 n', aux_sym_876 n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := aux_lem_27896 x (x ⊞₂ n) n'
  have h₃ := aux_lem_27896 x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [aux_sym_2604] at h₃
    rw [dist_lem, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
theorem aux_sym_5591.aux_lem_27896 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hz : aux_sym_5591 n n' z) :
    aux_sym_6129 z (x ⊞₂ n) = aux_sym_6129 z x + aux_sym_6129 z n := by
  have h₁ := aux_sym_10020.aux_lem_27896 z (x ⊞₂ n) n'
  rw [hx.aux_lem_114 h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (aux_sym_10020.aux_lem_27896 z x n)
theorem aux_sym_5591.dist_lem_19 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have h₁ := aux_sym_10020.dist_lem_19 x n y n
  have h₂ := aux_sym_10020.dist_lem_19 (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.aux_lem_114 h, hy.aux_lem_114 h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
theorem aux_sym_5591.aux_lem_58 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : aux_sym_2804 (x ⊞₂ y ⊞₂ n) ^ 2 = aux_sym_2804 (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_15214, aux_sym_876 _ n, hx.aux_eq_lem_12972 h hy, hy.aux_lem_27896 h hx,
      aux_sym_876 n, aux_sym_876 n]
    ring
  refine aux_eq_lem_16131 (le_of_sq_le_sq hn.le (aux_sym_6881 _)) ?_
  have h₁ := aux_sym_10020.aux_lem_27896 (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, aux_sym_6129 z x + aux_sym_6129 z y + aux_sym_6129 z n ≤ aux_sym_6129 (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [aux_sym_876 _ z]
    linarith [aux_sym_10020.aux_lem_27896 z (x ⊞₂ y) n, aux_sym_10020.aux_lem_27896 z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [aux_sym_2604] at hx' hy' hn'
  rw [aux_sym_876 y x] at hy'
  rw [aux_sym_876 n x, aux_sym_876 n y] at hn'
  rw [aux_eq_lem_15214, aux_eq_lem_15214, hy.aux_lem_27896 h hx]
  linarith
theorem aux_sym_5591.eq_of_nnreal_lem_505 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (aux_lem_7677 h).smul a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.aux_lem_238 b).aux_lem_58 (aux_lem_20007 h b) (ha.aux_lem_238 b), aux_sym_2792]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).aux_lem_238 b).aux_lem_114 (aux_lem_20007 h b)]⟩
theorem aux_lem_24100 {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : aux_sym_5591 n n' m) (h₂ : aux_sym_5591 n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, aux_sym_5591 n n' z → aux_sym_5591 m m' z → aux_sym_5591 (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (aux_sym_7494 n' n).trans h
  obtain ⟨hn, hi, -⟩ := dist_eq_lem_16 h
  obtain ⟨hn', hi', -⟩ := dist_eq_lem_16 hm
  have h₃ : aux_sym_6129 m n + aux_sym_6129 m' n = 0 := by
    rw [aux_sym_876 m, aux_sym_876 m', ← h₁.aux_eq_lem_12972 h h₂, hm, aux_eq_zero_lem_235]
  have e₁ : aux_sym_6129 m n + aux_sym_6129 m n' = 0 := h₁
  have e₂ : aux_sym_6129 m' n + aux_sym_6129 m' n' = 0 := h₂
  have hsq : aux_sym_2804 (m' ⊞₂ n') ^ 2 = aux_sym_2804 (m ⊞₂ n) ^ 2 := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214, hn, hn']
    linarith
  refine ⟨aux_eq_zero_lem_249 ((pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.aux_lem_27896 h' (h₁.box h (aux_lem_7677 h)).symm, aux_sym_876 _ m', aux_sym_876 _ n', h₁.aux_lem_27896 h h₂,
      h₁.symm.aux_eq_lem_12972 h' (aux_lem_7677 h).symm, aux_eq_lem_15214, aux_sym_876 m' m, aux_sym_876 n' m, aux_sym_876 n' n, hi, hi']
    linarith
  · rw [aux_sym_5591, h₁.aux_lem_27896 h hz, h₂.symm.aux_lem_27896 h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end aux_sym_10020

end aux_sym_4249
