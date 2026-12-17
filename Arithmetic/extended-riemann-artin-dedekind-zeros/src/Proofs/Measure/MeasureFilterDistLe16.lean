module

public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_10020
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' x y z : X}

private theorem aux_le_lem_10077 (z x y : X) : aux_sym_6129 x z + aux_sym_6129 y z ≤ aux_sym_6129 (x ⊞₂ y) z := by
  simpa only [aux_sym_876 _ z] using aux_sym_10020.aux_lem_27896 z x y

private theorem aux_eq_lem_9792 {x y : X} (h : aux_sym_2804 x ^ 2 = aux_sym_2804 y ^ 2) : aux_sym_2804 x = aux_sym_2804 y :=
  (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 h

theorem dist_eq_lem_16 (h : n ⊞₂ n' = 0) :
    aux_sym_2804 n' = aux_sym_2804 n ∧ aux_sym_6129 n n' = -aux_sym_2804 n ^ 2 ∧ dist n n' = 2 * aux_sym_2804 n := by
  have h1 : aux_sym_2804 n' = aux_sym_2804 n := by rw [← dist_eq_lem_127 n n', h]; rfl
  have h2 : aux_sym_6129 n n' = -aux_sym_2804 n ^ 2 := by
    have e := aux_eq_lem_15214 n n'
    norm_num [h, h1] at e; linarith
  refine ⟨h1, h2, (pow_left_inj₀ dist_nonneg (by linarith [aux_sym_6881 n]) two_ne_zero).1 ?_⟩
  rw [dist_lem, h1, h2]; ring

theorem aux_eq_zero_lem_249 (h : aux_sym_2804 n' = aux_sym_2804 n) (h' : aux_sym_6129 n n' ≤ -aux_sym_2804 n ^ 2) : n ⊞₂ n' = 0 := by
  refine (aux_eq_lem_16131 (w := 0) (by simp [aux_sym_6881]) ?_).symm
  rw [aux_eq_zero_lem_1076, aux_eq_zero_lem_1076, aux_eq_lem_15214, h]; linarith

theorem aux_lem_20007 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by
  rw [← aux_sym_7451, h, eq_zero_of_nnreal_lem]

theorem aux_le_lem_7342 (h : n ⊞₂ n' = 0) (z : X) : aux_sym_6129 z n + aux_sym_6129 z n' ≤ 0 := by
  simpa [h] using aux_sym_10020.aux_lem_27896 z n n'

theorem aux_sym_5591.symm (h : aux_sym_5591 n n' z) : aux_sym_5591 n' n z := (add_comm _ _).trans h

theorem aux_lem_28813 (n n' : X) : aux_sym_5591 n n' 0 := by simp [aux_sym_5591]

theorem aux_lem_7677 (h : n ⊞₂ n' = 0) : aux_sym_5591 n n' n := by
  simp [aux_sym_5591, aux_sym_2604, (dist_eq_lem_16 h).2.1]

theorem aux_sym_5591.smul (hz : aux_sym_5591 n n' z) (a : ℝ≥0) : aux_sym_5591 n n' (a • z) := by
  simp_all [aux_sym_5591, aux_sym_1725, ← mul_add]

theorem aux_sym_5591.aux_lem_238 (hz : aux_sym_5591 n n' z) (a : ℝ≥0) : aux_sym_5591 (a • n) (a • n') z := by
  simp_all [aux_sym_5591, eq_of_nnreal_lem_359, ← mul_add]

theorem aux_sym_5591.box (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) : aux_sym_5591 n n' (x ⊞₂ y) := by
  unfold aux_sym_5591 at *
  linarith [aux_le_lem_10077 n x y, aux_le_lem_10077 n' x y, aux_le_lem_7342 h (x ⊞₂ y)]

theorem aux_lem_2706 (n n' : X) : IsClosed {z | aux_sym_5591 n n' z} :=
  isClosed_eq ((continuous_lem_125.comp (.prodMk_left n)).add (continuous_lem_125.comp (.prodMk_left n')))
    continuous_const

theorem aux_lem_3139 (h : n ⊞₂ n' = 0) : AuxNs355.AuxNs2133 {z | aux_sym_5591 n n' z} :=
  ⟨aux_lem_2706 n n',
    of_nnreal_lem_23 (fun a _ hz => aux_sym_5591.smul hz a) (fun _ hx _ hy => aux_sym_5591.box h hx hy),
    ⟨0, aux_lem_28813 n n'⟩⟩

theorem aux_sym_5591.aux_eq_lem_12972 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) :
    aux_sym_6129 n (x ⊞₂ y) = aux_sym_6129 n x + aux_sym_6129 n y := by
  have h_step_34137 := hx.box h hy
  unfold aux_sym_5591 at *
  rw [aux_sym_876 n (x ⊞₂ y), aux_sym_876 n x, aux_sym_876 n y]
  linarith [aux_le_lem_10077 n x y, aux_le_lem_10077 n' x y]

theorem aux_sym_5591.aux_lem_114 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  have h' : n' ⊞₂ n = 0 := aux_sym_7494 n n' ▸ h
  obtain ⟨h_step_14260, hnn, -⟩ := dist_eq_lem_16 h
  have e := aux_sym_5591.aux_eq_lem_12972 h' hx.symm (aux_lem_7677 h).symm
  unfold aux_sym_5591 at hx
  have sq : aux_sym_2804 (x ⊞₂ n ⊞₂ n') ^ 2 = aux_sym_2804 x ^ 2 := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214, h_step_14260]; linarith [aux_sym_876 (x ⊞₂ n) n', aux_sym_876 n' x, aux_sym_876 n' n]
  refine (aux_eq_lem_16131 (aux_eq_lem_9792 sq).ge ?_).symm
  rw [sq]; linarith [aux_sym_10020.aux_lem_27896 x x n, aux_sym_2604 x]

theorem aux_sym_5591.aux_lem_27896 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hz : aux_sym_5591 n n' z) :
    aux_sym_6129 z (x ⊞₂ n) = aux_sym_6129 z x + aux_sym_6129 z n := by
  have c := aux_sym_10020.aux_lem_27896 z (x ⊞₂ n) n'
  rw [hx.aux_lem_114 h] at c
  unfold aux_sym_5591 at hz
  linarith [aux_sym_10020.aux_lem_27896 z x n]

theorem aux_sym_5591.dist_lem_19 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  refine le_antisymm (by simpa using aux_sym_10020.dist_lem_19 x n y n) ?_
  simpa [hx.aux_lem_114 h, hy.aux_lem_114 h] using aux_sym_10020.dist_lem_19 (x ⊞₂ n) n' (y ⊞₂ n) n'

theorem aux_sym_5591.aux_lem_58 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) :
    x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have e1 := aux_sym_5591.aux_eq_lem_12972 h hx hy
  have e2 := aux_sym_5591.aux_lem_27896 h hy hx
  have := aux_eq_lem_15214 (x ⊞₂ y) n
  have := aux_eq_lem_15214 x y
  have := aux_sym_876 (x ⊞₂ y) n
  have := aux_sym_876 n x
  have := aux_sym_876 n y
  have sq : aux_sym_2804 (x ⊞₂ y ⊞₂ n) ^ 2 = aux_sym_2804 (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    linarith [aux_eq_lem_15214 x (y ⊞₂ n), aux_eq_lem_15214 y n]
  refine aux_eq_lem_16131 (aux_eq_lem_9792 sq).le ?_
  rw [← sq]
  linarith [aux_sym_876 (x ⊞₂ y ⊞₂ n) x, aux_sym_10020.aux_lem_27896 x (x ⊞₂ y) n, aux_sym_10020.aux_lem_27896 x x y, aux_sym_2604 x,
    aux_sym_876 (x ⊞₂ y ⊞₂ n) (y ⊞₂ n), aux_sym_10020.aux_lem_27896 (y ⊞₂ n) (x ⊞₂ y) n, aux_sym_10020.aux_lem_27896 (y ⊞₂ n) x y,
    aux_sym_876 (y ⊞₂ n) x, aux_sym_876 (y ⊞₂ n) y, aux_sym_10020.aux_lem_27896 y y n, aux_sym_2604 y,
    aux_sym_876 (y ⊞₂ n) n, aux_sym_10020.aux_lem_27896 n y n, aux_sym_2604 n]

theorem aux_sym_5591.eq_of_nnreal_lem_505 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have hb := aux_lem_20007 h b
  have hxb : aux_sym_5591 (b • n) (b • n') x := hx.aux_lem_238 b
  have hab : aux_sym_5591 (b • n) (b • n') (a • n) := ((aux_lem_7677 h).smul a).aux_lem_238 b
  have first : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [hxb.aux_lem_58 hb hab, aux_sym_2792]
  exact ⟨first, first ▸ (hxb.box hb hab).aux_lem_114 hb⟩

theorem aux_lem_24100 {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : aux_sym_5591 n n' m)
    (h₂ : aux_sym_5591 n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, aux_sym_5591 n n' z → aux_sym_5591 m m' z → aux_sym_5591 (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := aux_sym_7494 n n' ▸ h
  have hn := aux_lem_7677 h
  obtain ⟨nn, aux_sym_3235, -⟩ := dist_eq_lem_16 h
  obtain ⟨mm, h_step_47547, -⟩ := dist_eq_lem_16 hm
  have k : aux_sym_6129 n m + aux_sym_6129 n m' = 0 := by rw [← aux_sym_5591.aux_eq_lem_12972 h h₁ h₂, hm, aux_eq_zero_lem_235]
  have e₁ : aux_sym_6129 m n + aux_sym_6129 m n' = 0 := h₁
  have e₂ : aux_sym_6129 m' n + aux_sym_6129 m' n' = 0 := h₂
  have sq : aux_sym_2804 (m' ⊞₂ n') ^ 2 = aux_sym_2804 (m ⊞₂ n) ^ 2 := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214, nn, mm]; linarith [aux_sym_876 m' n, aux_sym_876 n m]
  have f1 := aux_sym_5591.aux_lem_27896 h h₁ h₂
  have f2 := aux_sym_5591.aux_lem_27896 h' h₂.symm (h₁.box h hn).symm
  have aux_sym_2616 := aux_sym_5591.aux_eq_lem_12972 h' h₁.symm hn.symm
  refine ⟨aux_eq_zero_lem_249 (aux_eq_lem_9792 sq) ?_, ?_⟩
  · linarith [aux_eq_lem_15214 m n, aux_sym_876 (m ⊞₂ n) m', aux_sym_876 (m ⊞₂ n) n', aux_sym_876 m' m,
      aux_sym_876 n' n, aux_sym_876 n' m, aux_sym_876 n m, aux_sym_876 n m']
  · intro z hz hz'
    rw [aux_sym_5591, aux_sym_5591.aux_lem_27896 h h₁ hz, aux_sym_5591.aux_lem_27896 h' h₂.symm hz.symm]
    unfold aux_sym_5591 at hz hz'
    linarith
end aux_sym_10020

end aux_sym_4249
