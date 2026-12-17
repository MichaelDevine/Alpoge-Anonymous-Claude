module

public import Proofs.Measure.MeasureSubgroupTendstoDefs2

import Proofs.Topology.FilterDistNnrealEq3

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs5888

open aux_sym_10020 AuxNs355

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

section

omit [aux_sym_10020 X]

private theorem dist_eq_lem_119 (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (dist_eq_lem_81 x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩).trans (by ring)

theorem eq_of_dist_lem_10 {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  have := dist_le_lem_113 (mid a b) (mid d c) (mid a c); have := dist_le_lem_113 a b (mid a c)
  have := dist_le_lem_113 d c (mid a c); have := dist_le_lem_113 a c a; have := dist_le_lem_113 a c c
  have := dist_le_lem_113 a c b; have := dist_le_lem_113 a c d
  have := pow_le_pow_left₀ dist_nonneg h₁ 2; have := pow_le_pow_left₀ dist_nonneg h₂ 2
  simp only [dist_self, dist_comm] at *
  exact dist_eq_zero.mp
    (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

theorem dist_le_lem_17 {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have hac := eq_of_dist_lem_10 (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have hm' : dist (mid b a) (mid c d) = β := by rw [aux_eq_lem_957 b a, aux_eq_lem_957 c d]; exact h₀
  have aux_sym_7917 : mid b d = mid (mid b a) (mid c d) :=
    eq_of_dist_lem_10 (by rw [hm', dist_comm, h₂]) (by rw [hm', dist_comm, h₁])
  rw [aux_eq_lem_957 b a, aux_eq_lem_957 c d, ← hac] at aux_sym_7917
  have h := dist_le_lem_113 a b (mid (mid a b) (mid d c))
  rw [dist_comm _ (mid a b), dist_comm _ a, dist_comm _ b, dist_eq_lem_119, h₀, ← hac,
    dist_eq_lem_119, ← aux_sym_7917, dist_eq_lem_119] at h
  nlinarith

end

theorem aux_eq_lem_6364 {V u u' : X} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  have hl := dist_lem_19 u V (mid u u') V; have hr := dist_lem_19 (mid u u') V u' V
  rw [dist_self, add_zero] at hl hr
  refine (eq_of_dist_lem_12 (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_).symm <;>
    rw [dist_eq_lem_133 h] <;>
    linarith [dist_eq_lem_119 u u', aux_eq_lem_957 u' u ▸ dist_eq_lem_119 u' u, dist_comm (mid u u') u',
      dist_comm u u']

theorem aux_lem_29122 (x y x' y' : X) :
    aux_sym_6129 x x' + aux_sym_6129 x y' + (aux_sym_6129 y x' + aux_sym_6129 y y') ≤ aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') := by
  linarith [aux_lem_27896 (x ⊞₂ y) x' y', aux_lem_27896 x' x y, aux_lem_27896 y' x y, aux_sym_876 x x', aux_sym_876 y x',
    aux_sym_876 (x ⊞₂ y) x', aux_sym_876 x y', aux_sym_876 y y', aux_sym_876 (x ⊞₂ y) y']

section Prod

variable {𝒦 h_step_50515 : Set X} (h_step_11735 : AuxNs5943 𝒦) (h_step_14466 : AuxNs5943 h_step_50515) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_step_50515, aux_sym_6129 x y = 0)

include h

theorem aux_eq_lem_8445 {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ h_step_50515) :
    aux_sym_2804 (x ⊞₂ y) ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 := by
  linarith [aux_eq_lem_15214 x y, h x hx y hy]

theorem dist_le_lem_49 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  linarith [aux_lem_29122 x y x' y', h x hx y' hy', aux_sym_876 y x', h x' hx' y hy,
    dist_lem (x ⊞₂ y) (x' ⊞₂ y'), dist_lem x x', dist_lem y y',
    aux_eq_lem_8445 h hx hy, aux_eq_lem_8445 h hx' hy']

include h_step_14466 in
theorem dist_eq_lem_111 {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [aux_sym_7494 x y, aux_sym_7494 x y']
  apply dist_eq_lem_133
  rw [h x hx _ (h_step_14466.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero]

include h_step_11735 h_step_14466

theorem dist_eq_lem_25 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have ho : ∀ v ∈ h_step_50515, ∀ u ∈ 𝒦, aux_sym_6129 v u = 0 := fun v aux_sym_6589 u hu => (aux_sym_876 v u).trans (h u hu v aux_sym_6589)
  have hmid : ∀ v ∈ h_step_50515, mid (x ⊞₂ v) (x' ⊞₂ v) = mid x x' ⊞₂ v := fun v aux_sym_6589 =>
    aux_eq_lem_6364 (by rw [ho v aux_sym_6589 _ (h_step_11735.box x hx x' hx'), ho v aux_sym_6589 x hx, ho v aux_sym_6589 x' hx', add_zero])
  have h_step_6520 : mid x x' ∈ 𝒦 := by rw [nnreal_eq_lem_27]; exact h_step_11735.smul _ _ (h_step_11735.box x hx x' hx')
  have hsum :=
    dist_le_lem_17 (by rw [hmid y hy, hmid y' hy']; exact dist_eq_lem_111 h_step_14466 h h_step_6520 hy hy')
    (by rw [dist_eq_lem_111 h_step_14466 h hx' hy' hy, dist_comm]) (dist_eq_lem_111 h_step_14466 h hx hy hy')
  rw [show dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' by
    rw [aux_sym_7494 x, aux_sym_7494 x']; exact dist_eq_lem_111 h_step_11735 ho hy hx hx'] at hsum
  linarith [dist_le_lem_49 h hx hx' hy hy', dist_comm x' x ▸ dist_le_lem_49 h hx' hx hy hy']

theorem aux_eq_lem_4281 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' := by
  simp only [aux_sym_6129]
  linarith [dist_eq_lem_25 h_step_11735 h_step_14466 h hx hx' hy hy', aux_eq_lem_8445 h hx hy,
    aux_eq_lem_8445 h hx' hy']

theorem aux_eq_lem_14295 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
  linarith [aux_eq_lem_15214 (x ⊞₂ y) (x' ⊞₂ y'), aux_eq_lem_8445 h hx hy,
    aux_eq_lem_8445 h hx' hy', aux_eq_lem_4281 h_step_11735 h_step_14466 h hx hx' hy hy', aux_eq_lem_15214 x x', aux_eq_lem_15214 y y',
    aux_eq_lem_8445 h (h_step_11735.box x hx x' hx') (h_step_14466.box y hy y' hy'),
    aux_lem_29122 (x ⊞₂ y) (x' ⊞₂ y') (x ⊞₂ x') (y ⊞₂ y'),
    aux_sym_6129.eq_1 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')), h x hx y hy, h x hx y' hy',
    h x' hx' y hy, h x' hx' y' hy', aux_sym_876 y x, aux_sym_876 y' x, aux_sym_876 y x', aux_sym_876 y' x',
    aux_sym_876 x' x, aux_sym_876 y' y, aux_lem_29122 x y x x', aux_lem_29122 x y y y', aux_lem_29122 x' y' x x',
    aux_lem_29122 x' y' y y', aux_sym_2604 x, aux_sym_2604 y, aux_sym_2604 x', aux_sym_2604 y']

end Prod

end aux_sym_4249.aux_sym_1256.AuxNs5888
