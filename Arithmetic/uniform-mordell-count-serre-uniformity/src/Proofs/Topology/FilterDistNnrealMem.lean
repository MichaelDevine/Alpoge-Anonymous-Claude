module

public import Proofs.Measure.MeasureSubgroupTendstoDefs
import Proofs.Topology.FilterDistNnrealEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5888
open aux_sym_10020 AuxNs355
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

private theorem aux_sym_8482 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

theorem aux_eq_lem_6364 {V u u' : X} (h : aux_sym_6129 V (u ⊞₂ u') = aux_sym_6129 V u + aux_sym_6129 V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  refine (eq_of_dist_lem_12 aux_sym_8482 ?_ ?_).symm
  · rw [dist_eq_lem_133 h, ← dist_eq_lem_81 u u' aux_sym_8482]
    exact (dist_lem_19 u V (mid u u') V).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [dist_eq_lem_133 h, ← dist_eq_lem_7 u u' aux_sym_8482]
    exact (dist_lem_19 (mid u u') V u' V).trans_eq (by rw [dist_self, add_zero, mid])

omit [aux_sym_10020 X] in
theorem eq_of_dist_lem_10 {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine eq_of_dist_lem_12 aux_sym_8482 ?_ ?_
  · have := dist_le_lem_92 a b a c aux_sym_8482
    rw [dist_self, dist_comm b c] at this
    change dist (aux_sym_3431 a b (1 / 2)) (aux_sym_3431 a c (1 / 2)) ≤ _
    linarith
  · have := dist_le_lem_92 a c d c aux_sym_8482
    rw [dist_self] at this
    change dist (aux_sym_3431 a c (1 / 2)) (aux_sym_3431 d c (1 / 2)) ≤ _
    linarith

omit [aux_sym_10020 X] in
theorem dist_le_lem_17 {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac : mid a c = mid (mid a b) (mid d c) := eq_of_dist_lem_10 (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have aux_sym_2926 : mid b d = mid (mid a b) (mid d c) := by
    rw [aux_eq_lem_957 a b, aux_eq_lem_957 d c] at h₀ ⊢
    exact eq_of_dist_lem_10 ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn := dist_le_lem_113 a b (mid (mid a b) (mid d c))
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]; exact dist_eq_lem_81 _ _ aux_sym_8482
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]; exact dist_eq_lem_81 _ _ aux_sym_8482
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← aux_sym_2926]; exact dist_eq_lem_81 _ _ aux_sym_8482
  rw [e₀, e₁, e₂] at cn
  linarith

theorem aux_lem_29122 (x y x' y' : X) : aux_sym_6129 x x' + aux_sym_6129 x y' + (aux_sym_6129 y x' + aux_sym_6129 y y') ≤ aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := aux_lem_27896 (x' ⊞₂ y') x y
  rw [aux_sym_876 _ x, aux_sym_876 _ y, aux_sym_876 _ (x ⊞₂ y)] at h
  linarith [aux_lem_27896 x x' y', aux_lem_27896 y x' y']

section Prod
variable {𝒦 h_step_50515 : Set X} (h_step_11735 : AuxNs5943 𝒦) (h_step_14466 : AuxNs5943 h_step_50515) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_step_50515, aux_sym_6129 x y = 0)

include h in
theorem aux_eq_lem_8445 {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ h_step_50515) : aux_sym_2804 (x ⊞₂ y) ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 := by
  rw [aux_eq_lem_15214, h x hx y hy, mul_zero, add_zero]

include h in
theorem dist_le_lem_49 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have := aux_lem_29122 x y x' y'
  rw [h x hx y' hy', aux_sym_876 y x', h x' hx' y hy] at this
  rw [dist_lem, dist_lem x, dist_lem y, aux_eq_lem_8445 h hx hy, aux_eq_lem_8445 h hx' hy']
  linarith

include h_step_14466 h in
theorem dist_eq_lem_111 {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [aux_sym_7494 x, aux_sym_7494 x]
  exact dist_eq_lem_133 (by rw [h x hx _ (h_step_14466.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero])

include h_step_11735 h_step_14466 h
theorem dist_eq_lem_25 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ h_step_50515, aux_sym_6129 z (x ⊞₂ x') = aux_sym_6129 z x + aux_sym_6129 z x' := fun z hz => by
    rw [aux_sym_876 z, aux_sym_876 z, aux_sym_876 z, h _ (h_step_11735.box x hx x' hx') z hz, h x hx z hz, h x' hx' z hz, add_zero]
  have mem : mid x x' ∈ 𝒦 := by rw [nnreal_eq_lem_27]; exact h_step_11735.smul _ _ (h_step_11735.box x hx x' hx')
  have low := dist_le_lem_17 (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [aux_eq_lem_6364 (add y hy), aux_eq_lem_6364 (add y' hy'), dist_eq_lem_111 h_step_14466 h mem hy hy'])
    (by rw [dist_eq_lem_111 h_step_14466 h hx' hy' hy, dist_comm]) (dist_eq_lem_111 h_step_14466 h hx hy hy')
  rw [dist_eq_lem_133 (add y hy)] at low
  have up := dist_le_lem_49 h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [dist_le_lem_49 h hx hx' hy hy']

theorem aux_eq_lem_4281 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' := by
  rw [aux_sym_6129, dist_eq_lem_25 h_step_11735 h_step_14466 h hx hx' hy hy', aux_eq_lem_8445 h hx hy, aux_eq_lem_8445 h hx' hy', aux_sym_6129, aux_sym_6129]
  ring

theorem aux_eq_lem_14295 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_50515) (hy' : y' ∈ h_step_50515) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := h_step_11735.box x hx x' hx'
  have h_step_17688 := h_step_14466.box y hy y' hy'
  have sq : aux_sym_2804 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = aux_sym_2804 ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [aux_eq_lem_8445 h hxx h_step_17688, aux_eq_lem_15214, aux_eq_lem_15214 x x', aux_eq_lem_15214 y y', aux_eq_lem_8445 h hx hy,
      aux_eq_lem_8445 h hx' hy', aux_eq_lem_4281 h_step_11735 h_step_14466 h hx hx' hy hy']
    ring
  refine (aux_eq_lem_16131 ((sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 sq).ge ?_).symm
  rw [sq, aux_eq_lem_4281 h_step_11735 h_step_14466 h hxx hx h_step_17688 hy, aux_eq_lem_4281 h_step_11735 h_step_14466 h hxx hx' h_step_17688 hy', aux_eq_lem_8445 h hxx h_step_17688,
    aux_eq_lem_15214 x x', aux_eq_lem_15214 y y']
  have h₁ := aux_lem_27896 x x x'
  have h₂ := aux_lem_27896 x' x x'
  have h₃ := aux_lem_27896 y y y'
  have h₄ := aux_lem_27896 y' y y'
  rw [aux_sym_2604, aux_sym_876 _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [aux_sym_876 x x', aux_sym_876 y y']

end Prod

end aux_sym_4249.aux_sym_1256.AuxNs5888
