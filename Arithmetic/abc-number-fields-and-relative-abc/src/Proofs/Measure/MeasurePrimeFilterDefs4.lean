module

public import Proofs.Measure.MeasureSubmoduleLinearMap2
public import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}

structure AuxNs6435 (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : aux_sym_10033.AuxNs66 M) : Prop where
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 n n'
  range : c.R = R
  z : c.z = aux_decl_664 R ((κ • n).aux_sym_366 θ)
  aux_sym_7104 : ∀ S, aux_sym_6440.AuxNs6352 n n' S → aux_sym_6440.AuxNs6352 c.z c.z' S

theorem exists_of_nnreal_lem_6 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, AuxNs6435 n n' κ θ R c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := aux_lem_32137 h (inv_ne_zero hκ) θ R
  exact ⟨c, h, h₁, by rwa [inv_inv] at h₂, h₃⟩

theorem nnreal_of_prime_lem (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) :
    AuxNs6435 n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (auxDef_3599 p h j θ ϱ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (aux_lem_32137 h (nnreal_ne_zero_lem_2 p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, h₁, h₂.trans (by rw [inv_inv]), h₃⟩

theorem of_nnreal_lem_96 (f : M.Sub Unit →o N.Sub Unit) (aux_sym_6589 ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ) (n : M.F) :
    aux_sym_6440.aux_decl_211 f aux_sym_6589 ht (aux_decl_664 R ((κ • n).aux_sym_366 θ)) = aux_decl_664 R ((κ • aux_sym_6440.aux_decl_211 f aux_sym_6589 ht n).aux_sym_366 θ) := by
  rw [← aux_sym_6440.eq_of_nnreal_lem_495]
  exact congrArg (aux_sym_6440.aux_decl_82 1 0 one_pos) (aux_sym_6440.eq_of_nnreal_lem_240 f aux_sym_6589 ht R ((κ • n).aux_sym_366 θ))

namespace AuxNs6435
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : aux_sym_10033.AuxNs66 M} (h : AuxNs6435 n n' κ θ R c)
include h
theorem aux_sym_10934 {x} (hx : aux_sym_6440.AuxNs5301 n n' x) : aux_sym_6440.AuxNs5301 c.z c.z' x := fun a => h.aux_sym_7104 _ (hx a)

theorem aux_sym_4773 : aux_sym_6440.AuxNs5301 n n' c.z ∧ aux_sym_6440.AuxNs5301 n n' c.z' :=
  h.aux_sym_2786.aux_lem_32928 c.aux_sym_2786 (h.aux_sym_10934 h.aux_sym_2786.aux_sym_5519) (h.aux_sym_10934 h.aux_sym_2786.aux_lem_6816)

theorem aux_lem_12337 {u u'} (hu : aux_sym_6440.aux_sym_9799 u u') (h₁ : aux_sym_6440.AuxNs5301 u u' n) (h₂ : aux_sym_6440.AuxNs5301 u u' n') :
    aux_sym_6440.AuxNs5301 u u' c.z ∧ aux_sym_6440.AuxNs5301 u u' c.z' :=
  have := h.aux_sym_2786.aux_lem_32928 hu h₁ h₂
  hu.aux_lem_32928 c.aux_sym_2786 (h.aux_sym_10934 this.1) (h.aux_sym_10934 this.2)

theorem aux_eq_lem_4332 {y} (hy : aux_sym_6440.aux_sym_9799 c.z y) (hk : aux_sym_6440.AuxNs5301 n n' y) : c.z' = y := (c.aux_sym_2786.aux_eq_lem_3966 hy (h.aux_sym_10934 hk)).symm

theorem aux_eq_lem_10336 (hκ : κ ≠ 0) (a : ℝ) : c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, aux_sym_6440.aux_sym_10291 hκ _ _⟩), .inr (.inl rfl)]

theorem aux_le_lem_87 (hM : M.aux_sym_127 = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.aux_decl_133 ϱ) + 2 / κ ∧ dist (κ⁻¹ • c.z') n' ≤ dist n (n.aux_decl_133 ϱ) + 2 / κ := by
  have hM' : aux_sym_127 (M.Sub Unit) = 1 := hM
  have e : dist (κ⁻¹ • c.z') n' = dist (κ⁻¹ • c.z) n := by
    refine aux_sym_6440.aux_sym_9799.aux_lem_575 (aux_lem_20007 c.aux_sym_2786 _) h.aux_sym_2786 ((h.aux_sym_2786.aux_sym_6701 _).2 ?_) fun a => ?_
    · exact aux_sym_5591.smul ((h.aux_sym_2786.aux_sym_6701 _).1 h.aux_sym_4773.2) _
    · exact (h.aux_sym_10934 h.aux_sym_2786.aux_sym_5519 a).smul _
  rw [e, and_self]
  have h₁ : dist c.z (((κ • n).aux_sym_366 θ).aux_decl_133 R) ≤ 1 := by
    simpa only [h.z, aux_decl_664, hM', Real.sqrt_one, mul_one, dist_comm] using
      aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos (((κ • n).aux_sym_366 θ).aux_decl_133 R)
  have h₂ : dist (((κ • n).aux_sym_366 θ).aux_decl_133 R) ((κ • n).aux_decl_133 R) ≤ 1 := by
    refine ((aux_sym_6440.of_nnreal_lem_366 _).dist_le_mul _ _).trans ?_
    rwa [aux_sym_6440.dist_eq_lem_42 hM', NNReal.coe_one, one_mul]
  have h₃ : dist ((κ • n).aux_decl_133 R) (κ • n) = κ * dist n (n.aux_decl_133 ϱ) := by
    rw [hR, aux_sym_6440.eq_of_nnreal_lem_516 hκ, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
  have h₄ := dist_triangle4 c.z (((κ • n).aux_sym_366 θ).aux_decl_133 R) ((κ • n).aux_decl_133 R) (κ • n)
  have hκ' : (0 : ℝ) < κ := by positivity
  calc dist (κ⁻¹ • c.z) n = dist (κ⁻¹ • c.z) (κ⁻¹ • κ • n) := by rw [← mul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = dist c.z (κ • n) / κ := by rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, inv_mul_eq_div]
    _ ≤ (κ * dist n (n.aux_decl_133 ϱ) + 2) / κ := by gcongr; linarith
    _ = _ := by field_simp
end AuxNs6435

section h_step_31184
variable (e : aux_sym_10033.AuxNs66 M) {x : ℤ → M.F} {R : ℕ}

private theorem aux_eq_lem_6715 (hx : ∀ m, AuxNs2652 (x m) R) : ∃ y : M.F, AuxNs2652 y R ∧ aux_sym_6440.AuxNs5301 e.z e.z' y ∧
    ∀ m t, y.step t ⊓ aux_sym_2433 e m = (x m).step t ⊓ aux_sym_2433 e m := by
  have int : ∀ a : ℝ, ((aux_sym_4391 e).sup fun m => (x m).step a ⊓ aux_sym_2433 e m) =
      (aux_sym_4391 e).sup fun m => (x m).step (⌈a⌉ : ℤ) ⊓ aux_sym_2433 e m := fun a => by simp only [← (hx _).1 a]
  have low : ((aux_sym_4391 e).sup fun m => (x m).step (-R) ⊓ aux_sym_2433 e m) = ⊤ := by
    simp only [(hx _).2.1, top_inf_eq]
    exact aux_eq_lem_3066 e
  have high : ((aux_sym_4391 e).sup fun m => (x m).step (R + 1) ⊓ aux_sym_2433 e m) = ⊥ := by simp [(hx _).2.2]
  have aux_sym_4638 : AuxNs639 fun a : ℝ => (aux_sym_4391 e).sup fun m => (x m).step a ⊓ aux_sym_2433 e m := by
    refine .aux_lem_250 (fun a b h => Finset.sup_mono_fun fun m _ => inf_le_inf_right _ ((x m).anti h))
      (fun a => ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩) ⟨-R, low⟩ ⟨R + 1, high⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    rw [int s, int a, this]
  refine ⟨aux_sym_4638.aux_sym_4638, ⟨int, low, high⟩, fun a => ?_, fun m t => ?_⟩
  · rw [AuxNs639.aux_sym_1662]
    exact aux_lem_22162 _ fun m => inf_le_right
  rw [AuxNs639.aux_sym_1662, aux_eq_lem_2310 _ fun m => inf_le_right]
  split_ifs with hm
  · rfl
  · rw [aux_eq_lem_10744 hm, inf_bot_eq]

theorem aux_exists_lem_118 (cs : ℤ → aux_sym_10033.AuxNs66 M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, aux_sym_6440.AuxNs5301 e.z e.z' (cs m).z ∧ aux_sym_6440.AuxNs5301 e.z e.z' (cs m).z') : ∃ c, AuxNs2794 e c cs := by
  obtain ⟨y, int, aux_sym_10871, hy⟩ := aux_eq_lem_6715 e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hy'⟩ := aux_eq_lem_6715 e fun m => (cs m).aux_sym_3811.mono (hR m)
  refine ⟨⟨y, y', R, aux_sym_6440.aux_lem_23755 (fun a b hab => ?_) ?_, int⟩, ⟨aux_sym_10871, ky'⟩, fun m t => ⟨hy m t, hy' m t⟩⟩
  · refine aux_eq_lem_5934 (e.aux_sym_2786.aux_lem_31950 (aux_sym_10871 a) (ky' b)).2 (aux_sym_6440.aux_lem_25144 _ _) fun m _ => ?_
    rw [inf_inf_distrib_right, hy, hy', ← inf_inf_distrib_right, (cs m).aux_sym_2786.aux_eq_lem_5913 hab]
  · have mean : ∀ {u : M.F}, aux_sym_6440.AuxNs5301 e.z e.z' u → u.aux_sym_181 = ∑ m ∈ aux_sym_4391 e, aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_2433 e m)) u := fun hu => by
      simpa [aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372] using sum_eq_lem_112 e.aux_sym_2786.aux_lem_32204 hu
    rw [mean aux_sym_10871, mean ky', ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_zero fun m _ => ?_).ge
    have swap := (cs m).aux_sym_2786.aux_lem_32928 e.aux_sym_2786 (hk m).1 (hk m).2
    rw [aux_eq_lem_15523 (hy m), aux_eq_lem_15523 (hy' m)]
    exact aux_lem_18733 (cs m).aux_sym_2786 swap.1 swap.2 m
end h_step_31184

def auxDef_3852 (c : aux_sym_10033.AuxNs66 M) (k : ℤ) : aux_sym_10033.AuxNs66 M :=
  ⟨c.z.aux_sym_366 k, c.z'.aux_sym_366 (-k), c.R + k.natAbs, c.aux_sym_2786.aux_sym_366 k, c.int.aux_sym_366 k⟩

theorem aux_lem_766 {c : aux_sym_10033.AuxNs66 M} {n n' : M.F} (h : aux_sym_6440.AuxNs5301 n n' c.z ∧ aux_sym_6440.AuxNs5301 n n' c.z') (k : ℤ) :
    aux_sym_6440.AuxNs5301 n n' (auxDef_3852 c k).z ∧ aux_sym_6440.AuxNs5301 n n' (auxDef_3852 c k).z' :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

end aux_sym_4249.aux_sym_1256
