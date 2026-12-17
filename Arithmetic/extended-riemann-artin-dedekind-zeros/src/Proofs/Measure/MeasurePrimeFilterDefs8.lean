module

public import Proofs.Measure.MeasureLinearMapFilter
public import Proofs.Measure.MeasureIntegralFilterMem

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
  obtain ⟨c, hR, hz, hk⟩ := aux_lem_32137 h (inv_ne_zero hκ) θ R
  exact ⟨c, h, hR, by rw [hz, inv_inv], hk⟩
theorem nnreal_of_prime_lem (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (j : ℕ) (θ : ℝ)
    (ϱ : ℕ) : AuxNs6435 n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (auxDef_3599 p h j θ ϱ) := by
  obtain ⟨hR, hz, hk⟩ := (aux_lem_32137 h (nnreal_ne_zero_lem_2 p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, hR, hz.trans (by rw [inv_inv]), hk⟩
theorem of_nnreal_lem_96 (f : M.Sub Unit →o N.Sub Unit) (aux_sym_6589 ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ)
    (n : M.F) : aux_sym_6440.aux_decl_211 f aux_sym_6589 ht (aux_decl_664 R ((κ • n).aux_sym_366 θ)) =
      aux_decl_664 R ((κ • aux_sym_6440.aux_decl_211 f aux_sym_6589 ht n).aux_sym_366 θ) := by
  rw [aux_decl_664, aux_decl_664, ← aux_sym_6440.eq_of_nnreal_lem_495]
  ext a
  simp only [aux_sym_6440.aux_sym_824, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_3903, apply_ite f, ht,
    aux_sym_6440.aux_eq_lem_5399 f aux_sym_6589]
namespace AuxNs6435
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : aux_sym_10033.AuxNs66 M} (h : AuxNs6435 n n' κ θ R c)
include h
theorem aux_sym_10934 {x} (hx : aux_sym_6440.AuxNs5301 n n' x) : aux_sym_6440.AuxNs5301 c.z c.z' x := fun a => h.aux_sym_7104 _ (hx a)
theorem aux_sym_4773 : aux_sym_6440.AuxNs5301 n n' c.z ∧ aux_sym_6440.AuxNs5301 n n' c.z' :=
  h.aux_sym_2786.aux_lem_32928 c.aux_sym_2786 (h.aux_sym_10934 h.aux_sym_2786.aux_sym_5519) (h.aux_sym_10934 h.aux_sym_2786.aux_lem_6816)
theorem aux_lem_12337 {u u'} (hu : aux_sym_6440.aux_sym_9799 u u') (h₁ : aux_sym_6440.AuxNs5301 u u' n) (h₂ : aux_sym_6440.AuxNs5301 u u' n') :
    aux_sym_6440.AuxNs5301 u u' c.z ∧ aux_sym_6440.AuxNs5301 u u' c.z' :=
  (fun k => hu.aux_lem_32928 c.aux_sym_2786 (h.aux_sym_10934 k.1) (h.aux_sym_10934 k.2)) (h.aux_sym_2786.aux_lem_32928 hu h₁ h₂)
theorem aux_eq_lem_4332 {y} (hy : aux_sym_6440.aux_sym_9799 c.z y) (hk : aux_sym_6440.AuxNs5301 n n' y) : c.z' = y :=
  (c.aux_sym_2786.aux_eq_lem_3966 hy (h.aux_sym_10934 hk)).symm
theorem aux_eq_lem_10336 (hκ : κ ≠ 0) (a : ℝ) :
    c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inr ⟨_, by rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 hκ]⟩),
    Or.inr (Or.inl rfl)]
theorem aux_le_lem_87 (hM : M.aux_sym_127 = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.aux_decl_133 ϱ) + 2 / κ ∧
      dist (κ⁻¹ • c.z') n' ≤ dist n (n.aux_decl_133 ϱ) + 2 / κ := by
  have hm : aux_sym_4249.aux_sym_127 (M.Sub Unit) = 1 := hM
  have hκ' : (0 : ℝ) < κ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hκ)
  have r : dist c.z (((κ • n).aux_sym_366 θ).aux_decl_133 R) ≤ 1 := by
    have := aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos (((κ • n).aux_sym_366 θ).aux_decl_133 R)
    rwa [hm, Real.sqrt_one, mul_one, dist_comm, ← aux_decl_664, ← h.z] at this
  have hc : (κ • n).aux_decl_133 R = κ • n.aux_decl_133 ϱ := by rw [hR, aux_sym_6440.eq_of_nnreal_lem_516 hκ]
  have l := (aux_sym_6440.of_nnreal_lem_366 (L := M.Sub Unit) R).dist_le_mul ((κ • n).aux_sym_366 θ) (κ • n)
  have t := dist_triangle4 c.z (((κ • n).aux_sym_366 θ).aux_decl_133 R) ((κ • n).aux_decl_133 R) (κ • n)
  rw [NNReal.coe_one, one_mul, aux_sym_6440.dist_eq_lem_42 hm, hc] at l
  rw [hc, aux_sym_10020.dist_eq_of_nnreal_lem] at t
  refine ⟨?_, ((c.aux_sym_2786.smul κ⁻¹).aux_lem_575 h.aux_sym_2786 (h.aux_sym_2786.aux_sym_5039 h.aux_sym_4773.2 κ⁻¹)
    fun a => (h.aux_sym_10934 h.aux_sym_2786.aux_sym_5519 a).smul κ⁻¹).trans_le ?_⟩
  all_goals
    rw [← inv_smul_smul₀ hκ n, aux_sym_10020.dist_eq_of_nnreal_lem, inv_smul_smul₀ hκ n, NNReal.coe_inv,
      ← div_eq_inv_mul, div_le_iff₀ hκ', add_mul, div_mul_cancel₀ _ hκ'.ne']
    have := t.trans (add_le_add_left (add_le_add r (l.trans hθ)) _)
    rw [dist_comm (n.aux_decl_133 ϱ) n] at this
    linarith
end AuxNs6435

section h_step_31184
variable (e : aux_sym_10033.AuxNs66 M) {x : ℤ → M.F} {R : ℕ}
private theorem aux_eq_lem_6715 (hx : ∀ m, AuxNs2652 (x m) R) : ∃ y : M.F, AuxNs2652 y R ∧
    aux_sym_6440.AuxNs5301 e.z e.z' y ∧ ∀ m t, y.step t ⊓ aux_sym_2433 e m = (x m).step t ⊓ aux_sym_2433 e m := by
  set s : ℝ → M.Sub Unit := fun a => (aux_sym_4391 e).sup fun m => aux_sym_2433 e m ⊓ (x m).step a
  have h_step_49808 : ∀ a, val (s a) = ∑ m ∈ aux_sym_4391 e, val (aux_sym_2433 e m ⊓ (x m).step a) :=
    fun a => sum_eq_lem_848 _ fun _ => inf_le_left
  have top : ∀ a ≤ -(R : ℝ), s a = ⊤ := fun a ha => (Finset.sup_congr rfl fun m _ => by
    rw [top_unique ((hx m).2.1.ge.trans ((x m).anti ha)), inf_top_eq]).trans (aux_eq_lem_3066 e)
  have bot : ∀ a ≥ (R : ℝ) + 1, s a = ⊥ := fun a ha => (Finset.sup_eq_bot_iff _ _).2 fun m _ =>
    le_bot_iff.1 (inf_le_right.trans (((x m).anti ha).trans (hx m).2.2.le))
  have int : ∀ a, s a = s (⌈a⌉ : ℤ) := fun a => Finset.sup_congr rfl fun m _ => by
    rw [(hx m).1 a]
  refine ⟨aux_sym_6440.aux_decl_157 s (aux_sym_6440.of_sum_lem_44 (fun j : aux_sym_4391 e => x j)
    (fun a b hab => Finset.sup_mono_fun fun m _ => inf_le_inf_left _ ((x m).anti hab))
    (fun a b hab => ?_) (fun a => ?_) (fun a => ?_)), ⟨int, top _ le_rfl, bot _ le_rfl⟩,
    fun a => aux_lem_22162 (aux_sym_4391 e) fun m => inf_le_left, fun m t => ?_⟩
  · simp only [Finset.sum_coe_sort (aux_sym_4391 e) fun m => val ((x m).step a) - val ((x m).step b)]
    rw [h_step_49808, h_step_49808, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ => AuxStruct315.aux_le_lem_2061 _ ((x m).anti hab)
  · simp only [Finset.sum_coe_sort (aux_sym_4391 e) fun m => val ((x m).step a)]
    rw [h_step_49808]
    exact Finset.sum_le_sum fun m _ => AuxStruct315.aux_sym_5520 inf_le_right
  · have := Finset.sum_le_sum fun m (_ : m ∈ aux_sym_4391 e) =>
      AuxStruct315.aux_le_lem_2061 (aux_sym_2433 e m) (le_top : (x m).step a ≤ ⊤)
    rw [Finset.sum_sub_distrib, ← h_step_49808] at this
    simp only [inf_top_eq] at this
    rw [← sum_eq_lem_848 _ fun _ => le_rfl, aux_eq_lem_3066] at this
    simp only [Finset.sum_coe_sort (aux_sym_4391 e) fun m => aux_sym_127 (M.Sub Unit) - val ((x m).step a)]
    exact this
  · rw [aux_eq_lem_2310 (aux_sym_4391 e) (A := fun m => aux_sym_2433 e m ⊓ (x m).step t) (fun m => inf_le_left)]
    split_ifs with hm
    · exact inf_comm _ _
    · rw [aux_eq_lem_10744 hm, inf_bot_eq]
theorem aux_exists_lem_118 (cs : ℤ → aux_sym_10033.AuxNs66 M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, aux_sym_6440.AuxNs5301 e.z e.z' (cs m).z ∧ aux_sym_6440.AuxNs5301 e.z e.z' (cs m).z') :
    ∃ c, AuxNs2794 e c cs := by
  obtain ⟨y, hy, aux_sym_10871, aux_sym_10818⟩ := aux_eq_lem_6715 e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', h_step_44054⟩ := aux_eq_lem_6715 e fun m => (cs m).aux_sym_3811.mono (hR m)
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 y y' := by
    refine aux_sym_6440.aux_lem_23755 (fun a b hab => ?_) ?_
    · refine aux_eq_lem_5934 (e.aux_sym_2786.aux_lem_31950 (aux_sym_10871 a) (ky' b)).2 (aux_sym_6440.aux_lem_25144 _ _)
        fun m _ => ?_
      rw [bot_inf_eq, inf_inf_distrib_right, aux_sym_10818, h_step_44054, ← inf_inf_distrib_right,
        (cs m).aux_sym_2786.aux_eq_lem_5913 hab, bot_inf_eq]
    · rw [← aux_sym_6440.aux_eq_lem_4633, ← aux_sym_6440.aux_eq_lem_4633, sum_eq_lem_112 e.aux_sym_2786.aux_lem_32204 aux_sym_10871,
        sum_eq_lem_112 e.aux_sym_2786.aux_lem_32204 ky', ← Finset.sum_add_distrib]
      refine (Finset.sum_eq_zero fun m _ => ?_).ge
      have aux_sym_5653 := (cs m).aux_sym_2786.aux_lem_32928 e.aux_sym_2786 (hk m).1 (hk m).2
      rw [top_inf_eq, aux_eq_lem_15523 (aux_sym_10818 m), aux_eq_lem_15523 (h_step_44054 m)]
      exact aux_lem_18733 (cs m).aux_sym_2786 aux_sym_5653.1 aux_sym_5653.2 m
  exact ⟨⟨y, y', R, aux_sym_2786, hy⟩, ⟨aux_sym_10871, ky'⟩, fun m t => ⟨aux_sym_10818 m t, h_step_44054 m t⟩⟩
end h_step_31184
def auxDef_3852 (c : aux_sym_10033.AuxNs66 M) (k : ℤ) : aux_sym_10033.AuxNs66 M :=
  ⟨c.z.aux_sym_366 k, c.z'.aux_sym_366 (-k), c.R + k.natAbs, c.aux_sym_2786.aux_sym_366 k, c.int.aux_sym_366 k⟩
theorem aux_lem_766 {c : aux_sym_10033.AuxNs66 M} {n n' : M.F}
    (h : aux_sym_6440.AuxNs5301 n n' c.z ∧ aux_sym_6440.AuxNs5301 n n' c.z') (k : ℤ) :
    aux_sym_6440.AuxNs5301 n n' (auxDef_3852 c k).z ∧ aux_sym_6440.AuxNs5301 n n' (auxDef_3852 c k).z' :=
  ⟨fun a => h.1 (a - k), fun a => h.2 (a - -k)⟩
end aux_sym_4249.aux_sym_1256
