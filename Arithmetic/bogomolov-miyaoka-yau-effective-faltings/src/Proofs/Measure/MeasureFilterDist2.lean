module

public import Proofs.Measure.MeasureFilterNnrealDefs
public import Proofs.Measure.MeasureIntegrableIntegralLe20
public import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs478
open aux_sym_10020 AuxNs355

section Lattice
variable {L : Type*} [aux_sym_7861 L]

def AuxNs3912 (z b : aux_sym_6440 L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem of_nnreal_lem_341 (A : ℝ≥0) (x : aux_sym_6440 L) : AuxNs3912 (x.aux_decl_133 A) x := fun a => by
  rw [aux_sym_6440.aux_sym_7525]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem AuxNs3912.aux_sym_10934 {z b n n' : aux_sym_6440 L} (h : AuxNs3912 z b) (hn : aux_sym_6440.aux_sym_9799 n n') (hb : aux_sym_6440.AuxNs5301 n n' b) :
    aux_sym_6440.AuxNs5301 n n' z := fun a => by
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [hn.aux_subset_lem_98.2.1, hn.aux_subset_lem_98.1, hb t]

theorem aux_lem_27556 {z z' : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : aux_sym_6440.AuxNs6352 z z' A := by
  refine (h.aux_iff_lem_110 A).2 fun a ha => ?_
  rcases hA a with le | le
  · rw [inf_eq_left.2 le, sup_eq_left.2 inf_le_left]
  · rw [inf_eq_right.2 le, inf_comm A, ← sup_inf_assoc_of_le _ le, (h.aux_lem_330 ha).sup_eq_top, top_inf_eq]

theorem aux_le_lem_4296 {x : aux_sym_6440 L} {B : ℝ} (hx : aux_sym_6440.AuxNs381 x B) (y : aux_sym_6440 L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  constructor
  · have := aux_sym_6440.aux_le_lem_6193 x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at this
  · refine aux_sym_6440.aux_le_lem_1601 (z := y.aux_sym_366 B) (fun a b => ?_) s
    rcases le_or_gt a B with le | lt
    · exact inf_le_right.trans (y.anti (by linarith))
    · rw [hx.high a lt, bot_inf_eq]
      exact bot_le

theorem aux_eq_lem_12471 {z z' w : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 z z') (hw : aux_sym_6440.aux_sym_9799 z w) (hk : aux_sym_6440.AuxNs5301 z z' w) : w = z' :=
  h.aux_lem_114 hk h.aux_lem_6816 ((aux_sym_7494 _ _).trans (hw.trans ((aux_sym_7494 _ _).trans h).symm))

theorem dist_eq_lem_84 {b b' z z' : aux_sym_6440 L} (hb : aux_sym_6440.aux_sym_9799 b b') (hz : aux_sym_6440.aux_sym_9799 z z') (h : aux_sym_6440.AuxNs5301 b b' z')
    (h' : aux_sym_6440.AuxNs5301 z z' b) : dist z' b' = dist z b := by
  have h₁ := (hb.aux_sym_6701 _).1 h
  have h₂ := (hz.aux_sym_6701 _).1 h'
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_lem, dist_lem, (dist_eq_lem_16 hb).1, (dist_eq_lem_16 hz).1, aux_sym_876 z b]
  rw [aux_sym_876 b z'] at h₂
  linarith

theorem eq_of_nnreal_lem_310 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : aux_sym_6440 L) : (k • x).aux_decl_133 (k * A) = k • x.aux_decl_133 A := by
  have pos : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  ext a
  rw [aux_sym_6440.aux_sym_10291 hk, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 hk]
  exact if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul, mul_neg]) rfl
    (if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul]) rfl rfl)
end Lattice

variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}

theorem AuxNs3912.aux_eq_lem_11726 (d : aux_sym_3844.AuxStruct334 M N) {x b z : M.F} (h : AuxNs3912 z b)
    (hx : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 b) ≤ aux_sym_6129 x b) : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 z) = aux_sym_6129 x z := by
  have law : aux_sym_6440.aux_decl_825 (d.aux_sym_4638 x) (d.aux_sym_4638 b) = aux_sym_6440.aux_decl_825 x b := aux_sym_6440.aux_eq_lem_3696 _ _ _ hx
  have aux_sym_11000 : aux_sym_6440.aux_decl_825 (d.aux_sym_4638 x) (d.aux_sym_4638 z) = aux_sym_6440.aux_decl_825 x z := aux_sym_6440.eq_of_measure_lem_10 _ _ fun s t => by
    rw [aux_sym_6440.aux_eq_lem_1601, d.aux_sym_1662, d.aux_sym_1662]
    rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
    · rw [d.aux_sym_6579, inf_top_eq, inf_top_eq]
      exact (d.aux_sym_6370 Unit _).symm
    · rw [d.aux_eq_lem_2362, inf_bot_eq, inf_bot_eq, aux_sym_7861.val_bot, aux_sym_7861.val_bot]
    · rw [← aux_sym_6440.aux_eq_lem_1601, ← law, aux_sym_6440.aux_eq_lem_1601, d.aux_sym_1662, d.aux_sym_1662]
  rw [aux_sym_6440.aux_sym_4277, aux_sym_6440.aux_sym_4277, aux_sym_11000]

theorem AuxNs3912.aux_sym_10573 (d : aux_sym_3844.AuxStruct334 M N) {b z : M.F} (h : AuxNs3912 z b) : AuxNs3912 (d.aux_sym_4638 z) (d.aux_sym_4638 b) := fun a => by
  rw [d.aux_sym_1662]
  rcases h a with e | e | ⟨r, e⟩ <;> rw [e]
  exacts [.inl (d.aux_sym_6579 Unit), .inr (.inl d.aux_eq_lem_2362), .inr (.inr ⟨r, rfl⟩)]

theorem aux_lem_2215 (d : aux_sym_3844.AuxStruct334 M N) {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') (e : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 x') ≤ aux_sym_6129 x x') :
    aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 x) (d.aux_sym_4638 x') :=
  aux_eq_zero_lem_249 (by rw [d.aux_eq_lem_13179, d.aux_eq_lem_13179, (dist_eq_lem_16 h).1]) (by rw [d.aux_eq_lem_13179, ← (dist_eq_lem_16 h).2.1]; exact e)

section AuxNs5559
variable {c : aux_sym_3844.AuxStruct334 M N} {V : M.F} {V' : N.F} (h : aux_sym_3844.AuxNs2751 c V V')
include h

theorem aux_lem_29265 {x x' : M.F} (ho : aux_sym_6440.aux_sym_9799 x x') (hk : aux_sym_6440.AuxNs5301 x x' V) : aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 x) (c.aux_sym_4638 x') ∧
    aux_sym_6440.AuxNs5301 (c.aux_sym_4638 x) (c.aux_sym_4638 x') (c.aux_sym_4638 V) ∧ aux_sym_6440.AuxNs5301 (c.aux_sym_4638 x) (c.aux_sym_4638 x') V' := by
  have zero : x ⊞₂ x' = 0 := ho
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 x) (c.aux_sym_4638 x') :=
    c.of_dist_lem_17 ho (h.aux_sym_6944 (by rw [zero, aux_eq_zero_lem_235, (ho.aux_sym_6701 _).1 hk]))
  have aux_sym_4773 := (aux_eq_lem_854 c aux_sym_2786 hk).1
  refine ⟨aux_sym_2786, aux_sym_4773, (aux_sym_2786.aux_sym_6701 _).2 ?_⟩
  have h₁ := (h.aux_sym_2786.aux_sym_6701 _).1 (h.aux_sym_10934 x)
  have h₂ := (h.aux_sym_2786.aux_sym_6701 _).1 (h.aux_sym_10934 x')
  have h₃ := (aux_sym_2786.aux_sym_6701 _).1 aux_sym_4773
  rw [aux_sym_876 V', aux_sym_876 V']
  rw [aux_sym_876 (c.aux_sym_4638 V), aux_sym_876 (c.aux_sym_4638 V)] at h₃
  linarith

theorem aux_eq_lem_10103 {W : M.F} (ho : aux_sym_6440.aux_sym_9799 V W) : c.aux_sym_4638 W = V' :=
  aux_eq_lem_12471 h.aux_sym_2786 (aux_lem_29265 h ho ho.aux_sym_5519).1 (h.aux_sym_10934 W)
end AuxNs5559

end aux_sym_4249.aux_sym_1256.AuxNs478
