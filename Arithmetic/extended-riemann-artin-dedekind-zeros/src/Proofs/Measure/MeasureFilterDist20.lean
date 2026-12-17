module

public import Proofs.Measure.MeasureFilterNnrealDefs2
public import Proofs.Measure.MeasurableMeasureIntegrableLe61
public import Proofs.Measure.MeasureIntegralFilterMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs478
open aux_sym_10020 AuxNs355

section Lattice
variable {L : Type*} [aux_sym_7861 L]

def AuxNs3912 (z b : aux_sym_6440 L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem of_nnreal_lem_341 (A : ℝ≥0) (x : aux_sym_6440 L) : AuxNs3912 (x.aux_decl_133 A) x := by
  intro a; rw [aux_sym_6440.aux_sym_7525]; split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem AuxNs3912.aux_sym_10934 {z b n n' : aux_sym_6440 L} (h : AuxNs3912 z b) (hn : aux_sym_6440.aux_sym_9799 n n')
    (hb : aux_sym_6440.AuxNs5301 n n' b) : aux_sym_6440.AuxNs5301 n n' z := by
  intro a; obtain ⟨k₀, k₁, -⟩ := hn.aux_subset_lem_98
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [k₁, k₀, hb t]

theorem aux_lem_27556 {z z' : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : aux_sym_6440.AuxNs6352 z z' A := by
  refine (h.aux_iff_lem_110 A).2 fun a ha => ?_
  have c := h.aux_lem_330 ha
  rcases hA a with l | l
  · rw [inf_eq_left.2 l, sup_eq_left.2 inf_le_left]
  rw [inf_eq_right.2 l]
  refine (AuxStruct315.aux_eq_lem_1841 (sup_le l inf_le_left) ?_).symm
  have m₁ := AuxStruct315.aux_sym_4634 (z.step a) (A ⊓ z'.step (-a))
  rw [← inf_assoc, inf_eq_left.2 l, c.inf_eq_bot, aux_sym_7861.val_bot] at m₁
  have m₂ := AuxStruct315.aux_sym_4634 (z.step a) (z'.step (-a))
  rw [c.sup_eq_top, c.inf_eq_bot, aux_sym_7861.val_bot] at m₂
  linarith [AuxStruct315.aux_sym_4634 A (z'.step (-a)), AuxStruct315.aux_sym_5520 (le_top : A ⊔ z'.step (-a) ≤ ⊤)]

theorem aux_le_lem_4296 {x : aux_sym_6440 L} {B : ℝ} (hx : aux_sym_6440.AuxNs381 x B) (y : aux_sym_6440 L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  refine ⟨?_, aux_sym_6440.aux_le_lem_1601 (z := y.aux_sym_366 B) (fun a b => ?_) s⟩
  · have e := aux_sym_6440.aux_le_lem_6193 x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at e
  rw [aux_sym_6440.aux_sym_3903]; rcases le_or_gt a B with l | l
  · exact inf_le_right.trans (y.anti (by linarith))
  · rw [hx.high a l, bot_inf_eq]; exact bot_le

theorem aux_eq_lem_12471 {z z' w : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 z z') (hw : aux_sym_6440.aux_sym_9799 z w) (hk : aux_sym_6440.AuxNs5301 z z' w) :
    w = z' := h.aux_lem_114 hk h.aux_lem_6816 (Eq.trans hw.symm (Eq.symm h.symm))

theorem dist_eq_lem_84 {b b' z z' : aux_sym_6440 L} (hb : aux_sym_6440.aux_sym_9799 b b') (hz : aux_sym_6440.aux_sym_9799 z z') (h : aux_sym_6440.AuxNs5301 b b' z')
    (h' : aux_sym_6440.AuxNs5301 z z' b) : dist z' b' = dist z b := by
  have e₁ := (hb.aux_sym_6701 z').1 h; have e₂ := (hz.aux_sym_6701 b).1 h'
  obtain ⟨n₁, -, -⟩ := dist_eq_lem_16 hb; obtain ⟨n₂, -, -⟩ := dist_eq_lem_16 hz
  simp only [aux_sym_6129, dist_comm b, n₁, n₂] at e₁ e₂
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

theorem eq_of_nnreal_lem_310 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : aux_sym_6440 L) :
    (k • x).aux_decl_133 (k * A) = k • x.aux_decl_133 A := by
  have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  refine aux_sym_6440.ext (funext fun a => ?_)
  simp only [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 hk, NNReal.coe_mul, div_le_iff₀ hk', neg_mul,
    mul_comm (A : ℝ)]
end Lattice

variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}

theorem AuxNs3912.aux_eq_lem_11726 (d : aux_sym_3844.AuxStruct334 M N) {x b z : M.F} (h : AuxNs3912 z b)
    (hx : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 b) ≤ aux_sym_6129 x b) : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 z) = aux_sym_6129 x z := by
  have l := aux_sym_6440.aux_eq_lem_3696 _ _ _ hx
  rw [aux_sym_6440.aux_sym_4277, aux_sym_6440.aux_sym_4277, aux_sym_6440.eq_of_measure_lem_10 x z (μ := aux_sym_6440.aux_decl_825 (d.aux_sym_4638 x) (d.aux_sym_4638 z)) fun s t => ?_]
  simp only [aux_sym_6440.aux_eq_lem_1601, aux_sym_3844.AuxStruct334.aux_sym_1662]; rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
  · simp only [d.aux_sym_6579, inf_top_eq]; exact d.aux_sym_6370 Unit _
  · simp only [d.aux_eq_lem_2362, inf_bot_eq, aux_sym_7861.val_bot]
  have := congrArg (fun μ : Measure (ℝ × ℝ) => μ.real (Set.Ici s ×ˢ Set.Ici r)) l
  simp only [aux_sym_6440.aux_eq_lem_1601] at this; exact this

theorem AuxNs3912.aux_sym_10573 (d : aux_sym_3844.AuxStruct334 M N) {b z : M.F} (h : AuxNs3912 z b) :
    AuxNs3912 (d.aux_sym_4638 z) (d.aux_sym_4638 b) := by
  intro a; simp only [aux_sym_3844.AuxStruct334.aux_sym_1662]; rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [.inl (d.aux_sym_6579 Unit), .inr (.inl d.aux_eq_lem_2362), .inr (.inr ⟨t, rfl⟩)]

theorem aux_lem_2215 (d : aux_sym_3844.AuxStruct334 M N) {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x')
    (e : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 x') ≤ aux_sym_6129 x x') : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 x) (d.aux_sym_4638 x') := by
  rw [aux_sym_6440.aux_sym_9799, ← aux_eq_lem_12456 d e, h, d.aux_eq_zero_lem_919]

section AuxNs5559
variable {c : aux_sym_3844.AuxStruct334 M N} {V : M.F} {V' : N.F} (h : aux_sym_3844.AuxNs2751 c V V')
include h

theorem aux_lem_29265 {x x' : M.F} (ho : aux_sym_6440.aux_sym_9799 x x') (hk : aux_sym_6440.AuxNs5301 x x' V) :
    aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 x) (c.aux_sym_4638 x') ∧ aux_sym_6440.AuxNs5301 (c.aux_sym_4638 x) (c.aux_sym_4638 x') (c.aux_sym_4638 V) ∧
      aux_sym_6440.AuxNs5301 (c.aux_sym_4638 x) (c.aux_sym_4638 x') V' := by
  have o : aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 x) (c.aux_sym_4638 x') := c.of_dist_lem_17 ho (h.aux_sym_6944 (by
    rw [show x ⊞₂ x' = 0 from ho, aux_eq_zero_lem_235, (ho.aux_sym_6701 V).1 hk]))
  have k := (aux_eq_lem_854 c o hk).1
  have e₁ := (h.aux_sym_2786.aux_sym_6701 _).1 (h.aux_sym_10934 x); have e₂ := (h.aux_sym_2786.aux_sym_6701 _).1 (h.aux_sym_10934 x')
  have e₃ := (o.aux_sym_6701 _).1 k
  refine ⟨o, k, (o.aux_sym_6701 _).2 ?_⟩
  rw [aux_sym_876 (c.aux_sym_4638 V), aux_sym_876 (c.aux_sym_4638 V)] at e₃; rw [aux_sym_876 V', aux_sym_876 V']; linarith

theorem aux_eq_lem_10103 {W : M.F} (ho : aux_sym_6440.aux_sym_9799 V W) : c.aux_sym_4638 W = V' :=
  aux_eq_lem_12471 h.aux_sym_2786 (aux_lem_29265 h ho ho.aux_sym_5519).1 (h.aux_sym_10934 W)
end AuxNs5559

end aux_sym_4249.aux_sym_1256.AuxNs478
