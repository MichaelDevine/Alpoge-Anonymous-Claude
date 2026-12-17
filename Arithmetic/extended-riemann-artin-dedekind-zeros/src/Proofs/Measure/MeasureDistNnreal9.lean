module

public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureMatrixTendstoMem3
public import Proofs.Measure.MeasureIntegrableIntegralEqZero8
public import Proofs.Measure.MeasureIntegrableIntegralEqZero9
public import Proofs.Measure.MeasurableMeasureIntegrableLe64

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs3464
open aux_sym_4249 MeasureTheory

theorem aux_lem_4055 {α ι : Type*} [Lattice α] {f g : ι → α} {A B : α} (hA : IsLUB (Set.range f) A)
    (hB : IsLUB (Set.range g) B) : IsLUB (Set.range fun i => f i ⊔ g i) (A ⊔ B) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact sup_le_sup (hA.1 ⟨i, rfl⟩) (hB.1 ⟨i, rfl⟩)
  · intro U hU
    have hf : U ∈ upperBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_left.trans (hU ⟨i, rfl⟩)
    have hg : U ∈ upperBounds (Set.range g) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_right.trans (hU ⟨i, rfl⟩)
    exact sup_le (hA.2 hf) (hB.2 hg)

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem aux_lem_12707 {a b : aux_sym_6440 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite) :
    (Set.range (a ⊔ b).step).Finite := by
  have hsub : Set.range (a ⊔ b).step ⊆
      (fun p : 𝔏 × 𝔏 => p.1 ⊔ p.2) '' (Set.range a.step ×ˢ Set.range b.step) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(a.step c, b.step c), ⟨⟨c, rfl⟩, ⟨c, rfl⟩⟩, rfl⟩
  exact ((ha.prod hb).image _).subset hsub

theorem aux_lem_3373 {b : aux_sym_6440 𝔏} (hb : (Set.range b.step).Finite) (r : ℝ) :
    (Set.range (b.aux_sym_366 r).step).Finite := by
  refine hb.subset ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨c - r, rfl⟩

theorem aux_eq_lem_9431 {a b : aux_sym_6440 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.aux_sym_2528 (a.step c ⊔ b.step c') = v.aux_sym_2528 (a.step c) ⊔ v.aux_sym_2528 (b.step c')) :
    (v.fld_2693 (a ⊔ b)).pt.1 = (v.fld_2693 a).pt.1 ⊔ (v.fld_2693 b).pt.1 := by
  have key : (fun β : ℝ => v.T.aux_sym_9569 (-β) (v.aux_sym_2528 ((a ⊔ b).step β))) =
      fun β => v.T.aux_sym_9569 (-β) (v.aux_sym_2528 (a.step β)) ⊔ v.T.aux_sym_9569 (-β) (v.aux_sym_2528 (b.step β)) := by
    funext β
    show v.T.aux_sym_9569 (-β) (v.aux_sym_2528 (a.step β ⊔ b.step β)) = _
    rw [hex, aux_sym_223.aux_eq_lem_4766 (T := v.T) _ (v.pure _).1 (v.pure _).1]
  have h1 := v.fld_791 (a ⊔ b) (aux_lem_12707 ha hb)
  rw [key] at h1
  exact h1.unique (aux_lem_4055 (v.fld_791 a ha) (v.fld_791 b hb))

theorem aux_eq_lem_2357 (a b : aux_sym_6440 𝔏) (r : ℝ) : aux_sym_6440.aux_sym_3447 a b r = (a ⊔ b.aux_sym_366 r).aux_sym_181 - (b.aux_sym_366 r).aux_sym_181 := by
  rw [aux_sym_6440.integral_lt_lem_2, aux_sym_6440.integral_lt_lem_2,
    ← integral_sub (aux_sym_6440.integrable_lt_lem _) (aux_sym_6440.integrable_lt_lem _)]
  unfold aux_sym_6440.aux_sym_3447
  congr 1
  funext c
  have e1 : (a ⊔ b.aux_sym_366 r).step c = a.step c ⊔ b.step (c - r) := rfl
  have e2 : (b.aux_sym_366 r).step c = b.step (c - r) := rfl
  rw [AuxStruct315.aux_eq_lem_12754, e1, e2]
  ring

theorem aux_eq_lem_2052 {a b : aux_sym_6440 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.aux_sym_2528 (a.step c ⊔ b.step c') = v.aux_sym_2528 (a.step c) ⊔ v.aux_sym_2528 (b.step c')) (r : ℝ) :
    AuxNs423.aux_sym_3447 (v.fld_2693 a) (v.fld_2693 b) r = (a ⊔ b.aux_sym_366 r).aux_sym_181 - (b.aux_sym_366 r).aux_sym_181 := by
  have h_step_45126 : AuxNs3889.shift r (v.fld_2693 b).pt = (v.fld_2693 (b.aux_sym_366 r)).pt := by
    apply Subtype.ext
    rw [v.aux_eq_lem_8442]
    show ((v.T.toAuxStruct262.shift r Unit) (v.fld_2693 b).pt).1 = _
    rw [v.T.fld_178 (-r) (v.fld_2693 b).pt, neg_neg]
  have hex' : ∀ c c', v.aux_sym_2528 (a.step c ⊔ (b.aux_sym_366 r).step c') =
      v.aux_sym_2528 (a.step c) ⊔ v.aux_sym_2528 ((b.aux_sym_366 r).step c') := fun c c' => hex c (c' - r)
  have hj : (v.fld_2693 a).pt ⊔ (v.fld_2693 (b.aux_sym_366 r)).pt = (v.fld_2693 (a ⊔ b.aux_sym_366 r)).pt := by
    apply Subtype.ext
    rw [aux_eq_lem_9431 v ha (aux_lem_3373 hb r) hex']
    rfl
  unfold AuxNs423.aux_sym_3447
  rw [h_step_45126, AuxStruct315.aux_eq_lem_12754, hj]
  show v.aux_sym_10069 (v.fld_2693 (a ⊔ b.aux_sym_366 r)) - v.aux_sym_10069 (v.fld_2693 (b.aux_sym_366 r)) = _
  rw [v.aux_eq_lem_679, v.aux_eq_lem_679]

theorem dist_eq_lem_157 {a b : aux_sym_6440 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.aux_sym_2528 (a.step c ⊔ b.step c') = v.aux_sym_2528 (a.step c) ⊔ v.aux_sym_2528 (b.step c')) :
    dist (v.fld_2693 a) (v.fld_2693 b) = dist a b := by
  have hex' : ∀ c c', v.aux_sym_2528 (b.step c ⊔ a.step c') = v.aux_sym_2528 (b.step c) ⊔ v.aux_sym_2528 (a.step c') := fun c c' => by
    rw [sup_comm, hex, sup_comm]
  rw [AuxNs423.integral_dist_eq_lem_3, aux_sym_6440.integral_dist_eq_lem_3]
  simp_rw [aux_eq_lem_2052 v ha hb hex, aux_eq_lem_2052 v hb ha hex', aux_eq_lem_2357]

end aux_sym_9833.AuxNs3464
