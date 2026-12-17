module
public import Proofs.Polynomial.PolyRingHomSubringLt
public import Proofs.Polynomial.PolyRingHomFinset4

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {R S : Type} [CommRing R] [CommRing S] {φ : Type}

namespace aux_sym_10522

variable (t : aux_sym_10522 s φ R) (c : AuxStruct161 s φ) (b : AuxNs1848 s R)

theorem eq_of_ring_hom_lem_47 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.ringHomDef_94 f).ringHomDef_94 g = t.ringHomDef_94 (g.comp f) := by
  cases t
  simp only [ringHomDef_94, AuxNs1363.aux_eq_lem_195, RingHom.comp_apply]

theorem aux_lem_29128 (i : φ) : (t.aux_sym_69 c b i).Finite := by
  exact (Set.Finite.biUnion (Set.toFinite _) fun η _ => (t.table i η).aux_lem_17765).insert _

theorem eq_of_ring_hom_lem_28 (f : R →+* S) (i : φ) : (t.ringHomDef_94 f).aux_sym_69 c (b.ringHomDef_94 f) i = f '' t.aux_sym_69 c b i := by
  simp only [aux_sym_69, ringHomDef_94, AuxNs1848.ringHomDef_94, AuxNs1363.eq_of_ring_hom_lem_320, Set.image_insert_eq, Set.image_iUnion₂,
    map_pow]

theorem subring_eq_lem_6 [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : aux_sym_10522 s φ A, t'.ringHomDef_94 A.subtype = t := by
  refine ⟨(⋃ i, ⋃ η, (t.table i η).aux_decl_325) ∪ ⋃ i, Set.range (t.scale i),
    (Set.finite_iUnion fun i => Set.finite_iUnion fun η => (t.table i η).aux_lem_17765).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  choose table' h_step_5285 using fun i η => AuxNs1363.aux_eq_lem_14136 (A := A) (t := t.table i η)
    fun x hx => hA (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
  refine ⟨⟨fun i j => ⟨t.scale i j, hA (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩, table'⟩, ?_⟩
  cases t
  simp only [ringHomDef_94, h_step_5285, Subring.coe_subtype]

variable {t c b}

theorem AuxNs5487.map (hb : b.AuxNs5487) (h : t.AuxNs5487 c b) (f : R →+* S) :
    (t.ringHomDef_94 f).AuxNs5487 c (b.ringHomDef_94 f) := by
  intro i η hη
  have := (h i η hη).map (s.aux_lt_lem_867 η) (AuxNs1848.aux_lem_11303 hb.branch _ η) f
  rw [← AuxNs1848.aux_eq_lem_13408] at this
  exact this

theorem AuxNs5487.of_ring_hom_lem_44 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : AuxNs2235 f) (hb : b.AuxNs5487)
    (h : ∀ o, (t.ringHomDef_94 (f o)).AuxNs5487 c (b.ringHomDef_94 (f o))) : t.AuxNs5487 c b := by
  intro i η hη
  refine AuxNs1363.AuxNs545.of_ring_hom_lem_44 hf (s.aux_lt_lem_867 η) (AuxNs1848.aux_lem_11303 hb.branch _ η) fun o => ?_
  rw [← AuxNs1848.aux_eq_lem_13408]
  exact h o i η hη

end aux_sym_10522

namespace AuxNs1784

variable (t : AuxNs1784 s φ R) (c : AuxNs6733 s φ)

theorem eq_of_ring_hom_lem_47 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.ringHomDef_94 f).ringHomDef_94 g = t.ringHomDef_94 (g.comp f) := by
  cases t
  simp only [ringHomDef_94, AuxNs1848.eq_of_ring_hom_lem_47, aux_sym_10522.eq_of_ring_hom_lem_47, RingHom.comp_apply]

theorem aux_lem_29128 (i : φ) : (t.aux_sym_69 c i).Finite := by
  exact ((t.classes.aux_lem_29128 c.toAuxStruct161 t.base i).union (Set.finite_range _)).union (Set.finite_range _)

theorem eq_of_ring_hom_lem_28 (f : R →+* S) (i : φ) : (t.ringHomDef_94 f).aux_sym_69 c i = f '' t.aux_sym_69 c i := by
  simp only [aux_sym_69, Set.image_union, ← Set.range_comp]
  rw [show (t.ringHomDef_94 f).classes = t.classes.ringHomDef_94 f from rfl, show (t.ringHomDef_94 f).base = t.base.ringHomDef_94 f from rfl,
    aux_sym_10522.eq_of_ring_hom_lem_28]
  rfl

theorem eq_of_ring_hom_lem_431 (f : R →+* S) (i : φ) : (t.ringHomDef_94 f).aux_sym_199 c i = f (t.aux_sym_199 c i) := by
  simp only [aux_sym_199, ringHomDef_94, AuxNs1848.ringHomDef_94, map_mul, map_pow]

theorem subring_eq_lem_6 [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : AuxNs1784 s φ A, t'.ringHomDef_94 A.subtype = t := by
  obtain ⟨aux_sym_924, h_step_2853, hb⟩ := t.base.subring_eq_lem_6
  obtain ⟨aux_sym_1100, hZc, hc⟩ := t.classes.subring_eq_lem_6
  refine ⟨aux_sym_924 ∪ aux_sym_1100 ∪ (⋃ i, Set.range (t.θ i)) ∪ ⋃ i, Set.range (t.M i),
    ((h_step_2853.union hZc).union (Set.finite_iUnion fun i => Set.finite_range _)).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (Or.inl (Or.inl (Or.inl hx)))
  obtain ⟨c', hc'⟩ := hc A fun x hx => hA (Or.inl (Or.inl (Or.inr hx)))
  refine ⟨⟨b', c', fun i j => ⟨t.θ i j, hA (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩)))⟩,
    fun i j => ⟨t.M i j, hA (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩⟩, ?_⟩
  cases t
  simp only [ringHomDef_94, hb', hc', Subring.coe_subtype]

variable {t c}

theorem AuxNs5487.aux_lem_31943 (h : t.AuxNs5487 c) (i : φ) : IsUnit (t.aux_sym_199 c i) := by
  exact (IsUnit.of_mul_eq_one_right _ h.base.fld_1939).mul ((IsUnit.of_mul_eq_one_right _ h.base.fld_2027).pow _)

theorem AuxNs5487.map (h : t.AuxNs5487 c) (f : R →+* S) : (t.ringHomDef_94 f).AuxNs5487 c := by
  refine ⟨h.base.map f, h.classes.map h.base f, fun i => ?_, fun i a => ?_, fun i j hj hj' => ?_, fun i a => ?_⟩
  · simp only [ringHomDef_94, aux_sym_10522.ringHomDef_94, h.fld_1469, map_one]
  · simp only [ringHomDef_94, aux_sym_10522.ringHomDef_94, AuxNs1848.ringHomDef_94, ← map_mul, ← map_pow, h.fld_1056]
  · simp only [ringHomDef_94, aux_sym_10522.ringHomDef_94, AuxNs1848.ringHomDef_94, ← map_pow, h.fld_1550 i j hj hj']
  · have := congrArg f (h.dual i a)
    simp only [map_sum, map_mul, map_pow, apply_ite f, map_zero] at this
    simpa only [ringHomDef_94, aux_sym_10522.ringHomDef_94, AuxNs1848.ringHomDef_94, AuxNs1363.ringHomDef_94, coeff_map] using this

theorem AuxNs5487.of_ring_hom_lem_44 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : AuxNs2235 f) (h : ∀ o, (t.ringHomDef_94 (f o)).AuxNs5487 c) : t.AuxNs5487 c := by
  have hb : t.base.AuxNs5487 := AuxNs1848.AuxNs5487.of_ring_hom_lem_44 hf fun o => (h o).base
  refine ⟨hb, aux_sym_10522.AuxNs5487.of_ring_hom_lem_44 hf hb fun o => (h o).classes, fun i => hf.eq fun o => ?_,
    fun i a => hf.eq fun o => ?_, fun i j hj hj' => hf.eq fun o => ?_, fun i a => hf.eq fun o => ?_⟩
  · have := (h o).fld_1469 i
    simp only [ringHomDef_94, aux_sym_10522.ringHomDef_94] at this
    rw [this, map_one]
  · have := (h o).fld_1056 i a
    simp only [ringHomDef_94, aux_sym_10522.ringHomDef_94, AuxNs1848.ringHomDef_94, ← map_mul, ← map_pow] at this
    exact this
  · have := (h o).fld_1550 i j hj hj'
    simp only [ringHomDef_94, aux_sym_10522.ringHomDef_94, AuxNs1848.ringHomDef_94, ← map_pow] at this
    exact this
  · have := (h o).dual i a
    simp only [ringHomDef_94, aux_sym_10522.ringHomDef_94, AuxNs1848.ringHomDef_94, AuxNs1363.ringHomDef_94, coeff_map] at this
    simp only [map_sum, map_mul, map_pow, apply_ite (f o), map_zero]
    exact this

end AuxNs1784

end aux_sym_5167.aux_sym_3096
