module
public import Proofs.Polynomial.PolyRingHomSubringEq2
public import Proofs.Polynomial.PolyRingHomSubringEq

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {R S : Type} [CommRing R] [CommRing S] {ψ φ : Type}

namespace AuxNs4206

variable (t : AuxNs4206 s ψ φ R) (c : AuxNs4972 s ψ φ)

theorem eq_of_ring_hom_lem_47 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.ringHomDef_94 f).ringHomDef_94 g = t.ringHomDef_94 (g.comp f) := by
  simp only [ringHomDef_94, AuxNs1848.eq_of_ring_hom_lem_47, aux_sym_10522.eq_of_ring_hom_lem_47, AuxNs484.eq_of_ring_hom_lem_47,
    RingHom.comp_apply]

theorem eq_of_ring_hom_lem_274 (f : R →+* S) (i : φ) : (t.ringHomDef_94 f).small c i = f (t.small c i) := by
  unfold small
  split_ifs <;> rfl

theorem eq_of_ring_hom_lem_74 (f : R →+* S) (i : φ) : (t.ringHomDef_94 f).auxDef_5467 c i = f (t.auxDef_5467 c i) := by
  unfold auxDef_5467
  split_ifs <;> rfl

theorem aux_lem_29128 (i : ψ ⊕ φ) : (t.aux_sym_69 c i).Finite := by
  rcases i with i | i
  · exact AuxNs484.aux_lem_29128 _ _ _ _
  · exact ((((t.classes.aux_lem_29128 _ _ i).union ((Set.toFinite _).image _)).union (Set.finite_range _)).union
      (Set.finite_range _)).insert _

theorem eq_of_ring_hom_lem_28 (f : R →+* S) (i : ψ ⊕ φ) : (t.ringHomDef_94 f).aux_sym_69 c i = f '' t.aux_sym_69 c i := by
  rcases i with i | i
  · exact AuxNs484.eq_of_ring_hom_lem_28 _ _ _ _ f
  · simp only [aux_sym_69, Set.image_insert_eq, Set.image_union, eq_of_ring_hom_lem_274]
    rw [← aux_sym_10522.eq_of_ring_hom_lem_28, ← Set.range_comp, ← Set.range_comp, Set.image_image]
    simp only [Function.comp_def, ← AuxNs1848.aux_eq_lem_9404]
    rfl

theorem eq_of_ring_hom_lem_431 (f : R →+* S) (i : ψ ⊕ φ) : (t.ringHomDef_94 f).aux_sym_199 c i = f (t.aux_sym_199 c i) := by
  rcases i with i | i
  · rfl
  · simp only [aux_sym_199, eq_of_ring_hom_lem_74, map_mul, map_pow]
    rfl

theorem subring_eq_lem_6 [Finite ψ] [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : AuxNs4206 s ψ φ A, t'.ringHomDef_94 A.subtype = t := by
  rcases t with ⟨b, k, P, u, v⟩
  obtain ⟨aux_sym_924, h_step_2853, hb⟩ := b.subring_eq_lem_6
  obtain ⟨h_step_27784, h_step_45489, hk⟩ := k.subring_eq_lem_6
  choose AuxNs6434 h_step_18094 hP using fun i => (P i).subring_eq_lem_6
  refine ⟨aux_sym_924 ∪ h_step_27784 ∪ (⋃ i, AuxNs6434 i) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => u x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => v x.1 x.2.1 x.2.2),
    (((h_step_2853.union h_step_45489).union (Set.finite_iUnion h_step_18094)).union (Set.finite_range _)).union (Set.finite_range _),
    fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (by simp [hx])
  obtain ⟨k', hk'⟩ := hk A fun x hx => hA (by simp [hx])
  choose P' hP' using fun i => hP i A fun x hx => hA (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hx⟩))))
  refine ⟨⟨b', k', P', fun x i j => ⟨u x i j, hA (Or.inl (Or.inr ⟨(x, i, j), rfl⟩))⟩,
    fun x i j => ⟨v x i j, hA (Or.inr ⟨(x, i, j), rfl⟩)⟩⟩, ?_⟩
  simp only [ringHomDef_94, hb', hk', hP']
  rfl

variable {t c}

theorem AuxNs5487.aux_eq_lem_7034 (h : t.AuxNs5487 c) (i : φ) : t.small c i * t.auxDef_5467 c i = 1 := by
  unfold small auxDef_5467
  split_ifs
  · exact h.base.fld_1939
  · rw [mul_comm]; exact h.base.fld_1939

theorem AuxNs5487.aux_lem_31943 (h : t.AuxNs5487 c) (i : ψ ⊕ φ) : IsUnit (t.aux_sym_199 c i) := by
  rcases i with i | i
  · exact IsUnit.of_mul_eq_one t.base.U (by rw [mul_comm]; exact h.base.fld_1939)
  · exact (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.aux_eq_lem_7034 i)).mul
      ((IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.base.fld_2027)).pow _)

theorem AuxNs5487.map (h : t.AuxNs5487 c) (f : R →+* S) : (t.ringHomDef_94 f).AuxNs5487 c where
  base := h.base.map f
  classes := h.classes.map h.base f
  pair i := (h.pair i).map f
  aux_sym_2450 i := by
    change f _ = f _ ^ _
    rw [h.aux_sym_2450, map_pow]
  fld_1550 i k hk := by
    change f _ = f _ ^ _
    rw [h.fld_1550 i k hk, map_pow]
  part i j k hjk := by
    rw [eq_of_ring_hom_lem_274, show (t.ringHomDef_94 f).base = t.base.ringHomDef_94 f from rfl, AuxNs1848.aux_eq_lem_16441,
      AuxNs1848.aux_eq_lem_16441]
    change (f _ - f _) * _ = _ * f _
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h.part i j k hjk]
  fld_1917 i j k hjk := by
    rw [eq_of_ring_hom_lem_274]
    change f _ * f _ = _
    rw [← map_mul, h.fld_1917 i j k hjk]

theorem AuxNs5487.of_ring_hom_lem_44 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : AuxNs2235 f) (h : ∀ o, (t.ringHomDef_94 (f o)).AuxNs5487 c) : t.AuxNs5487 c := by
  have hb : t.base.AuxNs5487 := AuxNs1848.AuxNs5487.of_ring_hom_lem_44 hf fun o => (h o).base
  refine ⟨hb, aux_sym_10522.AuxNs5487.of_ring_hom_lem_44 hf hb fun o => (h o).classes,
    fun i => AuxNs484.AuxNs5487.of_ring_hom_lem_44 hf fun o => (h o).pair i, fun i => hf.eq fun o => ?_,
    fun i k hk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_⟩
  · have := (h o).aux_sym_2450 i
    rw [map_pow]
    exact this
  · have := (h o).fld_1550 i k hk
    rw [map_pow]
    exact this
  · have := (h o).part i j k hjk
    rw [eq_of_ring_hom_lem_274, show (t.ringHomDef_94 (f o)).base = t.base.ringHomDef_94 (f o) from rfl, AuxNs1848.aux_eq_lem_16441,
      AuxNs1848.aux_eq_lem_16441] at this
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    exact this
  · have := (h o).fld_1917 i j k hjk
    rw [eq_of_ring_hom_lem_274] at this
    rw [map_mul]
    exact this

end AuxNs4206

end aux_sym_5167.aux_sym_3096
