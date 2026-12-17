import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs2653

theorem aux_lem_149 {k K : Type} [Field k] [Field K] [Algebra k K] (h : auxDef_145 k K)
    (P : ValuationSubring K) (hP : P ∈ aux_sym_7738 k K) : P ≠ ⊤ := by
  obtain ⟨t, ht, -⟩ := h
  rintro rfl
  obtain ⟨c, hc⟩ := hP.2 t (ValuationSubring.mem_top t)
  have h0 : t - algebraMap k K c = 0 := by
    by_contra aux_sym_8036
    have hu : IsUnit
        (⟨t - algebraMap k K c, ValuationSubring.mem_top _⟩ : (⊤ : ValuationSubring K)) :=
      isUnit_iff_exists_inv.2 ⟨⟨(t - algebraMap k K c)⁻¹, ValuationSubring.mem_top _⟩,
        Subtype.ext (mul_inv_cancel₀ aux_sym_8036)⟩
    have h1 := ((⊤ : ValuationSubring K).valuation_eq_one_iff _).1 hu
    exact (ne_of_lt hc) h1
  rw [sub_eq_zero] at h0
  exact ht (h0 ▸ isAlgebraic_algebraMap c)

theorem aux_eq_lem_154 {K : Type} [Field K] (P Q : ValuationSubring K) (hQ : Q ≠ ⊤)
    (hP : P ≠ ⊤ → IsCoatom P) (hle : P ≤ Q) : P = Q := by
  by_cases htop : P = ⊤
  · rw [htop] at hle
    exact absurd (top_le_iff.1 hle) hQ
  · by_contra aux_sym_8036
    exact hQ ((hP htop).2 Q (lt_of_le_of_ne hle aux_sym_8036))

end AuxNs2653

theorem aux_lem_16930 : auxDef_7401 := by
  intro hPl h_step_32314 h_step_6888 h_step_36402 h_step_50180 F _ _ C
  obtain ⟨e, he⟩ := h_step_50180 F C
  obtain ⟨h_step_28077, e', aux_sym_7719⟩ := h_step_36402 F C
  obtain ⟨-, -, -, hW⟩ := hPl F C.field h_step_28077
  have aux_sym_8036 : ∀ x : C.AuxStruct13, (e x).1 ≠ ⊤ := fun x => AuxNs2653.aux_lem_149 h_step_28077 _ (e x).2
  have h_step_12597 : ∀ (x : C.AuxStruct13) (f : C.field), f ∈ (e x).1 ↔ f ∈ aux_sym_5398 x.aux_decl_415 := by
    intro x f
    rw [← he x, ValuationSubring.mem_toSubring]
  refine ⟨fun x => ?_, fun j hj => ?_, fun x => ?_⟩
  · obtain ⟨j, hj1, hj2⟩ := (h_step_32314 F C.field).1 (e x).1 (e x).2 ((hW _ (e x).2.1).1 (aux_sym_8036 x)).1
    exact ⟨j, hj1, fun f => (hj2 f).trans (h_step_12597 x f)⟩
  · obtain ⟨P, hP, hj2⟩ := (h_step_32314 F C.field).2 j
    refine ⟨e.symm ⟨P, hP⟩, hj, fun f => (hj2 f).trans ?_⟩
    have := h_step_12597 (e.symm ⟨P, hP⟩) f
    rwa [Equiv.apply_symm_apply] at this
  · set y := x.aux_decl_415 with h_step_11123
    have hy : (e' y).1 = (e x).1 :=
      ValuationSubring.toSubring_injective ((aux_sym_7719 y).1.trans (he x).symm)
    obtain ⟨hclosed, hgen⟩ := (aux_sym_7719 y).2 (hy ▸ aux_sym_8036 x)
    let U : C.X.Opens := ⟨{y}ᶜ, hclosed.isOpen_compl⟩
    refine ⟨U, rfl, fun j hj => ?_⟩
    have hgU : genericPoint C.X ∈ U := by
      show genericPoint C.X ∈ ({y}ᶜ : Set C.X)
      exact fun h => hgen (Set.mem_singleton_iff.1 h).symm
    obtain ⟨hconst, h_step_6366, -⟩ := h_step_6888 F C.X C.hom U hgU
    have h_step_52772 : ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        ((∃ w ∈ P, (j w).order < 0) ↔ P ≠ (e x).1) := by
      intro P hP
      constructor
      · rintro ⟨w, hw, hlt⟩ rfl
        exact absurd ((hj.2 w).2 ((h_step_12597 x w).1 hw)) (not_le.2 hlt)
      · intro hPx
        by_contra hno
        simp only [not_exists, not_and, not_lt] at hno
        refine hPx (AuxNs2653.aux_eq_lem_154 P _ (aux_sym_8036 x) (fun h => ((hW P hP).1 h).2) ?_)
        intro w hw
        exact (h_step_12597 x w).2 ((hj.2 w).1 (hno w hw))
    have hcoe : ∀ f, f ∈ aux_decl_58 U ↔ ∀ P : ValuationSubring C.field,
        (∀ a, algebraMap F C.field a ∈ P) → (∃ w ∈ P, (j w).order < 0) → f ∈ P := by
      intro f
      rw [h_step_6366]
      constructor
      · intro hf P hP h_step_38512
        have hz : e'.symm ⟨P, hP⟩ ∈ U := by
          show e'.symm ⟨P, hP⟩ ∈ ({y}ᶜ : Set C.X)
          intro h
          rw [Set.mem_singleton_iff] at h
          apply (h_step_52772 P hP).1 h_step_38512
          have := congrArg (fun z => (e' z).1) h
          simpa [hy] using this
        have := hf _ hz
        rw [← (aux_sym_7719 (e'.symm ⟨P, hP⟩)).1, Equiv.apply_symm_apply] at this
        exact (ValuationSubring.mem_toSubring _ _).1 this
      · intro hf z hz
        rw [← (aux_sym_7719 z).1, ValuationSubring.mem_toSubring]
        refine hf _ (e' z).2 ((h_step_52772 _ (e' z).2).2 ?_)
        intro h
        apply hz
        show z ∈ ({y} : Set C.X)
        rw [Set.mem_singleton_iff]
        exact e'.injective (Subtype.ext (h.trans hy.symm))
    let T : Subalgebra F C.field :=
      { carrier := aux_decl_58 U
        mul_mem' := fun {a b} ha hb =>
          (h_step_6366 _).2 fun z hz => mul_mem ((h_step_6366 a).1 ha z hz) ((h_step_6366 b).1 hb z hz)
        one_mem' := (h_step_6366 _).2 fun z _ => one_mem _
        add_mem' := fun {a b} ha hb =>
          (h_step_6366 _).2 fun z hz => add_mem ((h_step_6366 a).1 ha z hz) ((h_step_6366 b).1 hb z hz)
        zero_mem' := (h_step_6366 _).2 fun z _ => zero_mem _
        algebraMap_mem' := fun r => hconst r }
    have h_step_10179 : {f | ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        (∃ y ∈ P, (j y).order < 0) → f ∈ P} = (T : Set C.field) :=
      Set.ext fun f => (hcoe f).symm
    unfold regularOff_2
    rw [h_step_10179, Algebra.adjoin_image, Algebra.adjoin_eq, Subalgebra.coe_map]
    rfl

end aux_sym_5167.AuxNs2369
