module
public import Proofs.NumberField.NumberFieldPlaceMvpoly65
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule7
public import Proofs.IntermediateField.IntermediateFieldPolyPrime2
public import Proofs.NumberField.NumberFieldPolyLocalization
public import Proofs.NumberField.NumberFieldMvpolyPoly53

@[expose] public section

noncomputable section

open NumberField Module
open aux_sym_5167.aux_sym_349 (aux_sym_7133)

namespace aux_sym_5167.aux_sym_3096

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {J : Ω → ℝ} {d : ℕ} {s : AuxNs1294}
  {ψ φ : Type} [Finite ψ] [Finite φ]

theorem AuxNs1784.place_exp_le_of_finrank_lem_2 (h_step_50015 : numberFieldPlaceMvpolyDef_12) (hd : ∀ o, finrank ℚ (F o) = d) (aux_sym_5952 : ∀ o, 1 ≤ J o)
    (c : AuxNs6733 s φ) (t : AuxNs1784 s φ (AuxNs2579 F J))
    (ht : ∀ o, (t.ringHomDef_94 (AuxNs2579.aux_sym_42 o)).AuxNs5487 c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), aux_sym_7133 (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.ringHomDef_94 (AuxNs2579.aux_sym_42 o)).aux_sym_69 c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.ringHomDef_94 (AuxNs2579.aux_sym_42 o)).aux_sym_69 c (a v), v z ≤ Real.exp (ρ * J o)) →
      numberFieldPlaceLogDef_2 ((t.ringHomDef_94 (AuxNs2579.aux_sym_42 o)).aux_sym_199 c) a b < δ * J o := by
  obtain ⟨Z, aux_sym_5944, hlift⟩ := t.subring_eq_lem_6
  obtain ⟨t', h_step_7602⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := aux_lem_13280 aux_sym_5944
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (AuxNs2579.aux_sym_42 o).comp (Subring.closure Z).subtype
  have h_step_2030 : ∀ o, t.ringHomDef_94 (AuxNs2579.aux_sym_42 o) = t'.ringHomDef_94 (T o) := fun o => by
    rw [← h_step_7602, AuxNs1784.eq_of_ring_hom_lem_47]
  have h_step_35614 : t'.AuxNs5487 c :=
    AuxNs1784.AuxNs5487.of_ring_hom_lem_44 (AuxNs2579.ring_hom_lem_12.of_subring_lem_16 _) fun o => by
      rw [← h_step_2030]
      exact ht o
  obtain ⟨ρ, hρ, h_step_39170⟩ := place_exp_le_of_number_field_lem_2 h_step_50015 (t'.aux_lem_29128 c) h_step_35614.aux_lem_31943
    h_step_35614.aux_lem_30547 hd T (fun a => AuxNs2579.aux_iff_lem_47.1 a.1.2) aux_sym_5952 hδ
  refine ⟨ρ, hρ, fun o a b h_step_54600 hb ha => ?_⟩
  rw [h_step_2030] at hb ha ⊢
  have hm : (t'.ringHomDef_94 (T o)).aux_sym_199 c = fun f => T o (t'.aux_sym_199 c f) := funext (t'.eq_of_ring_hom_lem_431 c (T o))
  rw [hm]
  refine h_step_39170 o a b h_step_54600 (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [AuxNs1784.eq_of_ring_hom_lem_28]
    exact ⟨z, hz, rfl⟩
  · rw [AuxNs1784.eq_of_ring_hom_lem_28]
    exact ⟨z, hz, rfl⟩

theorem AuxNs4206.place_exp_le_of_finrank_lem_2 (h_step_50015 : numberFieldPlaceMvpolyDef_12) (hT : AuxStruct81) (hd : ∀ o, finrank ℚ (F o) = d)
    (aux_sym_5952 : ∀ o, 1 ≤ J o) (c : AuxNs4972 s ψ φ) (t : AuxNs4206 s ψ φ (AuxNs2579 F J))
    (ht : ∀ o, (t.ringHomDef_94 (AuxNs2579.aux_sym_42 o)).AuxNs5487 c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → ψ ⊕ φ) (b : FinitePlace (F o) → ψ ⊕ φ),
      aux_sym_7133 (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.ringHomDef_94 (AuxNs2579.aux_sym_42 o)).aux_sym_69 c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.ringHomDef_94 (AuxNs2579.aux_sym_42 o)).aux_sym_69 c (a v), v z ≤ Real.exp (ρ * J o)) →
      numberFieldPlaceLogDef_2 ((t.ringHomDef_94 (AuxNs2579.aux_sym_42 o)).aux_sym_199 c) a b < δ * J o := by
  obtain ⟨Z, aux_sym_5944, hlift⟩ := t.subring_eq_lem_6
  obtain ⟨t', h_step_7602⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := aux_lem_13280 aux_sym_5944
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (AuxNs2579.aux_sym_42 o).comp (Subring.closure Z).subtype
  have h_step_2030 : ∀ o, t.ringHomDef_94 (AuxNs2579.aux_sym_42 o) = t'.ringHomDef_94 (T o) := fun o => by
    rw [← h_step_7602, AuxNs4206.eq_of_ring_hom_lem_47]
  have h_step_35614 : t'.AuxNs5487 c :=
    AuxNs4206.AuxNs5487.of_ring_hom_lem_44 (AuxNs2579.ring_hom_lem_12.of_subring_lem_16 _) fun o => by
      rw [← h_step_2030]
      exact ht o
  obtain ⟨ρ, hρ, h_step_39170⟩ := place_exp_le_of_number_field_lem_2 h_step_50015 (t'.aux_lem_29128 c) h_step_35614.aux_lem_31943
    (h_step_35614.aux_lem_30547 hT) hd T (fun a => AuxNs2579.aux_iff_lem_47.1 a.1.2) aux_sym_5952 hδ
  refine ⟨ρ, hρ, fun o a b h_step_54600 hb ha => ?_⟩
  rw [h_step_2030] at hb ha ⊢
  have hm : (t'.ringHomDef_94 (T o)).aux_sym_199 c = fun f => T o (t'.aux_sym_199 c f) := funext (t'.eq_of_ring_hom_lem_431 c (T o))
  rw [hm]
  refine h_step_39170 o a b h_step_54600 (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [AuxNs4206.eq_of_ring_hom_lem_28]
    exact ⟨z, hz, rfl⟩
  · rw [AuxNs4206.eq_of_ring_hom_lem_28]
    exact ⟨z, hz, rfl⟩

end aux_sym_5167.aux_sym_3096
