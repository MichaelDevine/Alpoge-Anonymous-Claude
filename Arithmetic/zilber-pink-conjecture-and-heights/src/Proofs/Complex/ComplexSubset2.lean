import Mathlib
import Proofs.Scheme.SchemeDerivationMvpoly

set_option autoImplicit false

namespace aux_sym_2832.K.ComplexNs2

open aux_sym_9078

section Gen
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

theorem aux_sym_4359 {W : Set A} (h : F.aux_sym_223 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

theorem aux_lem_21911 {Y Z : Set A} (hY : F.aux_sym_223 X 𝓕 Y) (aux_sym_5944 : F.aux_sym_223 X 𝓕 Z) : F.aux_sym_223 X 𝓕 (Y ∩ Z) := by
  obtain ⟨T1, h1, rfl⟩ := hY
  obtain ⟨aux_sym_1183, h2, rfl⟩ := aux_sym_5944
  refine ⟨T1 ∪ aux_sym_1183, Set.union_subset h1 h2, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hx, ha⟩, -, hb⟩
    exact ⟨hx, fun f hf => hf.elim (ha f) (hb f)⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun f hf => h f (Or.inl hf)⟩, hx, fun f hf => h f (Or.inr hf)⟩

theorem aux_subset_lem_38 {W₁ W₂ : Set A} (h : W₁ ⊆ W₂) : F.aux_decl_20 X 𝓕 W₁ ⊆ F.aux_decl_20 X 𝓕 W₂ := by
  rintro n ⟨c, hc, hcs⟩
  exact ⟨c, hc, fun i => ⟨(hcs i).1, (hcs i).2.trans h⟩⟩

theorem aux_lem_403 {W : Set A} (hW : F.auxDef_14139 X 𝓕 W) : 0 ∈ F.aux_decl_20 X 𝓕 W :=
  ⟨fun _ => W, fun i j hij => absurd hij (by rw [Fin.lt_def]; have := i.2; have := j.2; omega), fun _ => ⟨hW, subset_rfl⟩⟩

theorem aux_sym_6367 {W₁ W₂ : Set A} (hb : BddAbove (F.aux_decl_20 X 𝓕 W₂)) (hW₁ : F.auxDef_14139 X 𝓕 W₁) (h : W₁ ⊆ W₂) :
    F.dim X 𝓕 W₁ ≤ F.dim X 𝓕 W₂ :=
  csSup_le_csSup hb ⟨0, aux_lem_403 hW₁⟩ (aux_subset_lem_38 h)

theorem aux_eq_lem_13040 {aux_sym_1043 : Set A → Prop} (hb : BddAbove (F.aux_decl_20 X 𝓕 X)) (aux_sym_4750 : ∀ S, aux_sym_1043 S → F.auxDef_14139 X 𝓕 S)
    {W S0 : Set A} (h : IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S0) :
    sInf {n | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ F.dim X 𝓕 S = n} = F.dim X 𝓕 S0 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S0, h.1.1, h.1.2, rfl⟩
  · refine le_csInf ⟨F.dim X 𝓕 S0, S0, h.1.1, h.1.2, rfl⟩ ?_
    rintro n ⟨S, hS, h_step_18403, rfl⟩
    exact aux_sym_6367 (hb.mono (aux_subset_lem_38 (aux_sym_4359 (aux_sym_4750 S hS).1))) (aux_sym_4750 S0 h.1.1) (h.2 ⟨hS, h_step_18403⟩)

end Gen

structure AuxNs327 {A A' : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (X' : Set A') (𝓕' : Set (A' → ℂ)) (φ : Set A → Set A') :
    Prop where
  U : ∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁
  e : φ ∅ = ∅
  B : Set.BijOn φ {W | F.aux_sym_223 X 𝓕 W} {W' | F.aux_sym_223 X' 𝓕' W' ∧ W' ⊆ φ X}
  Uc : ∀ W W₁, F.aux_sym_223 X 𝓕 W → F.aux_sym_223 X 𝓕 W₁ → F.aux_sym_223 X 𝓕 (W ∪ W₁)
  c0 : F.aux_sym_223 X 𝓕 ∅
  aux_sym_8599 : F.aux_sym_223 X 𝓕 X

section Iso
variable {A A' : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {X' : Set A'} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'}
  (h : AuxNs327 X 𝓕 X' 𝓕' φ)
include h

theorem mono {W W₁ : Set A} (hs : W ⊆ W₁) : φ W ⊆ φ W₁ := by
  have e := h.U W W₁
  rw [Set.union_eq_right.2 hs] at e
  rw [e]
  exact Set.subset_union_left

theorem aux_sym_169 {W W₁ : Set A} (hW : F.aux_sym_223 X 𝓕 W) (hW₁ : F.aux_sym_223 X 𝓕 W₁) (hs : φ W ⊆ φ W₁) : W ⊆ W₁ := by
  have e : φ (W ∪ W₁) = φ W₁ := by rw [h.U, Set.union_eq_right.2 hs]
  have e2 : W ∪ W₁ = W₁ := h.B.injOn (h.Uc W W₁ hW hW₁) hW₁ e
  rw [← e2]
  exact Set.subset_union_left

theorem aux_sym_10564 {W W₁ : Set A} (hW : F.aux_sym_223 X 𝓕 W) (hW₁ : F.aux_sym_223 X 𝓕 W₁) : W ⊂ W₁ ↔ φ W ⊂ φ W₁ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mono h h1, fun h3 => h2 (aux_sym_169 h hW₁ hW h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨aux_sym_169 h hW hW₁ h1, fun h3 => h2 (mono h h3)⟩

theorem aux_sym_4418 {W : Set A} (hW : F.aux_sym_223 X 𝓕 W) : F.aux_sym_223 X' 𝓕' (φ W) ∧ φ W ⊆ φ X := h.B.mapsTo hW

theorem aux_lem_245 {W' : Set A'} (hW' : F.aux_sym_223 X' 𝓕' W') (hs : W' ⊆ φ X) : ∃ W, F.aux_sym_223 X 𝓕 W ∧ φ W = W' := by
  obtain ⟨W, hW, e⟩ := h.B.surjOn ⟨hW', hs⟩
  exact ⟨W, hW, e⟩

theorem aux_iff_lem_6 {W : Set A} (hW : F.aux_sym_223 X 𝓕 W) : W.Nonempty ↔ (φ W).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not]
  constructor
  · rintro rfl
    exact h.e
  · intro e
    rw [← h.e] at e
    exact h.B.injOn hW h.c0 e

theorem aux_iff_lem_26 {W : Set A} (hW : F.aux_sym_223 X 𝓕 W) : F.auxDef_14139 X 𝓕 W ↔ F.auxDef_14139 X' 𝓕' (φ W) := by
  constructor
  · rintro ⟨-, aux_sym_8036, hirr⟩
    refine ⟨(aux_sym_4418 h hW).1, (aux_iff_lem_6 h hW).1 aux_sym_8036, fun Y' Z' hY' hZ' hs => ?_⟩
    have h_step_43411 := (aux_sym_4418 h h.aux_sym_8599).1
    obtain ⟨Y, hY, h_step_20093⟩ := aux_lem_245 h (aux_lem_21911 hY' h_step_43411) Set.inter_subset_right
    obtain ⟨Z, aux_sym_5944, h_step_49927⟩ := aux_lem_245 h (aux_lem_21911 hZ' h_step_43411) Set.inter_subset_right
    have h_step_50407 : φ W ⊆ φ X := (aux_sym_4418 h hW).2
    have h1 : φ W ⊆ φ (Y ∪ Z) := by
      rw [h.U, h_step_20093, h_step_49927]
      intro a ha
      rcases hs ha with h' | h'
      · exact Or.inl ⟨h', h_step_50407 ha⟩
      · exact Or.inr ⟨h', h_step_50407 ha⟩
    rcases hirr Y Z hY aux_sym_5944 (aux_sym_169 h hW (h.Uc Y Z hY aux_sym_5944) h1) with h3 | h3
    · left
      exact (mono h h3).trans (h_step_20093 ▸ Set.inter_subset_left)
    · right
      exact (mono h h3).trans (h_step_49927 ▸ Set.inter_subset_left)
  · rintro ⟨-, aux_sym_8036, hirr⟩
    refine ⟨hW, (aux_iff_lem_6 h hW).2 aux_sym_8036, fun Y Z hY aux_sym_5944 hs => ?_⟩
    have h1 := mono h hs
    rw [h.U] at h1
    rcases hirr (φ Y) (φ Z) (aux_sym_4418 h hY).1 (aux_sym_4418 h aux_sym_5944).1 h1 with h3 | h3
    · exact Or.inl (aux_sym_169 h hW hY h3)
    · exact Or.inr (aux_sym_169 h hW aux_sym_5944 h3)

theorem aux_eq_lem_6168 {W : Set A} (hW : F.aux_sym_223 X 𝓕 W) : F.aux_decl_20 X 𝓕 W = F.aux_decl_20 X' 𝓕' (φ W) := by
  ext n
  constructor
  · rintro ⟨c, hc, hcs⟩
    refine ⟨φ ∘ c, fun i j hij => ?_, fun i => ⟨(aux_iff_lem_26 h (hcs i).1.1).1 (hcs i).1, mono h (hcs i).2⟩⟩
    exact (aux_sym_10564 h (hcs i).1.1 (hcs j).1.1).1 (hc hij)
  · rintro ⟨c', hc', hcs'⟩
    have hd : ∀ i, ∃ D, F.aux_sym_223 X 𝓕 D ∧ φ D = c' i := fun i =>
      aux_lem_245 h (hcs' i).1.1 ((hcs' i).2.trans (aux_sym_4418 h hW).2)
    choose d hdc hde using hd
    refine ⟨d, fun i j hij => (aux_sym_10564 h (hdc i) (hdc j)).2 (by rw [hde, hde]; exact hc' hij), fun i =>
      ⟨(aux_iff_lem_26 h (hdc i)).2 (by rw [hde]; exact (hcs' i).1), aux_sym_169 h (hdc i) hW (by rw [hde]; exact (hcs' i).2)⟩⟩

theorem aux_lem_552 {W : Set A} (hW : F.aux_sym_223 X 𝓕 W) : F.dim X 𝓕 W = F.dim X' 𝓕' (φ W) := by
  unfold F.dim
  rw [aux_eq_lem_6168 h hW]

end Iso

theorem aux_sym_10015 : aux_sym_2832.auxDef_13267 := by
  intro A A' X 𝓕 aux_sym_1043 X' 𝓕' h_step_11405 φ hN' hS' h_step_38412 hU h0 hB hUc h_step_28244 h_step_15739
  classical
  have h_step_18364 : F.aux_sym_223 X 𝓕 X := ((h_step_15739 X).1 h_step_38412).1
  have h : AuxNs327 X 𝓕 X' 𝓕' φ := ⟨hU, h0, hB, hUc, h_step_28244, h_step_18364⟩
  have h_step_11945 : h_step_11405 (φ X) := ((h_step_15739 X).1 h_step_38412).2
  have aux_sym_4750 : ∀ S, aux_sym_1043 S → F.auxDef_14139 X 𝓕 S := fun S hS =>
    (aux_iff_lem_26 h ((h_step_15739 S).1 hS).1).2 (hS'.1 _ ((h_step_15739 S).1 hS).2)
  have h_step_26215 : ∀ W, F.auxDef_14139 X 𝓕 W → ∃ S0, IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S0 ∧
      IsLeast {S' | h_step_11405 S' ∧ φ W ⊆ S'} (φ S0) ∧ F.aux_sym_223 X 𝓕 S0 := by
    intro W hW
    obtain ⟨S', h_step_8283⟩ := hS'.2 (φ W) ((aux_iff_lem_26 h hW.1).1 hW)
    have h_step_3884 : S' ⊆ φ X := h_step_8283.2 ⟨h_step_11945, mono h (aux_sym_4359 hW.1)⟩
    obtain ⟨S0, h_step_18589, h_step_50805⟩ := aux_lem_245 h (hS'.1 S' h_step_8283.1.1).1 h_step_3884
    have hS0 : aux_sym_1043 S0 := (h_step_15739 S0).2 ⟨h_step_18589, h_step_50805 ▸ h_step_8283.1.1⟩
    refine ⟨S0, ⟨⟨hS0, aux_sym_169 h hW.1 h_step_18589 (h_step_50805 ▸ h_step_8283.1.2)⟩, ?_⟩, h_step_50805 ▸ h_step_8283, h_step_18589⟩
    rintro S ⟨hS, h_step_18403⟩
    have hSc := ((h_step_15739 S).1 hS).1
    exact aux_sym_169 h h_step_18589 hSc (h_step_50805 ▸ h_step_8283.2 ⟨((h_step_15739 S).1 hS).2, mono h h_step_18403⟩)
  have hbdd : BddAbove (F.aux_decl_20 X 𝓕 X) := by
    rw [aux_eq_lem_6168 h h_step_18364]
    exact hN'.bdd.mono (aux_subset_lem_38 (aux_sym_4359 (aux_sym_4418 h h_step_18364).1))
  have hN : F.AuxStruct322 X 𝓕 := by
    refine ⟨h_step_28244, hUc, fun 𝒞 aux_sym_8036 aux_sym_446 => ?_, hbdd⟩
    obtain ⟨Y', hY'⟩ := hN'.wf (φ '' 𝒞) (aux_sym_8036.image φ) (by rintro _ ⟨Y, hY, rfl⟩; exact (aux_sym_4418 h (aux_sym_446 Y hY)).1)
    obtain ⟨⟨Y, hY, rfl⟩, aux_sym_2099⟩ := hY'
    exact ⟨Y, hY, fun Z aux_sym_5944 h_step_36932 => aux_sym_169 h (aux_sym_446 Y hY) (aux_sym_446 Z aux_sym_5944) (aux_sym_2099 ⟨Z, aux_sym_5944, rfl⟩ (mono h h_step_36932))⟩
  have h_step_45035 : ∀ W, F.auxDef_14139 X 𝓕 W → F.aux_sym_3781 X 𝓕 aux_sym_1043 W = F.aux_sym_3781 X' 𝓕' h_step_11405 (φ W) := by
    intro W hW
    obtain ⟨S0, hl, hl', h_step_18589⟩ := h_step_26215 W hW
    unfold F.aux_sym_3781
    rw [aux_eq_lem_13040 hbdd aux_sym_4750 hl, aux_eq_lem_13040 hN'.bdd hS'.1 hl', aux_lem_552 h h_step_18589, aux_lem_552 h hW.1]
  refine ⟨hN, ⟨aux_sym_4750, fun W hW => (h_step_26215 W hW).elim fun S0 hS0 => ⟨S0, hS0.1⟩⟩, aux_eq_lem_6168 h h_step_18364, fun h_step_45595 V hV => ?_⟩
  have h_step_30377 : ∀ W, F.auxDef_1201 X 𝓕 aux_sym_1043 V W → F.auxDef_1201 X' 𝓕' h_step_11405 (φ V) (φ W) := by
    rintro W ⟨hW, hWV, hmax⟩
    refine ⟨(aux_iff_lem_26 h hW.1).1 hW, mono h hWV, fun W'' h_step_36139 hlt hle => ?_⟩
    obtain ⟨W₂, h_step_51730, rfl⟩ := aux_lem_245 h h_step_36139.1 (hle.trans (aux_sym_4418 h hV.1).2)
    have hW₂ := (aux_iff_lem_26 h h_step_51730).2 h_step_36139
    have := hmax W₂ hW₂ ((aux_sym_10564 h hW.1 h_step_51730).2 hlt) (aux_sym_169 h h_step_51730 hV.1 hle)
    rwa [h_step_45035 W hW, h_step_45035 W₂ hW₂] at this
  refine Set.Finite.of_finite_image (f := φ) ((h_step_45595 (φ V) ((aux_iff_lem_26 h hV.1).1 hV) (aux_sym_4418 h hV.1).2).subset ?_) ?_
  · rintro _ ⟨W, hW, rfl⟩
    exact h_step_30377 W hW
  · intro W hW W₁ hW₁ e
    exact h.B.injOn hW.1.1 hW₁.1.1 e

end aux_sym_2832.K.ComplexNs2
