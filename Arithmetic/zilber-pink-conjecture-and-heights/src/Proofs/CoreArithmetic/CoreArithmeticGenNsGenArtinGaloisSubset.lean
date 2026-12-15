import Mathlib
import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2

set_option autoImplicit false

namespace OptimalSubvarieties.K.CoreArithmeticGenNs

open MatrixLinearNs2372

section Gen
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

theorem artin_galois_subset_lem_16 {W : Set A} (h : F.Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

theorem core_arithmetic_eq_lem_16886 {Y Z : Set A} (hY : F.Closed2 X 𝓕 Y) (IsConvexMeasureExistsPred82 : F.Closed2 X 𝓕 Z) : F.Closed2 X 𝓕 (Y ∩ Z) := by
  obtain ⟨T1, h1, rfl⟩ := hY
  obtain ⟨MatrixLinearNs352, h2, rfl⟩ := IsConvexMeasureExistsPred82
  refine ⟨T1 ∪ MatrixLinearNs352, Set.union_subset h1 h2, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hx, ha⟩, -, hb⟩
    exact ⟨hx, fun f hf => hf.elim (ha f) (hb f)⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun f hf => h f (Or.inl hf)⟩, hx, fun f hf => h f (Or.inr hf)⟩

theorem core_arithmetic_le_lem_1262 {W₁ W₂ : Set A} (h : W₁ ⊆ W₂) : F.chains_2 X 𝓕 W₁ ⊆ F.chains_2 X 𝓕 W₂ := by
  rintro n ⟨c, hc, hcs⟩
  exact ⟨c, hc, fun i => ⟨(hcs i).1, (hcs i).2.trans h⟩⟩

theorem abs_mem_lem_8 {W : Set A} (hW : F.Subvariety X 𝓕 W) : 0 ∈ F.chains_2 X 𝓕 W :=
  ⟨fun _ => W, fun i j hij => absurd hij (by rw [Fin.lt_def]; have := i.2; have := j.2; omega), fun _ => ⟨hW, subset_rfl⟩⟩

theorem core_arithmetic_le_lem_3934 {W₁ W₂ : Set A} (hb : BddAbove (F.chains_2 X 𝓕 W₂)) (hW₁ : F.Subvariety X 𝓕 W₁) (h : W₁ ⊆ W₂) :
    F.dim X 𝓕 W₁ ≤ F.dim X 𝓕 W₂ :=
  csSup_le_csSup hb ⟨0, abs_mem_lem_8 hW₁⟩ (core_arithmetic_le_lem_1262 h)

theorem abs_exists_lem_448 {PolynomialRingsNs272 : Set A → Prop} (hb : BddAbove (F.chains_2 X 𝓕 X)) (artin_galois_eq_lem_4258 : ∀ S, PolynomialRingsNs272 S → F.Subvariety X 𝓕 S)
    {W S0 : Set A} (h : IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S0) :
    sInf {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ F.dim X 𝓕 S = n} = F.dim X 𝓕 S0 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S0, h.1.1, h.1.2, rfl⟩
  · refine le_csInf ⟨F.dim X 𝓕 S0, S0, h.1.1, h.1.2, rfl⟩ ?_
    rintro n ⟨S, hS, h_step_hyp_20798, rfl⟩
    exact core_arithmetic_le_lem_3934 (hb.mono (core_arithmetic_le_lem_1262 (artin_galois_subset_lem_16 (artin_galois_eq_lem_4258 S hS).1))) (artin_galois_eq_lem_4258 S0 h.1.1) (h.2 ⟨hS, h_step_hyp_20798⟩)

end Gen

structure MatrixLinearNs104 {A A' : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (X' : Set A') (𝓕' : Set (A' → ℂ)) (φ : Set A → Set A') :
    Prop where
  U : ∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁
  e : φ ∅ = ∅
  B : Set.BijOn φ {W | F.Closed2 X 𝓕 W} {W' | F.Closed2 X' 𝓕' W' ∧ W' ⊆ φ X}
  Uc : ∀ W W₁, F.Closed2 X 𝓕 W → F.Closed2 X 𝓕 W₁ → F.Closed2 X 𝓕 (W ∪ W₁)
  c0 : F.Closed2 X 𝓕 ∅
  mvpoly_poly_coeff_le_lem_128 : F.Closed2 X 𝓕 X

section Iso
variable {A A' : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {X' : Set A'} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'}
  (h : MatrixLinearNs104 X 𝓕 X' 𝓕' φ)
include h

theorem mono {W W₁ : Set A} (hs : W ⊆ W₁) : φ W ⊆ φ W₁ := by
  have e := h.U W W₁
  rw [Set.union_eq_right.2 hs] at e
  rw [e]
  exact Set.subset_union_left

theorem core_arithmetic_eq_lem_114 {W W₁ : Set A} (hW : F.Closed2 X 𝓕 W) (hW₁ : F.Closed2 X 𝓕 W₁) (hs : φ W ⊆ φ W₁) : W ⊆ W₁ := by
  have e : φ (W ∪ W₁) = φ W₁ := by rw [h.U, Set.union_eq_right.2 hs]
  have e2 : W ∪ W₁ = W₁ := h.B.injOn (h.Uc W W₁ hW hW₁) hW₁ e
  rw [← e2]
  exact Set.subset_union_left

theorem core_arithmetic_iff_lem_1016 {W W₁ : Set A} (hW : F.Closed2 X 𝓕 W) (hW₁ : F.Closed2 X 𝓕 W₁) : W ⊂ W₁ ↔ φ W ⊂ φ W₁ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mono h h1, fun h3 => h2 (core_arithmetic_eq_lem_114 h hW₁ hW h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨core_arithmetic_eq_lem_114 h hW hW₁ h1, fun h3 => h2 (mono h h3)⟩

theorem IsAbsExistsPred156 {W : Set A} (hW : F.Closed2 X 𝓕 W) : F.Closed2 X' 𝓕' (φ W) ∧ φ W ⊆ φ X := h.B.mapsTo hW

theorem surj_eq_lem {W' : Set A'} (hW' : F.Closed2 X' 𝓕' W') (hs : W' ⊆ φ X) : ∃ W, F.Closed2 X 𝓕 W ∧ φ W = W' := by
  obtain ⟨W, hW, e⟩ := h.B.surjOn ⟨hW', hs⟩
  exact ⟨W, hW, e⟩

theorem mvpoly_poly_iff_lem {W : Set A} (hW : F.Closed2 X 𝓕 W) : W.Nonempty ↔ (φ W).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not]
  constructor
  · rintro rfl
    exact h.e
  · intro e
    rw [← h.e] at e
    exact h.B.injOn hW h.c0 e

theorem core_arithmetic_iff_lem_10 {W : Set A} (hW : F.Closed2 X 𝓕 W) : F.Subvariety X 𝓕 W ↔ F.Subvariety X' 𝓕' (φ W) := by
  constructor
  · rintro ⟨-, coeff_ne_zero_of_val_lem, hirr⟩
    refine ⟨(IsAbsExistsPred156 h hW).1, (mvpoly_poly_iff_lem h hW).1 coeff_ne_zero_of_val_lem, fun Y' Z' hY' hZ' hs => ?_⟩
    have h_eq_hyp_7576 := (IsAbsExistsPred156 h h.mvpoly_poly_coeff_le_lem_128).1
    obtain ⟨Y, hY, h_diff_on_diff_hyp_14⟩ := surj_eq_lem h (core_arithmetic_eq_lem_16886 hY' h_eq_hyp_7576) Set.inter_subset_right
    obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_56416⟩ := surj_eq_lem h (core_arithmetic_eq_lem_16886 hZ' h_eq_hyp_7576) Set.inter_subset_right
    have h_eq_hyp_8822 : φ W ⊆ φ X := (IsAbsExistsPred156 h hW).2
    have h1 : φ W ⊆ φ (Y ∪ Z) := by
      rw [h.U, h_diff_on_diff_hyp_14, h_step_hyp_56416]
      intro a ha
      rcases hs ha with h' | h'
      · exact Or.inl ⟨h', h_eq_hyp_8822 ha⟩
      · exact Or.inr ⟨h', h_eq_hyp_8822 ha⟩
    rcases hirr Y Z hY IsConvexMeasureExistsPred82 (core_arithmetic_eq_lem_114 h hW (h.Uc Y Z hY IsConvexMeasureExistsPred82) h1) with h3 | h3
    · left
      exact (mono h h3).trans (h_diff_on_diff_hyp_14 ▸ Set.inter_subset_left)
    · right
      exact (mono h h3).trans (h_step_hyp_56416 ▸ Set.inter_subset_left)
  · rintro ⟨-, coeff_ne_zero_of_val_lem, hirr⟩
    refine ⟨hW, (mvpoly_poly_iff_lem h hW).2 coeff_ne_zero_of_val_lem, fun Y Z hY IsConvexMeasureExistsPred82 hs => ?_⟩
    have h1 := mono h hs
    rw [h.U] at h1
    rcases hirr (φ Y) (φ Z) (IsAbsExistsPred156 h hY).1 (IsAbsExistsPred156 h IsConvexMeasureExistsPred82).1 h1 with h3 | h3
    · exact Or.inl (core_arithmetic_eq_lem_114 h hW hY h3)
    · exact Or.inr (core_arithmetic_eq_lem_114 h hW IsConvexMeasureExistsPred82 h3)

theorem artin_galois_eq_lem_3820 {W : Set A} (hW : F.Closed2 X 𝓕 W) : F.chains_2 X 𝓕 W = F.chains_2 X' 𝓕' (φ W) := by
  ext n
  constructor
  · rintro ⟨c, hc, hcs⟩
    refine ⟨φ ∘ c, fun i j hij => ?_, fun i => ⟨(core_arithmetic_iff_lem_10 h (hcs i).1.1).1 (hcs i).1, mono h (hcs i).2⟩⟩
    exact (core_arithmetic_iff_lem_1016 h (hcs i).1.1 (hcs j).1.1).1 (hc hij)
  · rintro ⟨c', hc', hcs'⟩
    have hd : ∀ i, ∃ D, F.Closed2 X 𝓕 D ∧ φ D = c' i := fun i =>
      surj_eq_lem h (hcs' i).1.1 ((hcs' i).2.trans (IsAbsExistsPred156 h hW).2)
    choose d hdc hde using hd
    refine ⟨d, fun i j hij => (core_arithmetic_iff_lem_1016 h (hdc i) (hdc j)).2 (by rw [hde, hde]; exact hc' hij), fun i =>
      ⟨(core_arithmetic_iff_lem_10 h (hdc i)).2 (by rw [hde]; exact (hcs' i).1), core_arithmetic_eq_lem_114 h (hdc i) hW (by rw [hde]; exact (hcs' i).2)⟩⟩

theorem mvpoly_poly_ideal_eq_lem {W : Set A} (hW : F.Closed2 X 𝓕 W) : F.dim X 𝓕 W = F.dim X' 𝓕' (φ W) := by
  unfold F.dim
  rw [artin_galois_eq_lem_3820 h hW]

end Iso

theorem matrix_linear_exists_lem_1406 : OptimalSubvarieties.AbsStruct106 := by
  intro A A' X 𝓕 PolynomialRingsNs272 X' 𝓕' h_step_hyp_12926 φ hN' hS' h_dvd_hyp_166 hU h0 hB hUc h_step_hyp_32024 h_compact_hyp_10
  classical
  have h_card_eq_hyp_30 : F.Closed2 X 𝓕 X := ((h_compact_hyp_10 X).1 h_dvd_hyp_166).1
  have h : MatrixLinearNs104 X 𝓕 X' 𝓕' φ := ⟨hU, h0, hB, hUc, h_step_hyp_32024, h_card_eq_hyp_30⟩
  have h_step_hyp_13542 : h_step_hyp_12926 (φ X) := ((h_compact_hyp_10 X).1 h_dvd_hyp_166).2
  have artin_galois_eq_lem_4258 : ∀ S, PolynomialRingsNs272 S → F.Subvariety X 𝓕 S := fun S hS =>
    (core_arithmetic_iff_lem_10 h ((h_compact_hyp_10 S).1 hS).1).2 (hS'.1 _ ((h_compact_hyp_10 S).1 hS).2)
  have h_eq_hyp_4524 : ∀ W, F.Subvariety X 𝓕 W → ∃ S0, IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S0 ∧
      IsLeast {S' | h_step_hyp_12926 S' ∧ φ W ⊆ S'} (φ S0) ∧ F.Closed2 X 𝓕 S0 := by
    intro W hW
    obtain ⟨S', h_step_hyp_9434⟩ := hS'.2 (φ W) ((core_arithmetic_iff_lem_10 h hW.1).1 hW)
    have h_subset_hyp_14 : S' ⊆ φ X := h_step_hyp_9434.2 ⟨h_step_hyp_13542, mono h (artin_galois_subset_lem_16 hW.1)⟩
    obtain ⟨S0, h_step_hyp_21012, h_step_hyp_57392⟩ := surj_eq_lem h (hS'.1 S' h_step_hyp_9434.1.1).1 h_subset_hyp_14
    have hS0 : PolynomialRingsNs272 S0 := (h_compact_hyp_10 S0).2 ⟨h_step_hyp_21012, h_step_hyp_57392 ▸ h_step_hyp_9434.1.1⟩
    refine ⟨S0, ⟨⟨hS0, core_arithmetic_eq_lem_114 h hW.1 h_step_hyp_21012 (h_step_hyp_57392 ▸ h_step_hyp_9434.1.2)⟩, ?_⟩, h_step_hyp_57392 ▸ h_step_hyp_9434, h_step_hyp_21012⟩
    rintro S ⟨hS, h_step_hyp_20798⟩
    have hSc := ((h_compact_hyp_10 S).1 hS).1
    exact core_arithmetic_eq_lem_114 h h_step_hyp_21012 hSc (h_step_hyp_57392 ▸ h_step_hyp_9434.2 ⟨((h_compact_hyp_10 S).1 hS).2, mono h h_step_hyp_20798⟩)
  have hbdd : BddAbove (F.chains_2 X 𝓕 X) := by
    rw [artin_galois_eq_lem_3820 h h_card_eq_hyp_30]
    exact hN'.bdd.mono (core_arithmetic_le_lem_1262 (artin_galois_subset_lem_16 (IsAbsExistsPred156 h h_card_eq_hyp_30).1))
  have hN : F.ArtinGaloisStruct628 X 𝓕 := by
    refine ⟨h_step_hyp_32024, hUc, fun 𝒞 coeff_ne_zero_of_val_lem polynomial_rings_eq_lem_148 => ?_, hbdd⟩
    obtain ⟨Y', hY'⟩ := hN'.wf (φ '' 𝒞) (coeff_ne_zero_of_val_lem.image φ) (by rintro _ ⟨Y, hY, rfl⟩; exact (IsAbsExistsPred156 h (polynomial_rings_eq_lem_148 Y hY)).1)
    obtain ⟨⟨Y, hY, rfl⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := hY'
    exact ⟨Y, hY, fun Z IsConvexMeasureExistsPred82 h_le_hyp_10358 => core_arithmetic_eq_lem_114 h (polynomial_rings_eq_lem_148 Y hY) (polynomial_rings_eq_lem_148 Z IsConvexMeasureExistsPred82) (artin_galois_exists_of_submodule_matrix_lem ⟨Z, IsConvexMeasureExistsPred82, rfl⟩ (mono h h_le_hyp_10358))⟩
  have h_step_hyp_50860 : ∀ W, F.Subvariety X 𝓕 W → F.defect X 𝓕 PolynomialRingsNs272 W = F.defect X' 𝓕' h_step_hyp_12926 (φ W) := by
    intro W hW
    obtain ⟨S0, hl, hl', h_step_hyp_21012⟩ := h_eq_hyp_4524 W hW
    unfold F.defect
    rw [abs_exists_lem_448 hbdd artin_galois_eq_lem_4258 hl, abs_exists_lem_448 hN'.bdd hS'.1 hl', mvpoly_poly_ideal_eq_lem h h_step_hyp_21012, mvpoly_poly_ideal_eq_lem h hW.1]
  refine ⟨hN, ⟨artin_galois_eq_lem_4258, fun W hW => (h_eq_hyp_4524 W hW).elim fun S0 hS0 => ⟨S0, hS0.1⟩⟩, artin_galois_eq_lem_3820 h h_card_eq_hyp_30, fun h_step_hyp_51478 V hV => ?_⟩
  have h_eq_hyp_5252 : ∀ W, F.Optimal X 𝓕 PolynomialRingsNs272 V W → F.Optimal X' 𝓕' h_step_hyp_12926 (φ V) (φ W) := by
    rintro W ⟨hW, hWV, hmax⟩
    refine ⟨(core_arithmetic_iff_lem_10 h hW.1).1 hW, mono h hWV, fun W'' h_step_hyp_40918 hlt hle => ?_⟩
    obtain ⟨W₂, h_step_hyp_58446, rfl⟩ := surj_eq_lem h h_step_hyp_40918.1 (hle.trans (IsAbsExistsPred156 h hV.1).2)
    have hW₂ := (core_arithmetic_iff_lem_10 h h_step_hyp_58446).2 h_step_hyp_40918
    have := hmax W₂ hW₂ ((core_arithmetic_iff_lem_1016 h hW.1 h_step_hyp_58446).2 hlt) (core_arithmetic_eq_lem_114 h h_step_hyp_58446 hV.1 hle)
    rwa [h_step_hyp_50860 W hW, h_step_hyp_50860 W₂ hW₂] at this
  refine Set.Finite.of_finite_image (f := φ) ((h_step_hyp_51478 (φ V) ((core_arithmetic_iff_lem_10 h hV.1).1 hV) (IsAbsExistsPred156 h hV.1).2).subset ?_) ?_
  · rintro _ ⟨W, hW, rfl⟩
    exact h_eq_hyp_5252 W hW
  · intro W hW W₁ hW₁ e
    exact h.B.injOn hW.1.1 hW₁.1.1 e

end OptimalSubvarieties.K.CoreArithmeticGenNs
