module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Measure.MeasureGaloisNumberFieldNe12
public import Proofs.Measure.MeasureNumberFieldNnreal4
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs634.MeasureGaloisNs19

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869
  aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
  {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'} {h_step_44466 : L ≃ₐ[ℚ] L} (aux_sym_5701 : AuxNs634 I h_step_44466)

theorem aux_eq_lem_6531 (v : aux_sym_5701.C) : ∃ g : auxDef_4947, ∀ γ, aux_decl_574 g (X γ) = Function.update X x (aux_sym_5701.D.aux_sym_3073 v) γ := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := aux_sym_5701.hD
  obtain ⟨g, hg1, hg2⟩ := MeasureGaloisNs79.aux_ne_lem_190 w X I.aux_sym_4795 I.hxy (aux_sym_5701.D.ul v)
  refine ⟨g, fun γ => ?_⟩
  rcases eq_or_ne γ x with rfl | hγ
  · rw [Function.update_self, hg1]
    (simp only [aux_sym_2505.aux_sym_3073, aux_sym_2505.Y, hXD, hUy]) <;> rfl
  · rw [Function.update_of_ne hγ, hg2 γ hγ]

theorem aux_lem_10075 (v : aux_sym_5701.C) : AuxNs2909 (aux_sym_5701.D.aux_sym_3073 v) := by
  obtain ⟨g, hg⟩ := aux_eq_lem_6531 aux_sym_5701 v
  have h := AuxNs2909.aux_decl_574 (MeasureGaloisNs79.aux_lem_20924 w X I.aux_sym_4795 x) g
  rwa [hg, Function.update_self] at h

theorem aux_lem_23614 (v : aux_sym_5701.C) : Loc (w.algHomDef_175 1 (aux_sym_5701.D.aux_sym_3073 v)) := (aux_lem_10075 aux_sym_5701 v).1.comp (aux_sym_1850 (w.aux_decl_33 1))

theorem aux_eq_lem_8410 (v : aux_sym_5701.C) : ∃ g : auxDef_4947, aux_sym_5701.aux_decl_342 v = g • Λ.aux_sym_283 X ∧ aux_sym_5701.aux_decl_79 v = g • aux_sym_5701.aux_sym_10096.aux_sym_283 X := by
  obtain ⟨g, hg⟩ := aux_eq_lem_6531 aux_sym_5701 v
  exact ⟨g, (MeasureGaloisNs194.aux_sym_9272 Λ X _ (MeasureGaloisNs79.aux_lem_20924 w X I.aux_sym_4795) g hg).symm,
    (MeasureGaloisNs194.aux_sym_9272 aux_sym_5701.aux_sym_10096 X _ (MeasureGaloisNs79.aux_lem_20924 w X I.aux_sym_4795) g hg).symm⟩

theorem aux_eq_lem_11546 : aux_sym_5701.D.aux_sym_3073 aux_sym_5701.D.c₀ = X x := by
  obtain ⟨-, -, hXD, -⟩ := aux_sym_5701.hD
  funext o
  simp [aux_sym_2505.aux_sym_3073, aux_sym_5701.D.fld_1501, hXD, auxDef_3892, aux_sym_9833.Field.aux_eq_zero_lem_1679]

theorem aux_eq_lem_3114 : aux_sym_5701.aux_decl_342 aux_sym_5701.D.c₀ = Λ.aux_sym_283 X := by
  unfold AuxNs634.aux_decl_342
  rw [aux_eq_lem_11546, Function.update_eq_self]

theorem aux_eq_lem_12764 : aux_sym_5701.aux_decl_79 aux_sym_5701.D.c₀ = aux_sym_5701.aux_sym_10096.aux_sym_283 X := by
  unfold AuxNs634.aux_decl_79
  rw [aux_eq_lem_11546, Function.update_eq_self]

theorem aux_injective_lem_109 (hpos : Function.Injective pos) (hy : y ∉ Set.range pos) :
    Function.Injective (Function.update pos α₀ y) := by
  intro a b hab
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact absurd ⟨b, hab.symm⟩ hy
  · rw [hb, Function.update_of_ne ha, Function.update_self] at hab
    exact absurd ⟨a, hab⟩ hy
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hpos hab

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs634.MeasureGaloisNs19
