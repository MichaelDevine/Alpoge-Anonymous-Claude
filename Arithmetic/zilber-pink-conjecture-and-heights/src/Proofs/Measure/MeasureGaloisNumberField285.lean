module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Measure.MeasureGaloisNumberFieldEq127
public import Proofs.Measure.MeasureGaloisNumberFieldEq136
public import Proofs.Measure.MeasureGaloisNumberField269
public import Proofs.Galois.GaloisNumberFieldAlgHomEq20
public import Proofs.Measure.MeasureIntegrableGalois3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs634

variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
  {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'} {h_step_44466 : L ≃ₐ[ℚ] L} (aux_sym_5701 : AuxNs634 I h_step_44466)

theorem aux_lem_27571 (v : aux_sym_5701.C) : aux_sym_5701.D.aux_sym_7087 (aux_sym_5701.D.ul v) (aux_sym_5701.aux_decl_342 v) := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := aux_sym_5701.hD
  refine ⟨w.algHomDef_175 1 (aux_sym_5701.D.aux_sym_3073 v), MeasureGaloisNs19.aux_lem_23614 aux_sym_5701 v, ?_,
    AuxNs2624.aux_lem_17494 K I.ok I.aux_sym_4795 aux_sym_5701.hD Λ (aux_sym_5701.D.aux_sym_3073 v) (MeasureGaloisNs19.aux_lem_10075 aux_sym_5701 v)⟩
  show aux_sym_297 (fun o => w.algHomDef_175 1 (aux_sym_5701.D.aux_sym_3073 v) o ≠ w.algHomDef_175 1 aux_sym_5701.D.aux_sym_7877.X o + aux_sym_5701.D.ul v * w.algHomDef_175 1 (aux_sym_5701.D.aux_sym_7877.U (.inr ())) o) ≤ _
  rw [hXD, hUy]
  exact MeasureGaloisNs126.aux_le_lem_8154 aux_sym_5701 v

theorem aux_lem_15606 (v : aux_sym_5701.C) : aux_sym_5701.E.aux_sym_7087 (aux_sym_5701.D.ul v) (aux_sym_5701.aux_decl_79 v) := by
  obtain ⟨-, -, hXE, -, -, h_step_56163, -, -⟩ := aux_sym_5701.hE
  have hK := MeasureGaloisNs49.aux_lem_3892 K aux_sym_4014 I.ok.2 pos I.aux_sym_6711
  refine ⟨w.algHomDef_175 1 (aux_sym_5701.D.aux_sym_3073 v), MeasureGaloisNs19.aux_lem_23614 aux_sym_5701 v, ?_,
    AuxNs2624.aux_lem_17494 K hK I.aux_sym_4795 aux_sym_5701.hE aux_sym_5701.aux_sym_10096 (aux_sym_5701.D.aux_sym_3073 v) (MeasureGaloisNs19.aux_lem_10075 aux_sym_5701 v)⟩
  show aux_sym_297 (fun o => w.algHomDef_175 1 (aux_sym_5701.D.aux_sym_3073 v) o ≠ w.algHomDef_175 1 aux_sym_5701.E.aux_sym_7877.X o + aux_sym_5701.D.ul v * w.algHomDef_175 1 (aux_sym_5701.E.aux_sym_7877.U (.inr ())) o) ≤ _
  rw [hXE, h_step_56163]
  exact MeasureGaloisNs126.aux_le_lem_8154 aux_sym_5701 v

theorem aux_lem_23297 : aux_sym_5701.E.auxDef_1186 aux_sym_5701.u' := by
  classical
  obtain ⟨hτ, -⟩ := aux_sym_5701.hE
  have hK := MeasureGaloisNs49.aux_lem_3892 K aux_sym_4014 I.ok.2 pos I.aux_sym_6711
  have ha' := GaloisNumberFieldNs54.eq_of_alg_hom_nnreal_lem_10 pos I.aux_sym_6711 α₀ x y I.fld_1122 I.fld_915 σ (algHomNnrealDef_3 K)
  have ha'' : AuxNs1686.algHomNnrealDef_2 (Function.update pos α₀ y) σ (algHomNnrealDef_3 K) =
      AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) ∘ Equiv.swap (x, σ) (y, σ) := by
    convert ha'
  have h := AuxNs2624.of_alg_hom_nnreal_lem_26 K hK I.aux_sym_4795 aux_sym_5701.hE ha'' aux_sym_5701.aux_sym_5352
  unfold aux_sym_2505.auxDef_1186
  rw [hτ]
  convert h
  rfl

theorem aux_sym_7192 (v : aux_sym_5701.C) : aux_sym_2804 (w.auxDef_6224 p (aux_sym_5701.aux_decl_342 v)) = aux_sym_2804 (w.auxDef_6224 p (aux_sym_5701.aux_decl_342 aux_sym_5701.D.c₀)) := by
  obtain ⟨g, hx, -⟩ := MeasureGaloisNs19.aux_eq_lem_8410 aux_sym_5701 v
  have h1 : aux_sym_2804 (w.auxDef_6224 p (g • Λ.aux_sym_283 X)) = aux_sym_2804 (g • Λ.aux_sym_283 X) := (AuxStruct6.aux_eq_lem_3563 _ _ _).2
  have h2 : aux_sym_2804 (w.auxDef_6224 p (Λ.aux_sym_283 X)) = aux_sym_2804 (Λ.aux_sym_283 X) := (AuxStruct6.aux_eq_lem_3563 _ _ _).2
  rw [hx, MeasureGaloisNs19.aux_eq_lem_3114 aux_sym_5701, h1, h2, MeasureGaloisNs79.aux_eq_lem_6174]

theorem aux_sym_10794 (v : aux_sym_5701.C) : aux_sym_2804 (w.auxDef_6224 p (aux_sym_5701.aux_decl_79 v)) = aux_sym_2804 (w.auxDef_6224 p (aux_sym_5701.aux_decl_79 aux_sym_5701.D.c₀)) := by
  obtain ⟨g, -, hu⟩ := MeasureGaloisNs19.aux_eq_lem_8410 aux_sym_5701 v
  have h1 : aux_sym_2804 (w.auxDef_6224 p (g • aux_sym_5701.aux_sym_10096.aux_sym_283 X)) = aux_sym_2804 (g • aux_sym_5701.aux_sym_10096.aux_sym_283 X) := (AuxStruct6.aux_eq_lem_3563 _ _ _).2
  have h2 : aux_sym_2804 (w.auxDef_6224 p (aux_sym_5701.aux_sym_10096.aux_sym_283 X)) = aux_sym_2804 (aux_sym_5701.aux_sym_10096.aux_sym_283 X) := (AuxStruct6.aux_eq_lem_3563 _ _ _).2
  rw [hu, MeasureGaloisNs19.aux_eq_lem_12764 aux_sym_5701, h1, h2, MeasureGaloisNs79.aux_eq_lem_6174]

theorem aux_sym_4277 (v : aux_sym_5701.C) :
    aux_sym_6129 (w.auxDef_6224 p (aux_sym_5701.aux_decl_342 v)) (w.auxDef_6224 p (aux_sym_5701.aux_decl_79 v)) = aux_sym_6129 (w.auxDef_6224 p (aux_sym_5701.aux_decl_342 aux_sym_5701.D.c₀)) (w.auxDef_6224 p (aux_sym_5701.aux_decl_79 aux_sym_5701.D.c₀)) := by
  obtain ⟨g, hx, hu⟩ := MeasureGaloisNs19.aux_eq_lem_8410 aux_sym_5701 v
  have hr : ∀ z : w.W.M.F, w.auxDef_6224 p (g • z) = g • w.auxDef_6224 p z := fun z => AuxStruct6.aux_lem_31005 _ _ g z
  rw [hx, hu, MeasureGaloisNs19.aux_eq_lem_3114 aux_sym_5701, MeasureGaloisNs19.aux_eq_lem_12764 aux_sym_5701, hr, hr, aux_sym_5245]

theorem aux_eq_lem_455 : aux_sym_5701.aux_decl_342 aux_sym_5701.D.c₀ = Λ.aux_sym_283 X := by
  exact MeasureGaloisNs19.aux_eq_lem_3114 aux_sym_5701

theorem aux_lem_30210 : aux_sym_5701.aux_decl_79 aux_sym_5701.D.c₀ =
    K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 fun α => I.ok.2 (pos α)) fun α => X (pos α) := by
  rw [MeasureGaloisNs19.aux_eq_lem_12764 aux_sym_5701]
  exact aux_sym_5701.fld_109 X (AuxNs6740.aux_lem_2270 aux_sym_4014 pos I.aux_sym_6711 X I.aux_sym_4795)

theorem aux_eq_lem_9423 : aux_sym_5701.u' = K.U.aux_sym_10815 (fun α => aux_sym_4014 (Function.update pos α₀ y α)) (K.aux_lem_28808 fun α => I.ok.2 _)
    fun α => X (Function.update pos α₀ y α) := by
  exact aux_sym_5701.fld_778 X (AuxNs6740.aux_lem_2270 aux_sym_4014 _ (MeasureGaloisNs19.aux_injective_lem_109 I.aux_sym_6711 I.fld_915) X I.aux_sym_4795)

end AuxNs634

end aux_sym_9833.Field.AuxNs305.AuxNs6869
