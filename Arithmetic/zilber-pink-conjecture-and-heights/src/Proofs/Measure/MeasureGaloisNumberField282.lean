module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFilterDist22
import Proofs.Measure.MeasurePrimeFilterLe15
import Proofs.Measure.MeasureMatrixRingHom5
import Proofs.Measure.MeasureLinIndepZmodEq3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3961
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_finset_lem_173 (w : AuxNs1686 L) {Δ : Type} {Z : aux_sym_1797 → Δ} {ι : Type} (s : Finset ι) {u : ι → w.W.M.F}
    (hu : ∀ i ∈ s, aux_sym_1256.aux_sym_34 Z (u i)) : aux_sym_1256.aux_sym_34 Z (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have key : ∀ l : List ι, (∀ i ∈ l, aux_sym_1256.aux_sym_34 Z (u i)) →
      aux_sym_1256.aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact aux_sym_9332 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact AuxNs1721.aux_sym_459 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem alg_hom_nnreal_le_lem_3 (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172)
      (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω),
      AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W →
    ∀ (k : auxDef_4947) (aux_sym_6369 aux_sym_7144 : aux_sym_788), (∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ) → (∀ α, aux_decl_574 k (W α) = W α) →
      aux_sym_6369.Is (fun o α => X (pos α) o) → aux_sym_7144.Is (fun o α => W α o) → aux_sym_7144.auxDef_7216 (fun o γ => X γ o) →
      aux_sym_6369.auxDef_7216 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      ∀ C, nnrealFinsetDef_9 w p W C → 0 ≤ aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) C := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG k aux_sym_6369 aux_sym_7144 _ _ _ h_step_41714 _ _ C hC
  classical
  haveI : w.W.IsDense := Ext.aux_lem_6289 w.toAuxStruct6.toExt
  obtain ⟨n, Γ, f, s, rfl⟩ := hC
  set aux_sym_1042 : aux_sym_1797 → ∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ) := fun o γ => X γ o with h_step_10031
  set aux_sym_7418 : aux_sym_1797 → κ → aux_sym_8728 w.D ω := fun o α => W α o with h_step_25290
  have h_step_23585 : Indep aux_sym_1042 aux_sym_7418 := AuxNs2909.aux_lem_150 (E := aux_sym_1042) (E' := aux_sym_7418) hG.fld_1969
  have hU : ∀ γ, AuxNs2909 (X γ) := fun γ => ((aux_iff_lem_1763 (E := X)).mp hG.aux_sym_3607).1 γ
  set y := Λ.aux_sym_283 X with hy
  have aux_sym_8175 : aux_sym_1256.aux_sym_34 aux_sym_1042 y := by
    rw [hy]; unfold aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct302.aux_sym_283
    exact of_finset_lem_173 w _ fun γ _ => (Λ.fix γ (X γ) (hU γ)).mono (fun o o' h => congrFun h γ)
  have h_step_44610 : Loc aux_sym_7418 := aux_sym_788.Is.aux_decl_367 h_step_41714
  have h_step_12338 : ∀ i, 0 ≤ aux_sym_6129 (w.auxDef_6224 p y) (aux_sym_9505 (w.A.res p.1.P) fun o => f i (aux_sym_7418 o)) := by
    intro i
    have hI : Indep aux_sym_1042 (fun o => f i (aux_sym_7418 o)) :=
      h_step_23585.mono (fun _ _ h => h) (fun o o' h => congrArg (f i) h)
    have h0 : aux_sym_6129 y (aux_sym_9505 w.W fun o => f i (aux_sym_7418 o)) = 0 := (aux_eq_zero_lem_205 (W := w.W) hI aux_sym_8175).2
    have hle : aux_sym_6129 y (aux_sym_9505 w.W fun o => f i (aux_sym_7418 o)) ≤
        aux_sym_6129 (w.toAuxStruct6.auxDef_6224 p y) (w.toAuxStruct6.auxDef_6224 p (aux_sym_9505 w.W fun o => f i (aux_sym_7418 o))) :=
      (aux_sym_6440.aux_le_lem_396 _ (fun S => (w.toAuxStruct6.res p).aux_sym_9838 S) (w.toAuxStruct6.res p).aux_sym_8649 _ _).1
    have hloc : Loc fun o => f i (aux_sym_7418 o) := h_step_44610.comp (f i)
    rw [aux_sym_9833.Field.AuxNs305.AuxNs6869.aux_eq_lem_6944 w.toAuxStruct6 p hloc, h0] at hle
    exact hle
  refine le_trans ?_ (aux_sym_1256.sum_lem_175 (w.auxDef_6224 p y) Finset.univ _)
  refine Finset.sum_nonneg fun i _ => ?_
  rw [aux_sym_10020.eq_of_nnreal_lem_359]
  exact mul_nonneg (s i).2 (h_step_12338 i)

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3961
