module
public import Proofs.Measure.MeasureGaloisNumberField360
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Measure.MeasureFilterDist22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1511
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_17310 (w : AuxNs1686 L) (B : aux_sym_788) : aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) 0 := by
  rw [(aux_lem_32829 w.toAuxStruct6 B).aux_sym_6701]; simp

theorem of_list_lem_22 (w : AuxNs1686 L) (B : aux_sym_788) (l : List w.W.M.F)
    (h : ∀ x ∈ l, aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) x) :
    aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simpa using aux_lem_17310 w B
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact aux_lem_11938 w.toAuxStruct6 B (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem of_finset_lem_22 (w : AuxNs1686 L) (B : aux_sym_788) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (u i)) : aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  exact of_list_lem_22 w B _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h i

theorem eq_zero_of_list_lem_14 (w : AuxNs1686 L) (B : aux_sym_788) (l : List w.W.M.F)
    (h : ∀ x ∈ l, aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) x) (h0 : ∀ x ∈ l, aux_sym_6129 (B.aux_sym_191 w.W) x = 0) :
    aux_sym_6129 (B.aux_sym_191 w.W) (l.foldr (· ⊞₂ ·) 0) = 0 := by
  have h_step_19063 := (aux_lem_32829 w.toAuxStruct6 B).symm
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := of_list_lem_22 w B l fun x hx => h x (by simp [hx])
    simp only [List.foldr_cons]
    rw [h_step_19063.aux_eq_lem_12972 (h a (by simp)).symm hl.symm, h0 a (by simp),
      ih (fun x hx => h x (by simp [hx])) (fun x hx => h0 x (by simp [hx])), add_zero]

theorem eq_zero_of_finset_lem_36 (w : AuxNs1686 L) (B : aux_sym_788) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (u i)) (h0 : ∀ i, aux_sym_6129 (B.aux_sym_191 w.W) (u i) = 0) :
    aux_sym_6129 (B.aux_sym_191 w.W) (aux_sym_4518 s u) = 0 := by
  unfold aux_sym_4518
  refine eq_zero_of_list_lem_14 w B _ (fun x hx => ?_) fun x hx => ?_ <;>
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    first | exact h i | exact h0 i

theorem of_alg_hom_lem_143 {w : AuxNs1686 L} {c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.aux_sym_7570 N) (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (hL : AuxNs2909 (fun o α => aux_sym_899 α o)) (α : κ) (B : aux_sym_788)
    (hB : B.Is (aux_sym_899 α)) (hoff : B.auxDef_7216 (fun o (β : {β // β ≠ α}) => aux_sym_899 β o)) :
    aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (K.U.aux_sym_10815 N hN aux_sym_899) := by
  haveI := w.toAuxStruct6.toExt.aux_lem_6289
  obtain ⟨hu, -⟩ := aux_iff_lem_1763.1 hL
  obtain ⟨Λ, aux_sym_2202, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.aux_sym_10815 N hN aux_sym_899 = aux_sym_4518 Finset.univ fun γ => Λ.part γ (aux_sym_899 γ) := (aux_sym_2202 aux_sym_899 hL).symm
  rw [e]
  refine of_finset_lem_22 w B _ _ fun γ => ?_
  by_cases hγ : γ = α
  · subst hγ
    exact aux_lem_13546 w.toAuxStruct6 B (AuxNs2796.aux_lem_19688 hB (Λ.fix γ _ (hu γ)))
  · have aux_sym_6589 : B.auxDef_7216 (aux_sym_899 γ) := by
      refine ⟨hoff.1.comp (fun t => t ⟨γ, hγ⟩), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this ⟨γ, hγ⟩
    exact (aux_lem_24048 w.toAuxStruct6 B (Λ.aux_sym_3123 γ _ (hu γ)) (aux_sym_34.aux_sym_90 (Λ.fix γ _ (hu γ)) aux_sym_6589)).1

theorem eq_zero_of_alg_hom_lem_40 {w : AuxNs1686 L} {c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.aux_sym_7570 N) (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (hL : AuxNs2909 (fun o α => aux_sym_899 α o)) (B : aux_sym_788)
    (hoff : B.auxDef_7216 (fun o α => aux_sym_899 α o)) :
    aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (K.U.aux_sym_10815 N hN aux_sym_899) ∧ aux_sym_6129 (B.aux_sym_191 w.W) (K.U.aux_sym_10815 N hN aux_sym_899) = 0 := by
  haveI := w.toAuxStruct6.toExt.aux_lem_6289
  obtain ⟨hu, -⟩ := aux_iff_lem_1763.1 hL
  obtain ⟨Λ, aux_sym_2202, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.aux_sym_10815 N hN aux_sym_899 = aux_sym_4518 Finset.univ fun γ => Λ.part γ (aux_sym_899 γ) := (aux_sym_2202 aux_sym_899 hL).symm
  have hk : ∀ γ, aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (Λ.part γ (aux_sym_899 γ)) ∧ aux_sym_6129 (B.aux_sym_191 w.W) (Λ.part γ (aux_sym_899 γ)) = 0 := by
    intro γ
    have aux_sym_6589 : B.auxDef_7216 (aux_sym_899 γ) := by
      refine ⟨hoff.1.comp (fun t => t γ), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this γ
    have h3 := aux_lem_24048 w.toAuxStruct6 B (Λ.aux_sym_3123 γ _ (hu γ)) (aux_sym_34.aux_sym_90 (Λ.fix γ _ (hu γ)) aux_sym_6589)
    exact ⟨h3.1, h3.2.2⟩
  rw [e]
  exact ⟨of_finset_lem_22 w B _ _ fun γ => (hk γ).1,
    eq_zero_of_finset_lem_36 w B _ _ (fun γ => (hk γ).1) fun γ => (hk γ).2⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1511
