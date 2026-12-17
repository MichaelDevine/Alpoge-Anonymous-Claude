module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberFieldNe10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_alg_hom_nnreal_lem_17 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (hX : AuxNs2909 (fun o γ => X γ o)) (aux_sym_8806 : κ → ν)
    (hinj : Function.Injective aux_sym_8806) (aux_sym_6647 : ∀ α, Λ.part (aux_sym_8806 α) = 0) (hft : ∀ α, K.logCardDef_6 (aux_sym_4014 (aux_sym_8806 α)))
    (X₀ : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 α))) (h_step_36059 : AuxNs2909 (fun o => ((fun γ => X γ o), fun α => X₀ α o))) :
    aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (aux_sym_8806 α)) (K.aux_lem_28808 hft) fun α => X (aux_sym_8806 α))) =
      aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (aux_sym_8806 α)) (K.aux_lem_28808 hft) X₀)) := by
  classical
  have h_step_55221 : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.1 hX).1
  let S := {γ : ν // γ ∉ Set.range aux_sym_8806}
  let f : (∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ)) → (∀ γ : S, aux_sym_8728 w.D (aux_sym_4014 γ.1)) × (∀ α, aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 α))) :=
    fun x => (fun γ => x γ.1, fun α => x (aux_sym_8806 α))
  have hcast : ∀ (b : ∀ α, aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 α))) (α α' : κ) (e : aux_sym_8806 α' = aux_sym_8806 α),
      cast (congrArg (fun γ => aux_sym_8728 w.D (aux_sym_4014 γ)) e) (b α') = b α := by
    intro b α α' e
    obtain rfl := hinj e
    rfl
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      funext γ
      by_cases h : γ ∈ Set.range aux_sym_8806
      · obtain ⟨α, rfl⟩ := h
        exact congrFun (congrArg Prod.snd hxy) α
      · exact congrFun (congrArg Prod.fst hxy) ⟨γ, h⟩
    · rintro ⟨a', b⟩
      refine ⟨fun γ => if h : γ ∈ Set.range aux_sym_8806 then
          cast (congrArg (fun γ => aux_sym_8728 w.D (aux_sym_4014 γ)) h.choose_spec) (b h.choose) else a' ⟨γ, h⟩, ?_⟩
      refine Prod.ext (funext fun γ => ?_) (funext fun α => ?_)
      · simp only [f, dif_neg γ.2]
        rfl
      · have h : aux_sym_8806 α ∈ Set.range aux_sym_8806 := ⟨α, rfl⟩
        simp only [f, dif_pos h]
        exact hcast b α _ h.choose_spec
  let aux_sym_8653 := Equiv.ofBijective f hf
  have hAB : AuxNs2909 (aux_sym_352 (fun o (γ : S) => X γ.1 o) (fun o α => X (aux_sym_8806 α) o)) :=
    aux_sym_1069.aux_lem_17925 hX aux_sym_8653
  let e2 := (aux_sym_8653.prodCongr (Equiv.refl (∀ α, aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 α))))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  have h_step_33028 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o (γ : S) => X γ.1 o) (fun o α => X₀ α o)) (fun o α => X (aux_sym_8806 α) o)) :=
    aux_sym_1069.aux_lem_17925 h_step_36059 e2
  obtain ⟨k, h_step_54914, h_step_50299⟩ := AuxNs2909.aux_lem_2523 hAB (AuxNs2909.aux_decl_90 h_step_33028)
  have hoff : ∀ γ, γ ∉ Set.range aux_sym_8806 → aux_decl_574 k (X γ) = X γ := fun γ h =>
    funext fun o => congrFun (congrFun h_step_54914 o) ⟨γ, h⟩
  have h_step_37316 : ∀ α, aux_decl_574 k (X (aux_sym_8806 α)) = X₀ α := fun α => funext fun o => congrFun (congrFun h_step_50299 o) α
  have aux_sym_2202 : k • Λ.aux_sym_283 X = Λ.aux_sym_283 X := by
    rw [MeasureGaloisNs194.aux_sym_9272 Λ X (fun γ => aux_decl_574 k (X γ)) h_step_55221 k (fun γ => rfl)]
    unfold AuxNs1686.AuxStruct302.aux_sym_283
    congr 1
    funext γ
    by_cases h : γ ∈ Set.range aux_sym_8806
    · obtain ⟨α, rfl⟩ := h
      simp [aux_sym_6647 α]
    · exact congrArg (Λ.part γ) (hoff γ h)
  have h_step_43189 : k • K.U.aux_sym_10815 (fun α => aux_sym_4014 (aux_sym_8806 α)) (K.aux_lem_28808 hft) (fun α => X (aux_sym_8806 α)) =
      K.U.aux_sym_10815 (fun α => aux_sym_4014 (aux_sym_8806 α)) (K.aux_lem_28808 hft) X₀ := by
    unfold AuxNs1686.AuxNs4423.aux_sym_10815
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [(K.U.aux_sym_3394 α _ _ _).eqv k _ (h_step_55221 (aux_sym_8806 α)), h_step_37316 α]
  have h_step_23599 : ∀ y : w.W.M.F, w.auxDef_6224 p (k • y) = k • w.auxDef_6224 p y := fun y => AuxStruct6.aux_lem_31005 _ _ k y
  rw [← aux_sym_5245 k (w.auxDef_6224 p (Λ.aux_sym_283 X)), ← h_step_23599, ← h_step_23599, aux_sym_2202, h_step_43189]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982
