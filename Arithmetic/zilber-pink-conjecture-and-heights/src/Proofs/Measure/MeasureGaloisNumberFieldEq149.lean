module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero4
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Galois.GaloisNumberFieldNnrealEq8
public import Proofs.Galois.GaloisNumberFieldDistEqZero6
public import Proofs.Galois.GaloisNumberFieldNnreal19
public import Proofs.Measure.MeasureNumberFieldNnreal3
public import Proofs.Measure.MeasureGaloisNumberField274
public import Proofs.Measure.MeasureFilterDist22
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs117
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.aux_sym_1256.AuxNs2796 aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureNumberFieldNs7 aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs164

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_6730 (p : aux_sym_360 L) {w : AuxNs1686 L} {N : ℕ} (Z : aux_sym_1797 → aux_sym_8728 w.D N) {o o' : aux_sym_1797} (h : Z o = Z o') :
    auxDef_7175 p Z o = auxDef_7175 p Z o' := by
  have e : w.algHomDef_175 1 Z o = w.algHomDef_175 1 Z o' := by
    show aux_sym_1850 _ (Z o) = aux_sym_1850 _ (Z o')
    rw [h]
  unfold auxDef_7175
  rw [e]

theorem aux_lem_20829 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (h : auxDef_10189 Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := aux_sym_5944
  exact ⟨I, fun o o' h_step_49727 => h o o' (hI h_step_49727)⟩

theorem le_of_alg_hom_nnreal_lem_3 (w : AuxNs1686 L) (p : aux_sym_360 L) {sc : AuxStruct286} {ν : Type} [Fintype ν] [DecidableEq ν] {aux_sym_4014 : ν → ℕ}
    [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172)
    (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (hX : AuxNs2909 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (h_step_33559 : aux_sym_1974 p ∣ aux_sym_4014 y)
    {κ : Type} [Fintype κ] [DecidableEq κ] (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ)
    (hα₀ : pos α₀ = x) (hy : y ∉ Set.range pos) (s : κ → ℝ≥0) :
    (w.aux_sym_195 p).b (Λ.aux_sym_283 X) ((w.aux_sym_195 p).aux_sym_344 (aux_sym_4646 w.W (Function.update (fun α => auxDef_7175 p (X (pos α))) α₀
        (fun o => auxDef_7175 p (X x) o - auxDef_7175 p (X y) o)) s)) ≤
      (w.aux_sym_195 p).b (Λ.aux_sym_283 X) (nnrealDef_74 w p X (Function.update pos α₀ y) s) := by
  classical
  haveI : w.W.IsDense := aux_sym_9833.Field.Ext.aux_lem_6289 w.toExt
  obtain ⟨h_step_45997, -⟩ := aux_iff_lem_1763.1 hX
  have hcg : ∀ γ γ' : ν, γ = γ' → auxDef_7175 p (X γ) = auxDef_7175 p (X γ') := by rintro γ _ rfl; rfl
  have hpx : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have hpy : ∀ α, pos α ≠ y := fun α h => hy ⟨α, h⟩
  have hsub : ∀ (S : Finset ν) (γ : ν) (hγ : γ ∈ S) {o o' : aux_sym_1797},
      (fun (δ : S) => X δ o) = (fun (δ : S) => X δ o') → X γ o = X γ o' :=
    fun S γ hγ o o' h => congrFun h ⟨γ, hγ⟩
  set D : aux_sym_1797 → aux_sym_7243 p.1.P := fun o => auxDef_7175 p (X x) o - auxDef_7175 p (X y) o with hD
  set Z₁ : κ → aux_sym_1797 → aux_sym_7243 p.1.P := Function.update (fun α => auxDef_7175 p (X (pos α))) α₀ D with h_step_36164
  set Z₂ : κ → aux_sym_1797 → aux_sym_7243 p.1.P := Function.update (fun α => auxDef_7175 p (X (pos α))) α₀ (auxDef_7175 p (X y)) with h_step_20845
  set Z' : κ → aux_sym_1797 → Option (aux_sym_8728 w.D (aux_sym_4014 x)) := fun α o => if α = α₀ then some (X x o) else none with hZ'
  let S : κ → Finset ν := fun α => if α = α₀ then {x, y} else {pos α}
  have hS : Pairwise fun α β => Disjoint (S α) (S β) := by
    intro α β hαβ
    by_cases hα : α = α₀
    · have hβ : β ≠ α₀ := fun h => hαβ (hα.trans h.symm)
      simp only [S, if_pos hα, if_neg hβ, Finset.disjoint_singleton_right, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hpx β hβ, hpy β⟩
    · by_cases hβ : β = α₀
      · simp only [S, if_neg hα, if_pos hβ, Finset.disjoint_singleton_left, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hpx α hα, hpy α⟩
      · simp only [S, if_neg hα, if_neg hβ, Finset.disjoint_singleton_left, Finset.mem_singleton]
        exact hpos.ne hαβ
  have hxS : x ∈ S α₀ := by simp [S]
  have hyS : y ∈ S α₀ := by simp [S]
  have hpS : ∀ α, α ≠ α₀ → pos α ∈ S α := fun α hα => by simp [S, hα]
  have hf₁ : ∀ α, auxDef_10189 (fun o => (Z₁ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [h_step_36164, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, hD, aux_eq_lem_6730 p (X x) hx',
        aux_eq_lem_6730 p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [h_step_36164, hZ', Function.update_of_ne hα, if_neg hα, aux_eq_lem_6730 p (X (pos α)) hp']
  have hf₂ : ∀ α, auxDef_10189 (fun o => (Z₂ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [h_step_20845, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, aux_eq_lem_6730 p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [h_step_20845, hZ', Function.update_of_ne hα, if_neg hα, aux_eq_lem_6730 p (X (pos α)) hp']
  have h_step_44767 : ∀ α, auxDef_10189 (Z₁ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₁ α o o' h)
  have h_step_17534 : ∀ α, auxDef_10189 (Z₂ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₂ α o o' h)
  have hP₁ : AuxNs2970 fun α => aux_sym_352 (Z₁ α) (Z' α) := of_finset_lem_309 hX _ S hS hf₁
  have hP₂ : AuxNs2970 fun α => aux_sym_352 (Z₂ α) (Z' α) := of_finset_lem_309 hX _ S hS hf₂
  have hxy' : Indep (X x) (X y) :=
    of_finset_lem_211 hX (S := {x}) (S' := {y}) (by simp [hxy]) (fun o o' h => hsub _ x (by simp) h)
      (fun o o' h => hsub _ y (by simp) h)
  have h_step_38864 : auxDef_10189 (Z' α₀) (X x) := fun o o' h => by simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, h]
  have hi₁ : ∀ α, Indep (Z₁ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      have h0 : Indep D (X x) := aux_lem_24752 w p (aux_sym_3104.2 ⟨h_step_45997 x, h_step_45997 y, hxy'⟩) h_step_33559
      refine h0.mono ?_ h_step_38864
      intro o o' h
      simp only [h_step_36164, Function.update_self]
      exact h
    · refine of_finset_lem_211 hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [h_step_36164, Function.update_of_ne hα]
        exact aux_eq_lem_6730 p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  have hi₂ : ∀ α, Indep (Z₂ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      refine (hxy'.symm.mono ?_ h_step_38864)
      intro o o' h
      simp only [h_step_20845, Function.update_self]
      exact aux_eq_lem_6730 p _ h
    · refine of_finset_lem_211 hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [h_step_20845, Function.update_of_ne hα]
        exact aux_eq_lem_6730 p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  obtain ⟨B, hB, h_step_43842⟩ := AuxNs2909.aux_lem_17258 (h_step_45997 x)
    (of_finset_lem_211 hX (S := {x}) (S' := Finset.univ.erase x)
      (Z' := fun o (γ : (Finset.univ.erase x : Finset ν)) => X γ o) (by simp)
      (fun o o' h => hsub _ x (by simp) h) (fun o o' h => h))
  have htop : B.top w.W = aux_sym_9505 w.W (X x) := by
    show w.W.F (aux_sym_1917.F B.aux_sym_353) = w.W.F (aux_sym_1917.F (Setoid.ker (X x)))
    rw [hB]
  have h_step_22288 : aux_sym_4646 w.W Z' s = s α₀ • B.top w.W := by
    rw [htop]
    unfold aux_sym_4646
    rw [aux_eq_lem_3505 (Finset.mem_univ α₀) (fun i _ hi => by simp only [hZ', if_neg hi, aux_eq_zero_lem_579, aux_sym_10020.eq_zero_of_nnreal_lem])]
    simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte]
    congr 1
    exact aux_eq_lem_12077 (fun o o' h => congrArg some h) (fun o o' h => Option.some_injective _ h)
  have he : aux_sym_4646 w.W Z₁ s ⊞₂ s α₀ • B.top w.W = aux_sym_4646 w.W Z₂ s ⊞₂ s α₀ • B.top w.W := by
    rw [← h_step_22288, ← aux_sym_9833.Field.AuxNs305.eq_of_nnreal_lem_532 (h := w.toAuxStruct6) Z₁ Z' hP₁ hi₁ s,
      ← aux_sym_9833.Field.AuxNs305.eq_of_nnreal_lem_532 (h := w.toAuxStruct6) Z₂ Z' hP₂ hi₂ s]
    unfold aux_sym_4646
    refine AuxNs2796.aux_eq_lem_11186 fun j _ => ?_
    by_cases hj : j = α₀
    · subst hj
      congr 1
      refine aux_eq_lem_12077 ?_ ?_
      · intro o o' h
        simp only [h_step_36164, h_step_20845, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, aux_eq_lem_6730 p (X x) h2, h1]
      · intro o o' h
        simp only [h_step_36164, h_step_20845, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, aux_eq_lem_6730 p (X x) h2] at h1
        exact sub_right_inj.1 h1
    · simp only [h_step_36164, h_step_20845, Function.update_of_ne hj]
  have hR : nnrealDef_74 w p X (Function.update pos α₀ y) s = (w.aux_sym_195 p).aux_sym_344 (aux_sym_4646 w.W Z₂ s) := by
    unfold nnrealDef_74
    congr 2
    funext α
    by_cases hα : α = α₀
    · subst hα
      rw [hcg _ _ (Function.update_self _ y pos)]
      simp only [h_step_20845, Function.update_self]
    · rw [hcg _ _ (Function.update_of_ne hα y pos)]
      simp only [h_step_20845, Function.update_of_ne hα]
  rw [hR]
  rcases eq_or_ne (s α₀) 0 with hs0 | hs0
  · have h12 : aux_sym_4646 w.W Z₁ s = aux_sym_4646 w.W Z₂ s := by
      unfold aux_sym_4646
      refine AuxNs2796.aux_eq_lem_11186 fun j _ => ?_
      by_cases hj : j = α₀
      · subst hj
        rw [hs0, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.nnreal_eq_zero_lem_2]
      · simp only [h_step_36164, h_step_20845, Function.update_of_ne hj]
    rw [h12]
  have h_step_14051 : ∀ γ, γ ≠ x → B.auxDef_7216 (X γ) := by
    intro γ hγ
    refine ⟨(h_step_45997 γ).1, le_trans h_step_43842.2 (aux_le_lem_491 ?_)⟩
    exact fun o o' h => hsub _ γ (by simp [hγ]) h
  have h_step_6368 : ∀ γ, γ ≠ x → B.aux_sym_10349 w.W (aux_sym_9505 w.W (auxDef_7175 p (X γ))) := by
    intro γ hγ
    have hf : auxDef_10189 (auxDef_7175 p (X γ)) (X γ) := fun o o' h => aux_eq_lem_6730 p _ h
    have hl : Loc (auxDef_7175 p (X γ)) := aux_lem_20829 (h_step_45997 γ).1 hf
    exact aux_sym_34.aux_sym_90 (aux_sym_9660 hl) ⟨hl, le_trans (h_step_14051 γ hγ).2 (aux_le_lem_491 hf)⟩
  have hcone : AuxNs5943 {u : w.W.M.F | B.aux_sym_10349 w.W u} := (aux_sym_788.aux_lem_32861 B).1
  have hkx : aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (aux_sym_4646 w.W Z₂ s) := by
    refine aux_sym_788.aux_lem_1993 ?_
    show aux_sym_4518 Finset.univ (fun j => s j • aux_sym_9505 w.W (Z₂ j)) ∈ {u : w.W.M.F | B.aux_sym_10349 w.W u}
    refine hcone.aux_sym_4518 fun j _ => hcone.smul _ _ ?_
    by_cases hj : j = α₀
    · subst hj
      simp only [h_step_20845, Function.update_self]
      exact h_step_6368 y (Ne.symm hxy)
    · simp only [h_step_20845, Function.update_of_ne hj]
      exact h_step_6368 (pos j) (hpx j hj)
  have hkp : ∀ γ, aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ = x
    · subst hγ
      exact aux_sym_788.aux_lem_21342 (aux_lem_19688 hB (Λ.fix _ _ (h_step_45997 _)))
    · exact aux_sym_788.aux_lem_1993 (aux_sym_34.aux_sym_90 (Λ.fix γ (X γ) (h_step_45997 γ)) (h_step_14051 γ hγ))
  have h_step_25358 : aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (Λ.aux_sym_283 X) := by
    have aux_sym_5270 : aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (0 : w.W.M.F) := aux_sym_788.aux_lem_1993 hcone.zero
    show aux_sym_6440.AuxNs5301 _ _ (aux_sym_4518 Finset.univ fun γ => Λ.part γ (X γ))
    unfold aux_sym_4518
    generalize (Finset.univ : Finset ν).toList = l
    induction l with
    | nil => exact aux_sym_5270
    | cons a l ih => exact aux_lem_11938 w.toAuxStruct6 B (hkp a) ih
  have h_step_24673 : (Λ.aux_sym_283 X).aux_sym_181 = 0 :=
    AuxNs3846.aux_sym_181 (aux_lem_27331 (h := w.toAuxStruct6) (fun γ => Λ.part γ (X γ)) (fun γ => Λ.aux_sym_3123 γ (X γ) (h_step_45997 γ))
      (Finset.univ : Finset ν).toList)
  obtain ⟨h_step_19063, h_step_51500⟩ := of_nnreal_lem_214 w.toAuxStruct6 B hs0 hkx
  have h_step_39706 := (of_nnreal_lem_214 w.toAuxStruct6 B hs0 h_step_25358).2
  have hx : aux_sym_9833.Field.AuxNs305.AuxNs6591 w.toAuxStruct6 (aux_sym_4646 w.W Z₁ s) :=
    aux_sym_9833.Field.AuxNs305.of_nnreal_lem_165 Z₁ (of_finset_lem_309 hX Z₁ S hS h_step_44767) s
  have hx' : aux_sym_9833.Field.AuxNs305.AuxNs6591 w.toAuxStruct6 (aux_sym_4646 w.W Z₂ s) :=
    aux_sym_9833.Field.AuxNs305.of_nnreal_lem_165 Z₂ (of_finset_lem_309 hX Z₂ S hS h_step_17534) s
  have hT : aux_sym_9833.Field.AuxNs305.AuxNs6591 w.toAuxStruct6 (s α₀ • B.top w.W) := by
    rw [htop]
    exact (aux_sym_9833.Field.AuxNs305.aux_lem_23461 (h_step_45997 x).1).smul _
  have hT' : aux_sym_9833.Field.AuxNs305.AuxNs6591 w.toAuxStruct6 (s α₀ • B.aux_sym_191 w.W) := (aux_sym_9833.Field.AuxNs305.aux_lem_8548 B).smul _
  exact aux_sym_9833.Field.AuxNs305.aux_le_lem_831 p hx hx' hT hT' h_step_19063 he h_step_51500 h_step_39706 h_step_24673

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs117
