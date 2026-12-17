module
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Galois.GaloisNumberFieldDist18
public import Proofs.Metric.DistLogNnreal11
public import Proofs.Metric.DistNnrealFinsetEq15
public import Proofs.Galois.GaloisNumberFieldDistLe45
public import Proofs.Galois.GaloisNumberFieldDist19
public import Proofs.Finset.NnrealFinsetCard20
public import Proofs.General.Nnreal46
public import Proofs.Measure.MeasurePrimeFilterLe15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace aux_sym_9833.Field.AuxNs305.AuxNs5402
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem of_finset_lem_207 {Δ : Type} {Z : aux_sym_1797 → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (h0 : aux_sym_1256.aux_sym_34 Z (0 : w.W.M.F)) (hu : ∀ i ∈ s, aux_sym_1256.aux_sym_34 Z (u i)) :
    aux_sym_1256.aux_sym_34 Z (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have key : ∀ l : List σ, (∀ i ∈ l, aux_sym_1256.aux_sym_34 Z (u i)) →
      aux_sym_1256.aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact AuxNs1721.aux_sym_459 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem of_finset_lem_358 {σ : Type} (s : Finset σ) {u : σ → w.W.M.F} (h0 : AuxNs3846 (0 : w.W.M.F))
    (hu : ∀ i ∈ s, AuxNs3846 (u i)) : AuxNs3846 (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have key : ∀ l : List σ, (∀ i ∈ l, AuxNs3846 (u i)) → AuxNs3846 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.aux_lem_1820 w.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

end aux_sym_9833.Field.AuxNs305.AuxNs5402

namespace aux_sym_9833.Field.AuxNs305.AuxNs4267
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem le_of_nnreal_lem_73 (p : aux_sym_360 L) {Γ₁ : Type} {W₁ : aux_sym_1797 → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, aux_sym_1797 → Θ α} (hV : AuxNs2909 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : AuxNs3846 Λ) (h_step_54117 : aux_sym_1256.aux_sym_34 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, aux_sym_1797 → Γ α} (hE : ∀ α, auxDef_10189 (E α) W₁) (h_step_53596 : AuxNs2970 E) (s : κ → ℝ≥0) :
    (w.aux_sym_195 p).b Λ ((w.aux_sym_195 p).aux_sym_344 (aux_sym_9833.aux_sym_4646 w.W (fun α => aux_sym_352 (E α) (V α)) s)) ≤
      (w.aux_sym_195 p).b Λ ((w.aux_sym_195 p).aux_sym_344 (aux_sym_9833.aux_sym_4646 w.W E s)) := by
  classical
  have hK : ∃ c : L, c ≠ 0 ∧ c ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  set Z' := AuxNs5402.auxDef_1656 E V with hZ'
  have h_step_12450 : AuxNs2970 Z' := AuxNs5402.aux_lem_31037 hV hVW hE h_step_53596
  have h_step_30074 : ∀ j, Loc (Z' j) := h_step_12450.1
  set aux_sym_569 : Finset κ → κ ⊕ κ → ℝ≥0 := fun S => Sum.elim s fun α => if α ∈ S then s α else 0 with htS
  have h_step_16059 : aux_sym_9833.aux_sym_4646 w.W (fun α => aux_sym_352 (E α) (V α)) s = aux_sym_9833.aux_sym_4646 w.W Z' (aux_sym_569 Finset.univ) := by
    have hα : ∀ α, s α • aux_sym_9505 w.W (aux_sym_352 (E α) (V α)) =
        aux_sym_9833.aux_sym_4646 w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) := by
      intro α
      rw [aux_sym_9833.eq_of_nnreal_lem_318]
      have h := aux_sym_9833.aux_eq_lem_14283 w.W h_step_12450 h_step_30074 (i := Sum.inl α) (j := Sum.inr α) Sum.inl_ne_inr
      rw [← h]
      rfl
    unfold aux_sym_9833.aux_sym_4646
    rw [show (fun α => s α • aux_sym_9505 w.W (aux_sym_352 (E α) (V α))) = fun α =>
        aux_sym_9833.aux_sym_4646 w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) from funext hα]
    rw [aux_sym_9833.sum_eq_of_nnreal_finset_lem_13 w.W hK h_step_12450 h_step_30074]
    unfold aux_sym_9833.aux_sym_4646
    congr 2
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  have h_step_4591 : aux_sym_9833.aux_sym_4646 w.W E s = aux_sym_9833.aux_sym_4646 w.W Z' (aux_sym_569 ∅) := by
    have hα : ∀ α, s α • aux_sym_9505 w.W (E α) = aux_sym_9833.aux_sym_4646 w.W Z' (Pi.single (Sum.inl α) (s α)) := by
      intro α
      rw [aux_sym_9833.eq_of_nnreal_lem_437]
      rfl
    conv_lhs => unfold aux_sym_9833.aux_sym_4646
    rw [show (fun α => s α • aux_sym_9505 w.W (E α)) = fun α => aux_sym_9833.aux_sym_4646 w.W Z' (Pi.single (Sum.inl α) (s α)) from
      funext hα]
    rw [aux_sym_9833.sum_eq_of_nnreal_finset_lem_13 w.W hK h_step_12450 h_step_30074]
    congr 1
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  rw [h_step_16059, h_step_4591]
  have hF0 : ∀ {Δ : Type} (aux_sym_1443 : aux_sym_1797 → Δ), auxDef_10189 W₁ aux_sym_1443 → aux_sym_1256.aux_sym_34 aux_sym_1443 (0 : w.W.M.F) := by
    intro Δ aux_sym_1443 hW
    have h := AuxNs1721.of_nnreal_lem_478 (aux_sym_34.mono (aux_sym_9660 (W := w.W) hW₁) hW) (0 : ℝ≥0)
    rwa [aux_sym_10020.zero_smul'] at h
  have aux_sym_6804 : AuxNs3846 (0 : w.W.M.F) := by
    have h := (aux_lem_13361 (W := w.W) hW₁).smul (0 : ℝ≥0)
    rwa [aux_sym_10020.zero_smul'] at h
  have key : ∀ S : Finset κ, (w.aux_sym_195 p).b Λ ((w.aux_sym_195 p).aux_sym_344 (aux_sym_9833.aux_sym_4646 w.W Z' (aux_sym_569 S))) ≤
      (w.aux_sym_195 p).b Λ ((w.aux_sym_195 p).aux_sym_344 (aux_sym_9833.aux_sym_4646 w.W Z' (aux_sym_569 ∅))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert a S ha ih =>
      refine le_trans ?_ ih
      have hsplit : aux_sym_569 (insert a S) = aux_sym_569 S + Pi.single (Sum.inr a) (s a) := by
        funext j
        rcases j with β | β
        · simp [htS, Pi.single_apply]
        · by_cases hβ : β = a
          · subst hβ
            simp [htS, ha]
          · simp [htS, hβ, Pi.single_apply]
      rw [hsplit, aux_sym_9833.aux_eq_lem_13344 w.W hK h_step_12450 h_step_30074, aux_sym_9833.eq_of_nnreal_lem_437]
      set aux_sym_1443 : aux_sym_1797 → Γ₁ × (∀ β : {β : κ // β ≠ a}, Θ β.1) := aux_sym_352 W₁ fun o β => V β.1 o with h_step_10056
      have hW : auxDef_10189 W₁ aux_sym_1443 := fun o o' h => congrArg Prod.fst h
      have hind : Indep (V a) aux_sym_1443 := AuxNs5402.aux_ne_lem_97 hV hVW a
      have h_step_18800 : aux_sym_1256.aux_sym_34 aux_sym_1443 (aux_sym_9833.aux_sym_4646 w.W Z' (aux_sym_569 S)) := by
        unfold aux_sym_9833.aux_sym_4646
        refine AuxNs5402.of_finset_lem_207 w _ (hF0 aux_sym_1443 hW) ?_
        intro j _
        rcases j with α | β
        · exact AuxNs1721.of_nnreal_lem_478 (aux_sym_34.mono (aux_sym_9660 (W := w.W) (h_step_30074 (Sum.inl α)))
            fun o o' h => hE α o o' (congrArg Prod.fst h)) _
        · by_cases hβ : β ∈ S
          · have aux_sym_8036 : β ≠ a := fun h => ha (h ▸ hβ)
            exact AuxNs1721.of_nnreal_lem_478 (aux_sym_34.mono (aux_sym_9660 (W := w.W) (h_step_30074 (Sum.inr β)))
              fun o o' h => congrFun (congrArg Prod.snd h) ⟨β, aux_sym_8036⟩) _
          · have h0 : aux_sym_569 S (Sum.inr β) = 0 := by simp [htS, hβ]
            rw [h0, aux_sym_10020.zero_smul']
            exact hF0 aux_sym_1443 hW
      have h_step_43398 : AuxNs3846 (aux_sym_9833.aux_sym_4646 w.W Z' (aux_sym_569 S)) := by
        unfold aux_sym_9833.aux_sym_4646
        exact AuxNs5402.of_finset_lem_358 w _ aux_sym_6804 fun j _ => (aux_lem_13361 (W := w.W) (h_step_30074 j)).smul _
      exact le_of_nnreal_lem_54 (aux_lem_15449 w.toAuxStruct6) p (AuxNs5402.aux_lem_9280 hV a) hind h_step_18800 h_step_43398
        (aux_sym_34.mono h_step_54117 hW) hΛ (s a)
  exact key Finset.univ

end aux_sym_9833.Field.AuxNs305.AuxNs4267
