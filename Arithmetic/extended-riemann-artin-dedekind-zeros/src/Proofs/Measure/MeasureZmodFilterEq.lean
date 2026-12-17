module
public import Proofs.Measure.MeasureZmodFilterLe2
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureZmodPrimeEq25
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909.AuxNs6680

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

section Origin

variable {w : aux_sym_9833.AuxNs1686}

private lemma dist_eq_lem_90 (p : w.A.M.F) : aux_sym_2804 p = dist p 0 := by
  rw [← dist_eq_lem_127 (0 : w.A.M.F) p, aux_sym_3680, dist_comm]

private lemma finset_eq_zero_lem_3 : H (aux_sym_9859 (∅ : Finset aux_sym_247)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset aux_sym_247)) → Fin (AuxClass.size (n : aux_sym_247))),
      (aux_sym_297 fun ω => aux_sym_9859 (∅ : Finset aux_sym_247) ω = c) = 1 := by
    intro c
    have : (fun ω => aux_sym_9859 (∅ : Finset aux_sym_247) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [aux_sym_297]
  simp [hs]

private lemma aux_lem_27394 {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_34 Z (0 : w.A.M.F) := aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 Z

private lemma eq_zero_of_nnreal_lem_3 (θ : ℝ≥0) : aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 θ (0 : w.A.M.F)) = 0 := by
  have hB : (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247)).Is (aux_sym_9859 (∅ : Finset aux_sym_247)) := by
    rw [aux_sym_1069.iff_of_finset_lem_31]
    ext a b
    unfold aux_sym_4249.aux_sym_3124
    exact Iff.rfl
  rw [aux_eq_lem_11924 hB (aux_lem_27394 _) θ]
  have hneg : aux_sym_2804 (finsetDef_215 w.A.toAuxStruct53 (∅ : Finset aux_sym_247)) = 0 := by
    have h2 := (eq_of_finset_lem_109 (W := w.A.toAuxStruct53) (∅ : Finset aux_sym_247)).2
    rw [finset_eq_zero_lem_3] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247)) = finsetDef_215 w.A.toAuxStruct53 ∅ := by
    simp [aux_sym_788.aux_sym_191, aux_sym_788.aux_decl_51]
  refine le_antisymm ?_ (aux_sym_6881 _)
  calc aux_sym_2804 (aux_decl_921 (aux_sym_9859 ∅) (0 ⊞₂ θ • aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 ∅)))
      ≤ aux_sym_2804 (0 ⊞₂ θ • aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247))) := Lift.aux_le_lem_8409 _ _
    _ ≤ aux_sym_2804 (0 : w.A.M.F) + aux_sym_2804 (θ • aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247))) :=
        aux_sym_4249.aux_sym_1256.AuxNs423.aux_le_lem_3726 _ _
    _ = 0 := by rw [aux_eq_zero_lem_2150, aux_eq_lem_14871, hB', hneg]; simp

private lemma aux_lem_27485 (R : ℝ) (hR : 0 ≤ R) : aux_sym_740 (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [aux_sym_6440.aux_sym_8603, show -R ≤ 0 by linarith]
  · intro a ha
    simp [aux_sym_6440.aux_sym_8603, show ¬ a ≤ 0 by intro h; linarith]

private lemma aux_lem_10081 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma aux_eq_lem_10179 {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

private lemma eq_of_nnreal_lem_343 {Γ Φ : Type} [Fintype Γ] (c : ℝ≥0) (v : AuxNs269)
    (T : Γ → Φ × Fin (0 + 1) → ℤ) : AuxStruct302.smul c (auxDef_66 (w := w) 0 v T) = AuxNs207.aux_sym_256 := by
  apply aux_eq_lem_10179
  funext X
  show c • finsetDef_102 (w := w) v T X = 0
  simp [finsetDef_102, aux_sym_4518]

end Origin

section aux_sym_2191

variable {w : aux_sym_9833.AuxNs1686} {κ aux_sym_10933 : ℕ} [NeZero aux_sym_10933] {ϖ : ℝ≥0} {R : ℕ}

private lemma dist_finset_le_lem_10 (hϖ : 0 < ϖ) (X : aux_sym_1797 → aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933) (hX : AuxNs2909 X) :
    dist ((aux_sym_10576 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have hl : (fun i : Fin 3 => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i))
      (auxDef_66 (w := w) 0 (aux_sym_1160 i) (finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933))) =
      fun _ => (AuxNs207.aux_sym_256 : AuxStruct302 w (aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933)) :=
    funext fun i => eq_of_nnreal_lem_343 _ _ _
  have h2 : AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R
      fun _ => (AuxNs207.aux_sym_256 : AuxStruct302 w (aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933))) AuxNs207.aux_sym_256 (2 * 0 + 22 / ϖ) := by
    refine AuxNs207.of_nnreal_lem_450 aux_sym_11033 aux_lem_10081 (by norm_num) hϖ AuxNs207.aux_sym_256 (fun Y hY => ?_)
    exact ⟨0, aux_lem_27485 _ (by positivity), by simp [AuxNs207.aux_sym_256]⟩
  have e2 := h2 X hX
  have hz : (AuxNs207.aux_sym_256 : AuxStruct302 w (aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933)).Y X = 0 := rfl
  rw [hz] at e2
  show dist ((3 : ℝ≥0) • (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i))
      (auxDef_66 (w := w) 0 (aux_sym_1160 i) (finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933))).Y X) 0 ≤ _
  rw [hl, ← dist_eq_lem_90, aux_eq_lem_14871, dist_eq_lem_90]
  have aux_sym_7858 : (66 : ℝ) / ϖ = 3 * (22 / ϖ) := by ring
  rw [aux_sym_7858]
  push_cast
  linarith

private lemma finset_lem_38 (hϖ : 0 < ϖ) :
    AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R) AuxNs207.aux_sym_256 (66 / ϖ) :=
  fun X hX => dist_finset_le_lem_10 hϖ X hX

private lemma dist_finset_le_lem_2 (hϖ : 0 < ϖ) (X : aux_sym_1797 → aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933) (hX : AuxNs2909 X) :
    dist ((aux_sym_2578 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have h1 : dist ((aux_sym_2578 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R).Y X)
      ((AuxNs207.aux_sym_1960 (5 * ((0 : ℕ) : ℝ≥0)) (AuxNs207.aux_sym_256 : AuxStruct302 w (aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933))).Y X) ≤
      66 / ϖ :=
    AuxNs207.aux_sym_7087.aux_sym_1960 _ (finset_lem_38 hϖ) X hX
  have h0 : dist ((AuxNs207.aux_sym_1960 (5 * ((0 : ℕ) : ℝ≥0))
      (AuxNs207.aux_sym_256 : AuxStruct302 w (aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933))).Y X) 0 = 0 := by
    show dist (aux_sym_23 w.A.toAuxStruct53 _ 0) 0 = 0
    rw [← dist_eq_lem_90]
    exact eq_zero_of_nnreal_lem_3 _
  have h3 := dist_triangle ((aux_sym_2578 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R).Y X)
    ((AuxNs207.aux_sym_1960 (5 * ((0 : ℕ) : ℝ≥0)) (AuxNs207.aux_sym_256 : AuxStruct302 w (aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933))).Y X) 0
  exact (le_trans h3 (add_le_add h1 h0.le)).trans_eq (add_zero _)

private lemma bijective_of_zmod_lem {N₁ : ℕ} (D : AuxStruct196 κ 0 → ZMod N₁) :
    Function.Bijective fun a : aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 => zmodFinsetDef_5 a D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => (b.1, fun α => b.2 α - ((D α).val : ZMod aux_sym_10933)), fun a => ?_, fun b => ?_⟩
  · simp [zmodFinsetDef_5, zmodDef_292]
  · refine Prod.ext rfl (funext fun α => ?_)
    show b.2 α - ((D α).val : ZMod aux_sym_10933) + ((D α).val : ZMod aux_sym_10933) = b.2 α
    ring

private lemma zmod_finset_lem {N₁ : ℕ} [NeZero N₁] :
    AuxNs234 fun p : aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 × (AuxStruct196 κ 0 → ZMod N₁) => zmodFinsetDef_5 p.1 p.2 := by
  intro c
  have e : {p : aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 × (AuxStruct196 κ 0 → ZMod N₁) // zmodFinsetDef_5 p.1 p.2 = c} ≃
      (AuxStruct196 κ 0 → ZMod N₁) :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((c.1, fun α => c.2 α - ((d α).val : ZMod aux_sym_10933)), d),
        Prod.ext rfl (funext fun α => by
          show c.2 α - ((d α).val : ZMod aux_sym_10933) + ((d α).val : ZMod aux_sym_10933) = c.2 α
          ring)⟩
      left_inv := fun p => by
        obtain ⟨⟨x, d⟩, h⟩ := p
        subst h
        apply Subtype.ext
        simp [zmodFinsetDef_5, zmodDef_292]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, mul_comm]
  exact (Fintype.card_prod _ _).symm

end aux_sym_2191

theorem nnreal_finset_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {κ aux_sym_10933 N₁ : ℕ} [NeZero aux_sym_10933] [NeZero N₁] {ϖ : ℝ≥0}
    {R i₀ kl aux_sym_2565 : ℕ} {o : ℝ} (hϖ : 0 < ϖ) (ho : 1000 / (ϖ : ℝ) ≤ o) :
    AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R)
        (AuxNs207.nnreal_aux (5 * ((0 : ℕ) : ℝ≥0)) id (aux_sym_2578 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R)) o ∧
    ∀ ζ : ∀ α : AuxStruct196 κ 0, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
      Le (zmodFinsetDef_5 (𝓔 := ({0} : Finset (AuxStruct196 κ 0 → ℤ))) (N₁ := N₁)) (aux_sym_2578 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R)
        (AuxStruct302.smul (5 * ((0 : ℕ) : ℝ≥0)) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) o := by
  have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
  have h_step_40492 : (66 : ℝ) / ϖ = 66 * (1 / ϖ) := by ring
  have h_step_8931 : (1000 : ℝ) / ϖ = 1000 * (1 / ϖ) := by ring
  have h5 : (5 * ((0 : ℕ) : ℝ≥0)) = 0 := by simp
  refine ⟨fun X hX => ?_, fun ζ => ⟨fun D => bijective_of_zmod_lem D, fun A X h_step_34477 => ?_⟩⟩
  · show dist ((aux_sym_10576 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R).Y X)
      ((aux_sym_2578 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R).Y X ⊞₂
        (5 * ((0 : ℕ) : ℝ≥0)) • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o)) ≤ o
    rw [h5, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]
    have h1 := dist_finset_le_lem_10 (w := w) (R := R) hϖ X hX
    have h2 := dist_finset_le_lem_2 (w := w) (R := R) hϖ X hX
    have h3 := dist_triangle ((aux_sym_10576 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R).Y X) 0
      ((aux_sym_2578 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R).Y X)
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [h_step_40492] at h1 h2
    rw [h_step_8931] at ho
    linarith
  · have hy : ∀ Z, (AuxStruct302.smul (5 * ((0 : ℕ) : ℝ≥0)) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)).Y Z = 0 := fun Z => by
      show (5 * ((0 : ℕ) : ℝ≥0)) • _ = 0
      rw [h5, aux_sym_10020.nnreal_eq_zero_lem_2]
    rw [hy, aux_sym_4274, aux_sym_4274]
    have hA : AuxNs2909 A := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22755 _ h_step_34477
    have hA' : AuxNs2909 fun o => zmodFinsetDef_5 (A o) (X o) :=
      AuxNs207.aux_lem_24513 (f := fun p : aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 × (AuxStruct196 κ 0 → ZMod N₁) =>
        zmodFinsetDef_5 p.1 p.2) zmod_finset_lem _ h_step_34477
    have h1 := dist_finset_le_lem_2 (w := w) (R := R) hϖ A hA
    have h2 := dist_finset_le_lem_2 (w := w) (R := R) hϖ _ hA'
    have h3 := dist_triangle ((aux_sym_2578 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R).Y A) 0
      ((aux_sym_2578 (w := w) ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 ϖ R).Y fun o => zmodFinsetDef_5 (A o) (X o))
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [h_step_40492] at h1 h2
    rw [h_step_8931] at ho
    linarith

end aux_sym_10207.AuxNs77.AuxNs909.AuxNs6680

