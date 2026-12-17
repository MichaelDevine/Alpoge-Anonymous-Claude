module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodFilterLe34
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Metric.DistLogNnrealLe17
public import Proofs.Metric.DistLogNnrealEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

namespace MeasureZmodNs51

section Vars

variable {Γ₁ Γ₂ : Type}

theorem aux_lem_20829 {Z : aux_sym_1797 → Γ₁} {Z' : aux_sym_1797 → Γ₂} (h : Loc Z) (h' : auxDef_10189 Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => h' x y (hI hxy)⟩

theorem aux_lem_21046 {Z : aux_sym_1797 → Γ₁} {Z' : aux_sym_1797 → Γ₂} (h : Loc Z) (h' : Loc Z') : Loc (aux_sym_352 Z Z') := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, aux_sym_5952⟩ := h'
  refine ⟨I ∪ J, fun x y hxy => ?_⟩
  have h1 : Z x = Z y := hI fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inl hi)
  have h2 : Z' x = Z' y := aux_sym_5952 fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inr hi)
  show (Z x, Z' x) = (Z y, Z' y)
  rw [h1, h2]

theorem aux_le_lem_857 {P P' : aux_sym_1797 → Prop} (h : ∀ o, P o → P' o) : aux_sym_297 P ≤ aux_sym_297 P' :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

end Vars

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def aux_sym_7565 (v : AuxNs269) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) where
  toFun p := (p.1, zmodDef_66 p.2 (aux_decl_980 v (lift p.1)))
  invFun p := (p.1, zmodDef_66 p.2 (-aux_decl_980 v (lift p.1)))
  left_inv p := Prod.ext rfl (funext fun α => by simp [zmodDef_66])
  right_inv p := Prod.ext rfl (funext fun α => by simp [zmodDef_66])

theorem of_zmod_lem_276 (v : AuxNs269) {X : aux_sym_1797 → ∀ α, ZMod (q' α)} {U : aux_sym_1797 → ∀ α, ZMod (q α)} (h : AuxNs2909 (aux_sym_352 X U)) :
    AuxNs2909 (aux_sym_352 X fun o => zmodDef_66 (U o) (aux_decl_980 v (lift (X o)))) :=
  aux_sym_1069.aux_lem_17925 h (aux_sym_7565 v)

theorem of_zmod_lem_150 (v : AuxNs269) {X : aux_sym_1797 → ∀ α, ZMod (q' α)} {A : aux_sym_1797 → ∀ α, ZMod (q α)}
    (h : AuxNs2909 (aux_sym_352 X A)) : AuxNs2909 (aux_sym_352 X fun o => zmodDef_66 (A o) (-aux_decl_980 v (lift (X o)))) :=
  aux_sym_1069.aux_lem_17925 h (aux_sym_7565 v).symm

def zmodNnrealFinsetDef_24 (ρ₀ : ℝ≥0) (U : aux_sym_1797 → ∀ α, ZMod (q α)) : w.A.M.F :=
  aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (U o)) ⊞₂
    ρ₀ • aux_sym_9505 w.A.toAuxStruct53 U

theorem of_zmod_nnreal_lem_69 (ρ₀ : ℝ≥0) {U : aux_sym_1797 → ∀ α, ZMod (q α)} (hU : Loc U) : aux_sym_34 U (zmodNnrealFinsetDef_24 (w := w) ρ₀ U) := by
  refine AuxNs5947.aux_sym_459 ?_ (AuxNs5947.of_nnreal_lem_478 (aux_sym_9660 hU) ρ₀)
  exact AuxNs5943.aux_sym_4518 (aux_lem_5172 U).1 fun i _ =>
    aux_sym_34.mono (aux_sym_9660 (aux_lem_20829 hU fun _ _ h => congrArg (zmodDef_88 i) h)) fun _ _ h => congrArg (zmodDef_88 i) h

theorem eq_zero_of_zmod_nnreal_lem_14 (ρ₀ : ℝ≥0) {U : aux_sym_1797 → ∀ α, ZMod (q α)} (hU : Loc U) : (zmodNnrealFinsetDef_24 (w := w) ρ₀ U).aux_sym_181 = 0 := by
  unfold zmodNnrealFinsetDef_24
  rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, AuxNs207.aux_eq_zero_lem_1193 _ hU, mul_zero, add_zero, aux_sym_9833.of_finset_lem_230]
  exact Finset.sum_eq_zero fun i _ =>
    AuxNs207.aux_eq_zero_lem_1193 _ (aux_lem_20829 hU fun _ _ h => congrArg (zmodDef_88 i) h)

theorem dist_le_of_zmod_log_lem {T : Type} (π : (∀ α, ZMod (q α)) → T) {U U' : aux_sym_1797 → ∀ α, ZMod (q α)} (hU : Loc U)
    (hU' : Loc U') {τ S : ℝ} (hτ : 0 ≤ τ) (h : aux_sym_297 (fun o => U o ≠ U' o) ≤ τ)
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (aux_sym_9505 w.A.toAuxStruct53 fun o => π (U o)) (aux_sym_9505 w.A.toAuxStruct53 fun o => π (U' o)) ≤ 2 * aux_sym_406 τ S := by
  classical
  have hl : ∀ {V : aux_sym_1797 → ∀ α, ZMod (q α)}, Loc V → Loc fun o => π (V o) := fun hV =>
    aux_lem_20829 hV fun _ _ h => congrArg π h
  have hp : ∀ {V V' : aux_sym_1797 → ∀ α, ZMod (q α)}, aux_sym_297 (fun o => V o ≠ V' o) ≤ τ →
      aux_sym_297 (fun o => π (V o) ≠ id (π (V' o))) ≤ τ := fun hV =>
    (aux_le_lem_857 fun o ho he => ho (by rw [he]; rfl)).trans hV
  have h' : aux_sym_297 (fun o => U' o ≠ U o) ≤ τ :=
    (aux_le_lem_857 fun o ho he => ho he.symm).trans h
  have hc : Real.log ((Finset.univ.image π).card : ℝ) ≤ S := by
    have h1 : ((Finset.univ.image π).card : ℝ) ≤ ∏ α, (q α : ℝ) := by
      have := Finset.card_image_le (s := Finset.univ) (f := π)
      rw [Finset.card_univ, Fintype.card_pi] at this
      simp only [ZMod.card] at this
      exact_mod_cast this
    have h0 : (0 : ℝ) < (Finset.univ.image π).card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty.image π)
    exact (Real.log_le_log h0 h1).trans hS
  exact aux_sym_9833.dist_le_of_log_finset_lem_2 w.A.toAuxStruct53 (hl hU) (hl hU') id id (Finset.univ.image π)
    (Finset.univ.image π) (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _))
    (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _)) hτ (hp h) (hp h') hc hc

theorem dist_le_of_zmod_log_lem_17 (ρ₀ : ℝ≥0) {U U' : aux_sym_1797 → ∀ α, ZMod (q α)} (hU : Loc U) (hU' : Loc U') {τ S : ℝ}
    (hτ : 0 ≤ τ) (h : aux_sym_297 (fun o => U o ≠ U' o) ≤ τ) (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (zmodNnrealFinsetDef_24 (w := w) ρ₀ U) (zmodNnrealFinsetDef_24 ρ₀ U') ≤ 2 * ((r : ℝ) + ρ₀) * aux_sym_406 τ S := by
  have aux_sym_10077 : ∀ i : ℕ, dist (aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (U o))
      (aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (U' o)) ≤ 2 * aux_sym_406 τ S := fun i =>
    dist_le_of_zmod_log_lem (zmodDef_88 i) hU hU' hτ h hS
  have h_step_27684 : dist (aux_sym_9505 w.A.toAuxStruct53 U) (aux_sym_9505 w.A.toAuxStruct53 U') ≤ 2 * aux_sym_406 τ S :=
    dist_le_of_zmod_log_lem id hU hU' hτ h hS
  unfold zmodNnrealFinsetDef_24
  calc _ ≤ dist (aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (U o))
          (aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (U' o)) +
        dist (ρ₀ • aux_sym_9505 w.A.toAuxStruct53 U) (ρ₀ • aux_sym_9505 w.A.toAuxStruct53 U') := aux_sym_10020.dist_lem_19 _ _ _ _
    _ ≤ ∑ i ∈ Finset.range r, dist (aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (U o))
          (aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (U' o)) +
        ρ₀ * dist (aux_sym_9505 w.A.toAuxStruct53 U) (aux_sym_9505 w.A.toAuxStruct53 U') :=
      add_le_add (dist_sum_le_of_finset_lem_2 _ _ _) (le_of_eq (aux_sym_10020.dist_eq_of_nnreal_lem _ _ _))
    _ ≤ ∑ _i ∈ Finset.range r, 2 * aux_sym_406 τ S + ρ₀ * (2 * aux_sym_406 τ S) :=
      add_le_add (Finset.sum_le_sum fun i _ => aux_sym_10077 i) (mul_le_mul_of_nonneg_left h_step_27684 ρ₀.2)
    _ = 2 * ((r : ℝ) + ρ₀) * aux_sym_406 τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem eq_of_zmod_nnreal_lem_70 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α))) {X : aux_sym_1797 → ∀ α, ZMod (q' α)}
    {U : aux_sym_1797 → ∀ α, ZMod (q α)} (h : AuxNs2909 (aux_sym_352 X U)) :
    (aux_sym_201 q' v ρ₀ Y).Y X = aux_decl_921 X (Y.Y (fun o => zmodDef_66 (U o) (aux_decl_980 v (lift (X o)))) ⊞₂ zmodNnrealFinsetDef_24 ρ₀ U) :=
  AuxNs207.aux_eq_lem_14559 (zmodNnrealDef_32 v ρ₀ Y) X U h

theorem of_zmod_nnreal_lem_45 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α))) {X : aux_sym_1797 → ∀ α, ZMod (q' α)}
    {A : aux_sym_1797 → ∀ α, ZMod (q α)} (h : AuxNs2909 (aux_sym_352 X A)) :
    (aux_sym_201 q' v ρ₀ Y).Y X =
      aux_decl_921 X (Y.Y A ⊞₂ zmodNnrealFinsetDef_24 ρ₀ fun o => zmodDef_66 (A o) (-aux_decl_980 v (lift (X o)))) := by
  rw [eq_of_zmod_nnreal_lem_70 v ρ₀ Y (of_zmod_lem_150 v h)]
  have hb : (fun o => zmodDef_66 (zmodDef_66 (A o) (-aux_decl_980 v (lift (X o)))) (aux_decl_980 v (lift (X o)))) = A :=
    funext fun o => funext fun α => by simp [zmodDef_66]
  rw [hb]

end MeasureZmodNs51

open MeasureZmodNs51

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem of_zmod_nnreal_lem_5 (v : AuxNs269) (ρ₀ : ℝ≥0) {Y Y' : AuxStruct302 w (∀ α, ZMod (q α))} {e : ℝ} (h : aux_sym_7087 Y Y' e) :
    aux_sym_7087 (aux_sym_201 q' v ρ₀ Y) (aux_sym_201 q' v ρ₀ Y') e := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := aux_lem_9289 (∀ α, ZMod (q α)) hX.1
  have h_step_36681 : AuxNs2909 (aux_sym_352 X U) := aux_sym_3104.mpr ⟨hX, hU, hUX.symm⟩
  have hA := aux_sym_1069.aux_sym_10511 (of_zmod_lem_276 v h_step_36681)
  rw [eq_of_zmod_nnreal_lem_70 v ρ₀ Y h_step_36681, eq_of_zmod_nnreal_lem_70 v ρ₀ Y' h_step_36681]
  exact (AuxNs5947.dist_le_lem_83 _ _ _).trans ((AuxNs5947.dist_le_lem_191 _ _ _).trans (h _ hA))

theorem of_zmod_log_lem_3 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    AuxNs462 (aux_sym_201 q' v ρ₀ Y) S (2 * (r + ρ₀)) 0 := by
  intro X X' hX hX' τ h_step_31128 _ hτ
  obtain ⟨A, hA, h_step_34477⟩ := aux_lem_9289 (∀ α, ZMod (q α)) (aux_lem_21046 hX.1 hX'.1)
  have h_step_27813 : AuxNs2909 (aux_sym_352 X A) := aux_sym_3104.mpr
    ⟨hX, hA, (h_step_34477.mono (aux_sym_1069.aux_lem_22342 A) (aux_sym_1069.aux_sym_10186 X X')).symm⟩
  have h_step_15730 : AuxNs2909 (aux_sym_352 X' A) := aux_sym_3104.mpr
    ⟨hX', hA, (h_step_34477.mono (aux_sym_1069.aux_lem_22342 A) (aux_sym_1069.aux_sym_2975 X X')).symm⟩
  have h_step_55675 : ∀ Z : aux_sym_1797 → ∀ α, ZMod (q' α),
      auxDef_10189 (fun o => zmodDef_66 (A o) (-aux_decl_980 v (lift (Z o)))) (aux_sym_352 A Z) := fun Z ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [h1, h2]
  have hloc : ∀ Z : aux_sym_1797 → ∀ α, ZMod (q' α), Loc Z → Loc fun o => zmodDef_66 (A o) (-aux_decl_980 v (lift (Z o))) :=
    fun Z aux_sym_5944 => aux_lem_20829 (aux_lem_21046 hA.1 aux_sym_5944) (h_step_55675 Z)
  have hfix : ∀ Z : aux_sym_1797 → ∀ α, ZMod (q' α), Loc Z →
      aux_sym_34 (aux_sym_352 A Z) (Y.Y A ⊞₂ zmodNnrealFinsetDef_24 ρ₀ fun o => zmodDef_66 (A o) (-aux_decl_980 v (lift (Z o)))) := fun Z aux_sym_5944 =>
    AuxNs5947.aux_sym_459 (aux_sym_34.mono (Y.fix A hA) (aux_sym_1069.aux_sym_10186 A Z))
      (aux_sym_34.mono (of_zmod_nnreal_lem_69 ρ₀ (hloc Z aux_sym_5944)) (h_step_55675 Z))
  rw [of_zmod_nnreal_lem_45 v ρ₀ Y h_step_27813, of_zmod_nnreal_lem_45 v ρ₀ Y h_step_15730,
    ← AuxNs5947.aux_eq_lem_8637 h_step_34477 (aux_sym_1069.aux_sym_10186 X X') (hfix X hX.1),
    ← AuxNs5947.aux_eq_lem_8637 h_step_34477 (aux_sym_1069.aux_sym_2975 X X') (hfix X' hX'.1)]
  have h_step_29987 : aux_sym_297 (fun o => zmodDef_66 (A o) (-aux_decl_980 v (lift (X o))) ≠ zmodDef_66 (A o) (-aux_decl_980 v (lift (X' o))))
      ≤ τ := (aux_le_lem_857 fun o ho he => ho (by rw [he])).trans hτ
  have hd := dist_le_of_zmod_log_lem_17 (w := w) ρ₀ (hloc X hX.1) (hloc X' hX'.1) h_step_31128 h_step_29987 hS
  calc _ ≤ _ := AuxNs5947.dist_le_lem_83 _ _ _
    _ ≤ _ := AuxNs5947.dist_lem_17 _ _ _
    _ ≤ 2 * ((r : ℝ) + ρ₀) * aux_sym_406 τ S := hd
    _ = 0 + 2 * ((r : ℝ) + ρ₀) * aux_sym_406 τ S := (zero_add _).symm

theorem log_lem_4 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) (v : AuxNs269) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : AuxStruct302 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2 ≤ S₁)
    (hD : D + (r + 2) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : AuxNs243 Y R D o) :
    AuxNs243 (aux_sym_201 q' v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2)
      (D + (r + 2) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 3) * δ) := by
  have h0 : 0 ≤ S₁ ^ 6 * Real.log S :=
    mul_nonneg (pow_nonneg (by linarith [hr.fld_2679]) 6) (Real.log_nonneg (by linarith [hr.fld_1307]))
  have hpre := MeasureZmodNs100.log_of_zmod_nnreal_lem_4 (q' := q') hr v ρ₀ hρ hσ h_step_13932 hH (by linarith) (by linarith) h
  refine aux_lem_32701 (log_lem_6 hr (by linarith) (by linarith) hpre) ?_ ?_ ?_
  · linarith [hr.fld_2776]
  · linarith
  · linarith

theorem le_of_zmod_nnreal_lem_15 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α))) :
    aux_sym_1607 (aux_sym_201 q' v ρ₀ Y) ≤ aux_sym_1607 Y := by
  obtain ⟨X, -, -, hX, -⟩ := aux_lem_31689 (∀ α, ZMod (q' α)) ∅
  obtain ⟨U, hU, hUX⟩ := aux_lem_9289 (∀ α, ZMod (q α)) hX.1
  have h_step_36681 : AuxNs2909 (aux_sym_352 X U) := aux_sym_3104.mpr ⟨hX, hU, hUX.symm⟩
  have hA := aux_sym_1069.aux_sym_10511 (of_zmod_lem_276 v h_step_36681)
  rw [AuxNs207.aux_eq_lem_14495 _ X hX, AuxNs207.aux_eq_lem_14495 Y _ hA, eq_of_zmod_nnreal_lem_70 v ρ₀ Y h_step_36681]
  have hQ : aux_decl_921 X (zmodNnrealFinsetDef_24 (w := w) ρ₀ U) = 0 := by
    rw [aux_eq_lem_13788 hUX.symm (of_zmod_nnreal_lem_69 ρ₀ hU.1)]
    have hm := AuxNs57.aux_le_lem_2125 (A := w.A) (zmodNnrealFinsetDef_24 ρ₀ U)
    rw [eq_zero_of_zmod_nnreal_lem_14 ρ₀ hU.1, abs_zero] at hm
    exact aux_sym_10020.aux_iff_lem_479.mp (le_antisymm hm (aux_sym_10020.aux_sym_6881 _))
  calc aux_sym_2804 (aux_decl_921 X (Y.Y _ ⊞₂ zmodNnrealFinsetDef_24 ρ₀ U)) = dist (aux_decl_921 X (Y.Y _ ⊞₂ zmodNnrealFinsetDef_24 ρ₀ U)) (aux_decl_921 X (zmodNnrealFinsetDef_24 ρ₀ U)) := by
        rw [hQ]; rfl
    _ ≤ dist (Y.Y _ ⊞₂ zmodNnrealFinsetDef_24 ρ₀ U) (zmodNnrealFinsetDef_24 ρ₀ U) := AuxNs5947.dist_le_lem_83 _ _ _
    _ = aux_sym_2804 (Y.Y _) := by rw [aux_sym_10020.aux_sym_7494, dist_comm, aux_sym_10020.dist_eq_lem_127]

end aux_sym_10207.aux_sym_86
