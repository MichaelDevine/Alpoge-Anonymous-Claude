module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureNnrealFinset4
import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16
import Proofs.ZMod.ZmodFinsetCard20
import Proofs.Metric.DistLogNnrealEq5
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureLinIndepZmodEq2
import Proofs.Measure.MeasureZmodPrimeEq51
import Proofs.Measure.MeasurePrimeFilterLe12
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def auxDef_13167 (q : Φ × Fin (r + 1) → ℕ) :
    (∀ α : Φ × Fin (r + 1), ZMod (q α)) ≃ ∀ φ : Φ, ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)) where
  toFun A φ β := A (φ, β.2)
  invFun B α := B α.1 ((), α.2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace MeasureZmodNs90

theorem mem_of_list_lem_46 {Γ ι : Type} (Z : aux_sym_1797 → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ auxDef_11741 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ auxDef_11741 w.A Z := by
  induction l with
  | nil => exact (aux_lem_16178 w.A Z).zero
  | cons i l ih => exact (aux_lem_16178 w.A Z).box _ (hu i) _ ih

theorem finset_of_list_lem_2 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, aux_sym_1797 → Γ k} (aux_sym_5944 : AuxNs2970 Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ auxDef_11741 w.A (Z k)) :
    aux_sym_4518 Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => aux_sym_4518 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, aux_sym_10020.aux_sym_4274]
  | cons i l ih =>
    show aux_sym_4518 Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      aux_sym_4518 Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => aux_sym_4518 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((dist_finset_eq_lem_6 w.A aux_sym_5944 (fun k => hu k i)
      fun k => mem_of_list_lem_46 (Z k) l (u k) fun j => hu k j).2).symm

theorem finset_eq_lem_8 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, aux_sym_1797 → Γ k} (aux_sym_5944 : AuxNs2970 Z)
    (s : Finset ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ auxDef_11741 w.A (Z k)) :
    aux_sym_4518 Finset.univ (fun k => aux_sym_4518 s (u k)) = aux_sym_4518 s fun i => aux_sym_4518 Finset.univ fun k => u k i :=
  finset_of_list_lem_2 aux_sym_5944 s.toList u hu

theorem aux_sym_670 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • aux_sym_4518 s x = aux_sym_4518 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact aux_sym_10020.eq_zero_of_nnreal_lem c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [aux_sym_10020.aux_sym_7451, ih]

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem zmod_lem_21 (v : AuxNs269) :
    AuxNs234 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_66 a.2 (aux_decl_980 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zmodDef_66 a.2 (aux_decl_980 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((aux_decl_980 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [zmodDef_66]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zmodDef_66] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem mem_of_zmod_nnreal_lem_3 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α)))
    (X : aux_sym_1797 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : AuxNs2909 X) :
    Y.Y (fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1))) ∈ auxDef_11741 w.A X ∧
      (∀ i, (aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2) ∈ auxDef_11741 w.A X) ∧
      ρ₀ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (X o).2) ∈ auxDef_11741 w.A X := by
  have hu : AuxNs2909 fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1)) := hX.comp (zmod_lem_21 v)
  have hL : ∀ i, Loc fun o => zmodDef_88 i (X o).2 := fun i => hX.1.comp fun x => zmodDef_88 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  refine ⟨⟨(Y.fix _ hu).mono fun ω ω' h => by simp only [h], Y.mean _ hu⟩,
    fun i => ⟨(aux_sym_9660 (hL i)).mono fun ω ω' h => by simp only [h], (aux_lem_13361 (hL i)).aux_sym_181⟩, ?_⟩
  refine ⟨AuxNs1721.of_nnreal_lem_478 ((aux_sym_9660 hL2).mono fun ω ω' h => by simp only [h]) ρ₀, ?_⟩
  rw [aux_sym_6440.aux_sym_1080, (aux_lem_13361 hL2).aux_sym_181, mul_zero]

end MeasureZmodNs90

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem of_zmod_nnreal_lem_60 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : ∀ φ : Φ, AuxStruct302 w (∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))) :
    aux_sym_7087 (aux_sym_201 q' v ρ₀ (aux_sym_254 (auxDef_13167 q) (AuxNs207.aux_lem_18682 (auxDef_13167 q)) (AuxStruct302.aux_decl_151 Y)))
      (aux_sym_254 (auxDef_13167 q') (AuxNs207.aux_lem_18682 (auxDef_13167 q'))
        (AuxStruct302.aux_decl_151 fun φ => aux_sym_201 (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨U, hU, hUX⟩ := aux_lem_9289 (∀ α : Φ × Fin (r + 1), ZMod (q α)) hX.1
  have h_step_36681 : AuxNs2909 (aux_sym_352 X U) := aux_sym_3104.2 ⟨hX, hU, hUX.symm⟩
  have hV : AuxNs2909 fun o (φ : Φ) => (auxDef_13167 q' (X o) φ, auxDef_13167 q (U o) φ) :=
    AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 ((Equiv.prodCongr (auxDef_13167 q') (auxDef_13167 q)).trans
      (Equiv.arrowProdEquivProdArrow Φ (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q' (φ, β.2)))
        (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))).symm)) (aux_sym_352 X U) h_step_36681
  obtain ⟨h_step_47508, h_step_51990⟩ := (aux_iff_lem_1763 (E := fun φ o => (auxDef_13167 q' (X o) φ, auxDef_13167 q (U o) φ))).1 hV
  have hmem := fun φ => MeasureZmodNs90.mem_of_zmod_nnreal_lem_3 v ρ₀ (Y φ) _ (h_step_47508 φ)
  have hL : (aux_sym_201 q' v ρ₀ (aux_sym_254 (auxDef_13167 q) (AuxNs207.aux_lem_18682 (auxDef_13167 q)) (AuxStruct302.aux_decl_151 Y))).Y X =
      aux_decl_921 X (zmodNnrealFinsetDef_17 v ρ₀ (aux_sym_254 (auxDef_13167 q) (AuxNs207.aux_lem_18682 (auxDef_13167 q)) (AuxStruct302.aux_decl_151 Y)) (aux_sym_352 X U)) :=
    aux_eq_lem_14559 _ X U h_step_36681
  have hR : (aux_sym_254 (auxDef_13167 q') (AuxNs207.aux_lem_18682 (auxDef_13167 q'))
        (AuxStruct302.aux_decl_151 fun φ => aux_sym_201 (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))).Y X =
      aux_sym_4518 Finset.univ fun φ => aux_decl_921 (fun o => auxDef_13167 q' (X o) φ)
        (zmodNnrealFinsetDef_17 v ρ₀ (Y φ) (aux_sym_352 (fun o => auxDef_13167 q' (X o) φ) (fun o => auxDef_13167 q (U o) φ))) := by
    show aux_sym_4518 _ _ = _
    exact aux_eq_lem_11186 fun φ _ => aux_eq_lem_14559 _ _ _ (h_step_47508 φ)
  rw [hL, hR, ← MeasureNnrealNs.finset_eq_lem_121
    (fun φ => zmodNnrealFinsetDef_17 v ρ₀ (Y φ) (aux_sym_352 (fun o => auxDef_13167 q' (X o) φ) (fun o => auxDef_13167 q (U o) φ)))
    (fun o φ => auxDef_13167 q' (X o) φ) (fun o φ => auxDef_13167 q (U o) φ) hV
    (fun φ => ⟨eq_zero_of_zmod_nnreal_lem v ρ₀ (Y φ) _ (h_step_47508 φ), of_zmod_nnreal_lem_6 v ρ₀ (Y φ) _ (h_step_47508 φ)⟩)]
  have aux_sym_2568 : auxDef_10189 X (fun o (φ : Φ) => auxDef_13167 q' (X o) φ) := fun ω ω' h => (auxDef_13167 q').injective h
  have aux_sym_4641 : auxDef_10189 (fun o (φ : Φ) => auxDef_13167 q' (X o) φ) X := fun ω ω' h => by simp only [h]
  rw [aux_eq_lem_9214 aux_sym_2568 aux_sym_4641]
  congr 1
  have hb : ∀ φ, (aux_sym_4518 (Finset.range r) fun i =>
      aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (auxDef_13167 q (U o) φ)) ∈
        auxDef_11741 w.A (fun o => (auxDef_13167 q' (X o) φ, auxDef_13167 q (U o) φ)) := fun φ =>
    MeasureZmodNs90.mem_of_list_lem_46 _ _ _ (hmem φ).2.1
  have hbc : ∀ φ, ((aux_sym_4518 (Finset.range r) fun i =>
      aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (auxDef_13167 q (U o) φ)) ⊞₂
        ρ₀ • aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_13167 q (U o) φ) ∈
        auxDef_11741 w.A (fun o => (auxDef_13167 q' (X o) φ, auxDef_13167 q (U o) φ)) := fun φ =>
    (aux_lem_16178 w.A _).box _ (hb φ) _ (hmem φ).2.2
  have hrows : ∀ i, (aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (U o)) =
      aux_sym_4518 Finset.univ fun φ => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (auxDef_13167 q (U o) φ) := by
    intro i
    have hI : AuxNs2970 fun (φ : Φ) o => zmodDef_88 i (auxDef_13167 q (U o) φ) :=
      aux_lem_30452 h_step_51990 fun φ z => zmodDef_88 i z.2
    have h_step_15150 : ∀ φ : Φ, Loc fun o => zmodDef_88 i (auxDef_13167 q (U o) φ) := fun φ =>
      (h_step_47508 φ).1.comp fun z => zmodDef_88 i z.2
    have h1 : auxDef_10189 (fun ω (φ : Φ) => zmodDef_88 i (auxDef_13167 q (U ω) φ)) (fun o => zmodDef_88 i (U o)) :=
      fun ω ω' h => by
        funext φ p
        exact congrFun h (φ, p.2)
    have h2 : auxDef_10189 (fun o => zmodDef_88 i (U o)) (fun ω (φ : Φ) => zmodDef_88 i (auxDef_13167 q (U ω) φ)) :=
      fun ω ω' h => by
        funext p
        exact congrFun (congrFun h p.1) ((), p.2)
    exact ((finset_eq_lem_162 w.A hI h_step_15150).trans (aux_eq_lem_12077 h1 h2)).symm
  have hU' : aux_sym_9505 w.A.toAuxStruct53 U =
      aux_sym_4518 Finset.univ fun φ => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_13167 q (U o) φ := by
    have hI : AuxNs2970 fun (φ : Φ) o => auxDef_13167 q (U o) φ := aux_lem_30452 h_step_51990 fun φ z => z.2
    have h_step_15150 : ∀ φ : Φ, Loc fun o => auxDef_13167 q (U o) φ := fun φ => (h_step_47508 φ).1.comp Prod.snd
    have h1 : auxDef_10189 (fun ω (φ : Φ) => auxDef_13167 q (U ω) φ) U := fun ω ω' h => by simp only [h]
    have h2 : auxDef_10189 U (fun ω (φ : Φ) => auxDef_13167 q (U ω) φ) := fun ω ω' h => (auxDef_13167 q).injective h
    exact ((finset_eq_lem_162 w.A hI h_step_15150).trans (aux_eq_lem_12077 h1 h2)).symm
  calc zmodNnrealFinsetDef_17 v ρ₀ (aux_sym_254 (auxDef_13167 q) (AuxNs207.aux_lem_18682 (auxDef_13167 q)) (AuxStruct302.aux_decl_151 Y)) (aux_sym_352 X U)
      = aux_sym_4518 Finset.univ (fun φ => (Y φ).Y fun o =>
            zmodDef_66 (auxDef_13167 q (U o) φ) (aux_decl_980 v (lift (auxDef_13167 q' (X o) φ)))) ⊞₂
          (aux_sym_4518 (Finset.range r) (fun i => aux_sym_4518 Finset.univ fun φ =>
              aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (auxDef_13167 q (U o) φ)) ⊞₂
            ρ₀ • aux_sym_4518 Finset.univ fun φ => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_13167 q (U o) φ) := by
        show _ ⊞₂ (aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (U o)) ⊞₂
          ρ₀ • aux_sym_9505 w.A.toAuxStruct53 U) = _
        rw [hU', aux_eq_lem_11186 fun i _ => hrows i]
        rfl
    _ = aux_sym_4518 Finset.univ (fun φ => (Y φ).Y fun o =>
            zmodDef_66 (auxDef_13167 q (U o) φ) (aux_decl_980 v (lift (auxDef_13167 q' (X o) φ)))) ⊞₂
          (aux_sym_4518 Finset.univ (fun φ => aux_sym_4518 (Finset.range r) fun i =>
              aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (auxDef_13167 q (U o) φ)) ⊞₂
            aux_sym_4518 Finset.univ fun φ => ρ₀ • aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_13167 q (U o) φ) := by
        rw [MeasureZmodNs90.finset_eq_lem_8 h_step_51990 (Finset.range r)
          (fun φ i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (auxDef_13167 q (U o) φ)) fun φ i => (hmem φ).2.1 i,
          MeasureZmodNs90.aux_sym_670]
    _ = aux_sym_4518 Finset.univ fun φ => (Y φ).Y (fun o =>
            zmodDef_66 (auxDef_13167 q (U o) φ) (aux_decl_980 v (lift (auxDef_13167 q' (X o) φ)))) ⊞₂
          ((aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (auxDef_13167 q (U o) φ)) ⊞₂
            ρ₀ • aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_13167 q (U o) φ) := by
        rw [(dist_finset_eq_lem_6 w.A h_step_51990 hb fun φ => (hmem φ).2.2).2]
        exact (dist_finset_eq_lem_6 w.A h_step_51990 (fun φ => (hmem φ).1) hbc).2
    _ = aux_sym_4518 Finset.univ fun φ =>
          zmodNnrealFinsetDef_17 v ρ₀ (Y φ) (aux_sym_352 (fun o => auxDef_13167 q' (X o) φ) (fun o => auxDef_13167 q (U o) φ)) := rfl

end aux_sym_10207.aux_sym_86
