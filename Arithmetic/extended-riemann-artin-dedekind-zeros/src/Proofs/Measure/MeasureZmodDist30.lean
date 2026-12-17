module
public import Proofs.Measure.MeasureZmodCoprime9
public import Proofs.Measure.MeasureZmodDist14
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def auxDef_8762 {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (Q k)) (d : Δ) : ∀ k, ZMod (Q k) :=
  fun k => X k + ((t d k : ℤ) : ZMod (Q k))

def zmodFinsetDef_17 {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) : ∀ k, ZMod (Q k) :=
  fun k => if k.1 ∈ ch then B k else B k + ((X k).val : ZMod (Q k))

namespace MeasureZmodNs71

open aux_sym_4249.aux_sym_1256.aux_sym_1069

section AuxNs1836

theorem zmod_eq_lem_236 {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) (z : ℤ) :
    (((x + (z : ZMod m)).val : ℕ) : ZMod n) = ((x.val : ℕ) : ZMod n) + (z : ZMod n) := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem zmod_eq_lem_197 {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) :
    (((x.val : ℕ) : ZMod n)).val = x.val := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem zmod_bijective_lem_2 {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (d : Δ) : Function.Bijective fun X : (∀ k, ZMod (Q k)) => auxDef_8762 t X d := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun X k => X k - ((t d k : ℤ) : ZMod (Q k)), fun X => ?_, fun X => ?_⟩ <;>
  · funext k
    simp [auxDef_8762]

theorem zmod_bijective_of_finset_lem {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (P k)) : Function.Bijective fun B : (∀ k, ZMod (Q k)) => zmodFinsetDef_17 ch B X := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun B k => if k.1 ∈ ch then B k else B k - ((X k).val : ZMod (Q k)), fun B => ?_, fun B => ?_⟩ <;>
  · funext k
    by_cases hk : k.1 ∈ ch <;> simp [zmodFinsetDef_17, hk]

end AuxNs1836

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' aux_sym_9563 : σ → ℕ)

def zmodDef_188 (p : (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563) :
    ∀ k : σ × Fin N, ZMod (q k.1) :=
  zmodDef_61 N ch q q' aux_sym_9563 (p.2, zmodDef_294 N ch q q' p.1)

def zmodDef_43 {Δ : Type} (t : Δ → σ × Fin N → ℤ)
    (p : (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563) (d : Δ) :
    (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563 :=
  (auxDef_8762 t p.1 d, p.2)

theorem eq_of_zmod_lem_44 {Δ : Type} (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0)
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (p : (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563) (d : Δ) :
    zmodDef_188 N ch q q' aux_sym_9563 (zmodDef_43 N ch q q' aux_sym_9563 t p d) = auxDef_8762 t (zmodDef_188 N ch q q' aux_sym_9563 p) d := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [zmodDef_188, zmodDef_43, zmodDef_61, zmodDef_294, auxDef_8762, hk, ht d k hk]
  · simp only [zmodDef_188, zmodDef_43, zmodDef_61, zmodDef_294, auxDef_8762, dif_neg hk]
    exact zmod_eq_lem_236 (by simp [auxDef_9962, hk]) _ _

theorem eq_of_zmod_lem_55 [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ × Fin N → ℕ}
    (a : ∀ k, ZMod (Q k)) (p : (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563) :
    zmodFinsetDef_17 ch a (zmodDef_188 N ch q q' aux_sym_9563 p) = zmodFinsetDef_17 ch a p.1 := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [zmodFinsetDef_17, hk]
  · simp only [zmodFinsetDef_17, hk, if_false, zmodDef_188, zmodDef_61, dif_neg hk, zmodDef_294]
    rw [zmod_eq_lem_197 (by simp [auxDef_9962, hk]) (p.1 k)]

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]

theorem of_zmod_lem_35 (X : aux_sym_1797 → (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563)
    (hX : AuxNs2909 X) : AuxNs2909 fun o => zmodDef_188 N ch q q' aux_sym_9563 (X o) := by
  have hX' : AuxNs2909 (aux_sym_352 (fun o => (X o).1) (fun o => (X o).2)) := hX
  obtain ⟨h1, h2, h3⟩ := aux_sym_3104.mp hX'
  have hi : Indep (fun o => (X o).2) (fun o => zmodDef_294 N ch q q' (X o).1) :=
    h3.symm.mono (aux_lem_22342 _) (fun a b hab => congrArg (zmodDef_294 N ch q q') hab)
  have hp : AuxNs2909 (aux_sym_352 (fun o => (X o).2) (fun o => zmodDef_294 N ch q q' (X o).1)) :=
    aux_sym_3104.mpr ⟨h2, of_zmod_lem_113 N ch q q' _ h1, hi⟩
  exact aux_lem_22114 N ch q q' aux_sym_9563 _ hp

def zmodNnrealDef_2 {w : AuxNs1686} (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    AuxStruct302 w ((∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563) :=
  AuxNs207.add (y.aux_sym_254 (zmodDef_188 N ch q q' aux_sym_9563) (of_zmod_lem_35 N ch q q' aux_sym_9563))
    (AuxNs207.nnreal_aux ρ Prod.snd AuxNs207.aux_sym_256)

theorem eq_of_zmod_nnreal_lem_24 {w : AuxNs1686} (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (Z : aux_sym_1797 → ∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) (aux_sym_5944 : AuxNs2909 Z) :
    (AuxNs207.push (zmodNnrealDef_2 N ch q q' aux_sym_9563 y ρ)).Y Z = (zmodNnrealDef_36 N ch q q' aux_sym_9563 y ρ).Y Z := by
  obtain ⟨U, hU, h_step_7259⟩ := aux_lem_9289 (zmodDef_177 N ch q aux_sym_9563) (show Loc Z ∧ _ from aux_sym_5944).1
  have hex : ∃ U : aux_sym_1797 → zmodDef_177 N ch q aux_sym_9563, AuxNs2909 (aux_sym_352 Z U) :=
    ⟨U, aux_sym_3104.mpr ⟨aux_sym_5944, hU, h_step_7259.symm⟩⟩
  have hs : AuxNs2909 (aux_sym_352 hex.choose Z) := by
    obtain ⟨h1, h2, h3⟩ := aux_sym_3104.mp hex.choose_spec
    exact aux_sym_3104.mpr ⟨h2, h1, h3.symm⟩
  rw [of_zmod_nnreal_lem_49 N ch q q' aux_sym_9563 y ρ hex.choose Z hs]
  show AuxNs207.auxDef_1542 (zmodNnrealDef_2 N ch q q' aux_sym_9563 y ρ) Z = _
  unfold AuxNs207.auxDef_1542
  rw [dif_pos hex]
  show aux_decl_921 Z (y.Y (fun o => zmodDef_188 N ch q q' aux_sym_9563 (Z o, hex.choose o)) ⊞₂
    ((0 : w.A.M.F) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => hex.choose o)) = _
  rw [aux_sym_3680]
  rfl

theorem of_zmod_nnreal_lem_99 {w : AuxNs1686} (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    AuxNs207.aux_sym_7087 (AuxNs207.push (zmodNnrealDef_2 N ch q q' aux_sym_9563 y ρ)) (zmodNnrealDef_36 N ch q q' aux_sym_9563 y ρ) 0 := by
  intro Z aux_sym_5944
  rw [eq_of_zmod_nnreal_lem_24 N ch q q' aux_sym_9563 y ρ Z aux_sym_5944, dist_self]

end Box

end MeasureZmodNs71

theorem of_zmod_nnreal_lem_78 {w : AuxNs1686} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' aux_sym_9563 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]
    (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Δ : Type} [Fintype Δ] (η : AuxStruct302 w Δ)
    (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0) (δ : ℝ)
    (h : Le (auxDef_8762 t) y η δ) : Le (auxDef_8762 t) (zmodNnrealDef_36 N ch q q' aux_sym_9563 y ρ) η δ := by
  have hb : ∀ d : Δ, Function.Bijective fun a => MeasureZmodNs71.zmodDef_43 N ch q q' aux_sym_9563 t a d :=
    fun d => (MeasureZmodNs71.zmod_bijective_lem_2 t d).prodMap Function.bijective_id
  have hF : Le (MeasureZmodNs71.zmodDef_43 N ch q q' aux_sym_9563 t)
      (y.aux_sym_254 (MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563) (MeasureZmodNs71.of_zmod_lem_35 N ch q q' aux_sym_9563)) η δ := by
    refine ⟨hb, fun A X h_step_34477 => ?_⟩
    obtain ⟨hA, hX, hi⟩ := aux_sym_3104.mp h_step_34477
    have hgA : AuxNs2909 (aux_sym_352 (fun o => MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563 (A o)) X) :=
      aux_sym_3104.mpr ⟨MeasureZmodNs71.of_zmod_lem_35 N ch q q' aux_sym_9563 A hA, hX,
        hi.mono (fun a b hab => congrArg (MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563) hab)
          (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 X)⟩
    have h_step_55675 : (fun o => MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563 (MeasureZmodNs71.zmodDef_43 N ch q q' aux_sym_9563 t (A o) (X o))) =
        fun o => auxDef_8762 t (MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563 (A o)) (X o) :=
      funext fun o => MeasureZmodNs71.eq_of_zmod_lem_44 N ch q q' aux_sym_9563 t ht (A o) (X o)
    have hy := h.2 _ X hgA
    show dist (y.Y (fun o => MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563 (A o)) ⊞₂ η.Y X)
      (y.Y (fun o => MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563 (MeasureZmodNs71.zmodDef_43 N ch q q' aux_sym_9563 t (A o) (X o))) ⊞₂
        η.Y X) ≤ δ
    rw [h_step_55675]
    exact hy
  have hP : Le (MeasureZmodNs71.zmodDef_43 N ch q q' aux_sym_9563 t)
      (AuxNs207.nnreal_aux ρ Prod.snd (AuxNs207.aux_sym_256 : AuxStruct302 w ((∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) ×
        zmodDef_177 N ch q aux_sym_9563))) (AuxNs207.aux_sym_256 : AuxStruct302 w Δ) 0 :=
    AuxNs207.MeasureDistNs.of_nnreal_lem_32 hb ρ Prod.snd (fun _ _ => rfl)
  have hn : AuxNs207.aux_sym_7087 (AuxNs207.add η AuxNs207.aux_sym_256) η 0 := by
    intro X _
    show dist (η.Y X ⊞₂ (0 : w.A.M.F)) (η.Y X) ≤ 0
    rw [aux_sym_4274, dist_self]
  have hH := AuxNs207.aux_lem_32163 (AuxNs207.aux_lem_398 hF hP) hn
  have h_step_27571 := AuxNs207.aux_lem_14883 (h_step_36240 := auxDef_8762 t) (fun d => MeasureZmodNs71.zmod_bijective_lem_2 t d)
    (fun _ _ => rfl) hH
  exact AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_9056 h_step_27571 (MeasureZmodNs71.of_zmod_nnreal_lem_99 N ch q q' aux_sym_9563 y ρ)) (by norm_num)

theorem of_zmod_nnreal_lem_88 {w : AuxNs1686} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' aux_sym_9563 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]
    (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Q : σ × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (ξ : AuxStruct302 w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le (zmodFinsetDef_17 ch) ξ y δ) :
    Le (zmodFinsetDef_17 ch) ξ (zmodNnrealDef_36 N ch q q' aux_sym_9563 y ρ) δ := by
  have hb : ∀ p : (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563,
      Function.Bijective fun a : (∀ k, ZMod (Q k)) => zmodFinsetDef_17 ch a p.1 :=
    fun p => MeasureZmodNs71.zmod_bijective_of_finset_lem ch p.1
  have hF : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563) => zmodFinsetDef_17 ch a p.1) ξ
      (y.aux_sym_254 (MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563) (MeasureZmodNs71.of_zmod_lem_35 N ch q q' aux_sym_9563)) δ := by
    refine ⟨hb, fun A X h_step_34477 => ?_⟩
    obtain ⟨hA, hX, hi⟩ := aux_sym_3104.mp h_step_34477
    have h_step_40088 : AuxNs2909 (aux_sym_352 A fun o => MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563 (X o)) :=
      aux_sym_3104.mpr ⟨hA, MeasureZmodNs71.of_zmod_lem_35 N ch q q' aux_sym_9563 X hX,
        hi.mono (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 A)
          (fun a b hab => congrArg (MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563) hab)⟩
    have h_step_55675 : (fun o => zmodFinsetDef_17 ch (A o) (X o).1) =
        fun o => zmodFinsetDef_17 ch (A o) (MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563 (X o)) :=
      funext fun o => (MeasureZmodNs71.eq_of_zmod_lem_55 N ch q q' aux_sym_9563 (A o) (X o)).symm
    have hy := h.2 A _ h_step_40088
    show dist (ξ.Y A ⊞₂ y.Y (fun o => MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563 (X o)))
      (ξ.Y (fun o => zmodFinsetDef_17 ch (A o) (X o).1) ⊞₂ y.Y (fun o => MeasureZmodNs71.zmodDef_188 N ch q q' aux_sym_9563 (X o))) ≤ δ
    rw [h_step_55675]
    exact hy
  have hP : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563) => zmodFinsetDef_17 ch a p.1)
      (AuxNs207.aux_sym_256 : AuxStruct302 w (∀ k, ZMod (Q k)))
      (AuxNs207.nnreal_aux ρ Prod.snd (AuxNs207.aux_sym_256 : AuxStruct302 w ((∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) ×
        zmodDef_177 N ch q aux_sym_9563))) 0 :=
    ⟨hb, fun _ _ _ => le_of_eq (dist_self _)⟩
  have hn : AuxNs207.aux_sym_7087 (AuxNs207.add ξ AuxNs207.aux_sym_256) ξ 0 := by
    intro X _
    show dist (ξ.Y X ⊞₂ (0 : w.A.M.F)) (ξ.Y X) ≤ 0
    rw [aux_sym_4274, dist_self]
  have hH := AuxNs207.aux_lem_9056 (AuxNs207.aux_lem_398 hF hP) hn
  have h_step_27571 := AuxNs207.aux_lem_29895 (h_step_36240 := zmodFinsetDef_17 ch) (fun _ _ => rfl) hH
  exact AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_32163 h_step_27571 (MeasureZmodNs71.of_zmod_nnreal_lem_99 N ch q q' aux_sym_9563 y ρ)) (by norm_num)

end aux_sym_10207
