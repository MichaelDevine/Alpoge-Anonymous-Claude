module
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodNnrealDefs
import Proofs.Metric.DistNnrealFinset19
import Proofs.ZMod.ZmodFinsetCard20
import Proofs.Measure.MeasureZmodCoprimeEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4588

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' aux_sym_9563 : σ → ℕ)

abbrev AuxNs204 : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (aux_sym_9563 k.1.1)

abbrev aux_sym_5188 : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def aux_decl_216 (p : AuxNs204 N ch q aux_sym_9563 × aux_sym_5188 N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((aux_sym_9563 k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]

abbrev AuxNs1531 : Type := ∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (aux_sym_9563 k.1.1) × ZMod (q' k.1.1)

def zmodDef_83 (x : (AuxNs204 N ch q aux_sym_9563 × aux_sym_5188 N ch q q') × AuxNs1531 N ch q' aux_sym_9563) :
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) := fun k =>
  if h : k.1 ∈ ch then ((x.1.1 ⟨k, h⟩).1, (x.1.1 ⟨k, h⟩).2, x.1.2.1 ⟨k, h⟩)
  else (x.1.2.2 ⟨k, h⟩, (x.2 ⟨k, h⟩).1, (x.2 ⟨k, h⟩).2)

def auxDef_10947 : (AuxNs204 N ch q aux_sym_9563 × aux_sym_5188 N ch q q') × AuxNs1531 N ch q' aux_sym_9563 ≃
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) where
  toFun := zmodDef_83 N ch q q' aux_sym_9563
  invFun v := ((fun k => ((v k.1).1, (v k.1).2.1), (fun k => (v k.1).2.2, fun k => (v k.1).1)),
    fun k => ((v k.1).2.1, (v k.1).2.2))
  left_inv x := by
    obtain ⟨⟨c, z₁, z₂⟩, f⟩ := x
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> funext k <;> simp [zmodDef_83, k.2]
  right_inv v := by
    funext k
    by_cases h : k.1 ∈ ch <;> simp [zmodDef_83, h]

def pre {w : AuxNs1686} (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) (C : aux_sym_1797 → AuxNs204 N ch q aux_sym_9563)
    (Z : aux_sym_1797 → aux_sym_5188 N ch q q') : w.A.M.F :=
  y.Y (fun o => aux_decl_216 N ch q q' aux_sym_9563 (C o, Z o)) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C

theorem aux_lem_20899 (w : AuxNs1686) (C : aux_sym_1797 → AuxNs204 N ch q aux_sym_9563) (Z : aux_sym_1797 → aux_sym_5188 N ch q q') (h : AuxNs2909 (aux_sym_352 C Z)) :
    ∃ (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
      (X' : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q' k.1)),
      AuxNs2909 (fun ω k => (X₁ k ω, E k ω, X' k ω)) ∧
      (∀ k ω, aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k = zmodFinsetDef_18 ch X₁ E X' k ω) ∧
      aux_sym_9505 w.A.toAuxStruct53 C = w.zmodFinsetDef_3 ch X₁ E ∧
      (∀ k (hk : k.1 ∈ ch) ω, X₁ k ω = (C ω ⟨k, hk⟩).1 ∧ E k ω = (C ω ⟨k, hk⟩).2 ∧ X' k ω = (Z ω).1 ⟨k, hk⟩) ∧
      ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩ := by
  haveI : Nonempty (AuxNs1531 N ch q' aux_sym_9563) := ⟨fun _ => (0, 0)⟩
  obtain ⟨F, hF, hind⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (AuxNs1531 N ch q' aux_sym_9563) h.1
  have hT : AuxNs2909 fun ω => zmodDef_83 N ch q q' aux_sym_9563 ((C ω, Z ω), F ω) :=
    aux_sym_1069.aux_lem_17925 (aux_sym_3104.2 ⟨h, hF, hind.symm⟩) (auxDef_10947 N ch q q' aux_sym_9563)
  set T : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) :=
    fun k ω => zmodDef_83 N ch q q' aux_sym_9563 ((C ω, Z ω), F ω) k with h_step_53689
  have h_step_23585 : AuxNs2970 T := (aux_iff_lem_1763.1 hT).2
  let g : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (aux_sym_9563 k.1) :=
    fun k x => if k.1 ∈ ch then (x.1, x.2.1) else (0, 0)
  have hV : AuxNs2970 fun k => g k ∘ T k := aux_sym_9833.aux_lem_30452 h_step_23585 g
  have hL : ∀ k, Loc (g k ∘ T k) := hV.1
  refine ⟨fun k ω => (T k ω).1, fun k ω => (T k ω).2.1, fun k ω => (T k ω).2.2, hT, ?_, ?_, ?_, ?_⟩
  · intro k ω
    by_cases hk : k.1 ∈ ch <;> simp [aux_decl_216, zmodFinsetDef_18, T, zmodDef_83, hk]
  · obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) hV
      (x := fun k => aux_sym_9505 w.A.toAuxStruct53 (g k ∘ T k)) fun k => ⟨aux_lem_13361 (hL k), aux_sym_9660 (hL k)⟩
    have h_step_16059 : ∀ k, k.1 ∈ ch → aux_sym_352 (fun ω => (T k ω).1) (fun ω => (T k ω).2.1) = g k ∘ T k :=
      fun k hk => funext fun ω => by simp [g, hk]
    have h_step_55675 : (fun k : σ × Fin N =>
        if k.1 ∈ ch then aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun ω => (T k ω).1) (fun ω => (T k ω).2.1)) else 0) =
        fun k => aux_sym_9505 w.A.toAuxStruct53 (g k ∘ T k) := by
      funext k
      by_cases hk : k.1 ∈ ch
      · rw [if_pos hk, h_step_16059 k hk]
      · rw [if_neg hk]
        have hc : g k ∘ T k = fun _ => ((0 : ZMod (q k.1)), (0 : ZMod (aux_sym_9563 k.1))) :=
          funext fun ω => by simp [g, hk]
        rw [hc, aux_eq_zero_lem_579]
    unfold AuxNs1686.zmodFinsetDef_3
    rw [MeasureZmodNs28.finset_eq_lem_82 h_step_11735 (fun k : σ × Fin N => k.1 ∈ ch) fun k hk => by rw [h_step_16059 k hk]; exact hmem k,
      h_step_55675, aux_sym_9833.finset_eq_lem_162 w.A hV hL]
    refine aux_sym_4249.aux_sym_1256.aux_eq_lem_12077 ?_ ?_
    · intro ω ω' e
      funext k
      have hk := congrFun e k.1
      simpa [g, T, zmodDef_83, k.2] using hk
    · intro ω ω' e
      funext k
      by_cases hk : k.1 ∈ ch
      · simp [g, T, zmodDef_83, hk, e]
      · simp [g, hk]
  · intro k hk ω
    simp [T, zmodDef_83, hk]
  · intro k hk ω
    simp [T, zmodDef_83, hk]

end aux_sym_10207.AuxNs4588
