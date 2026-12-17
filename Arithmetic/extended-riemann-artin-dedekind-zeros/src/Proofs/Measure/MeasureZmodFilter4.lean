module

public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Measure.MeasureZmodDist14
import Proofs.Measure.MeasureLinIndepZmodEq2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Metric.DistLogNnrealEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686}

section AuxNs5963

variable {σ : Type}

def lift {q : σ → ℕ} (Z : ∀ α, ZMod (q α)) : σ → ℤ := fun α => ((Z α).val : ℤ)

def zmodDef_66 {q : σ → ℕ} (A : ∀ α, ZMod (q α)) (x : σ → ℤ) : ∀ α, ZMod (q α) :=
  fun α => A α + ((x α : ℤ) : ZMod (q α))

variable {Φ : Type} {r : ℕ}

def aux_decl_980 (v : AuxNs269) (x : Φ × Fin (r + 1) → ℤ) : Φ × Fin (r + 1) → ℤ :=
  fun p => auxDef_22 v (fun l => x (p.1, l)) p.2

def zmodDef_88 {q : Φ × Fin (r + 1) → ℕ} (i : ℕ) (A : ∀ α, ZMod (q α)) :
    ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, ZMod (q (p.1, p.2.1)) :=
  fun p => A (p.1, p.2.1)

def auxDef_11767 (i : ℕ) (x : Φ × Fin (r + 1) → ℤ) : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => x (p.1, p.2.1)

end AuxNs5963

section Entry

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def zmodNnrealFinsetDef_17 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α)))
    (X : aux_sym_1797 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : w.A.M.F :=
  Y.Y (fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1))) ⊞₂
    (aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2) ⊞₂
      ρ₀ • aux_sym_9505 w.A.toAuxStruct53 fun o => (X o).2)

theorem zmod_lem_135 (v : AuxNs269) :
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

theorem of_zmod_nnreal_lem_32 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α))) :
    Eqv (zmodNnrealFinsetDef_17 (q' := q') v ρ₀ Y) := by
  intro g X hX
  have hu : AuxNs2909 fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1)) := hX.comp (zmod_lem_135 v)
  have hL : ∀ i, Loc fun o => zmodDef_88 i (X o).2 := fun i => hX.1.comp fun x => zmodDef_88 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have hB : g • aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2) =
      aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (aux_decl_574 g X o).2) := by
    rw [eq_of_finset_lem_52]
    exact aux_eq_lem_11186 fun i _ => aux_sym_7913 g (hL i)
  simp only [zmodNnrealFinsetDef_17]
  rw [aux_sym_5795, aux_sym_5795, hB, smul_comm, aux_sym_7913 g hL2, Y.eqv g _ hu]
  rfl

theorem eq_zero_of_zmod_nnreal_lem (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α)))
    (X : aux_sym_1797 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : AuxNs2909 X) :
    (zmodNnrealFinsetDef_17 v ρ₀ Y X).aux_sym_181 = 0 := by
  have hu : AuxNs2909 fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1)) := hX.comp (zmod_lem_135 v)
  have hL : ∀ i, Loc fun o => zmodDef_88 i (X o).2 := fun i => hX.1.comp fun x => zmodDef_88 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  simp only [zmodNnrealFinsetDef_17]
  rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, Y.mean _ hu, aux_sym_9833.of_finset_lem_230, (aux_lem_13361 hL2).aux_sym_181,
    Finset.sum_eq_zero fun i _ => (aux_lem_13361 (hL i)).aux_sym_181]
  simp

theorem of_zmod_nnreal_lem_6 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α)))
    (X : aux_sym_1797 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : AuxNs2909 X) :
    aux_sym_34 X (zmodNnrealFinsetDef_17 v ρ₀ Y X) := by
  have hu : AuxNs2909 fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1)) := hX.comp (zmod_lem_135 v)
  have hL : ∀ i, Loc fun o => zmodDef_88 i (X o).2 := fun i => hX.1.comp fun x => zmodDef_88 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have h₁ : aux_sym_34 X (Y.Y fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1))) :=
    (Y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : aux_sym_34 X (aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2) := by
    intro g hg
    rw [eq_of_finset_lem_52]
    exact aux_eq_lem_11186 fun i _ => ((aux_sym_9660 (hL i)).mono fun ω ω' h => by simp only [h]) g hg
  have h₃ : aux_sym_34 X (aux_sym_9505 w.A.toAuxStruct53 fun o => (X o).2) :=
    (aux_sym_9660 hL2).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  simp only [zmodNnrealFinsetDef_17]
  rw [aux_sym_5795, aux_sym_5795, smul_comm, h₁ g hg, h₂ g hg, h₃ g hg]

def zmodNnrealDef_32 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α))) :
    AuxStruct302 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y := zmodNnrealFinsetDef_17 v ρ₀ Y
  eqv := of_zmod_nnreal_lem_32 v ρ₀ Y
  mean := eq_zero_of_zmod_nnreal_lem v ρ₀ Y
  fix := of_zmod_nnreal_lem_6 v ρ₀ Y

variable (q') in
def aux_sym_201 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α))) : AuxStruct302 w (∀ α, ZMod (q' α)) :=
  AuxNs207.push (zmodNnrealDef_32 v ρ₀ Y)

end Entry

section h_step_17976

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def nnrealDef_200 (v : AuxNs269) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : aux_sym_1797 → Γ) : w.A.M.F :=
  (auxDef_66 (w := w) m v T).Y X ⊞₂ ρ₀ • aux_sym_9505 w.A.toAuxStruct53 fun o => T (X o)

theorem of_nnreal_lem_385 (v : AuxNs269) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    Eqv (nnrealDef_200 (w := w) v ρ₀ T) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [nnrealDef_200]
  rw [aux_sym_5795, smul_comm, aux_sym_7913 g hL, (auxDef_66 (w := w) m v T).eqv g X hX]
  rfl

theorem eq_zero_of_nnreal_lem_52 (v : AuxNs269) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    (nnrealDef_200 (w := w) v ρ₀ T X).aux_sym_181 = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [nnrealDef_200]
  rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, (auxDef_66 (w := w) m v T).mean X hX, (aux_lem_13361 hL).aux_sym_181, mul_zero, add_zero]

theorem of_nnreal_lem_405 (v : AuxNs269) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_34 X (nnrealDef_200 (w := w) v ρ₀ T X) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h₁ := (auxDef_66 (w := w) m v T).fix X hX
  have h₂ : aux_sym_34 X (aux_sym_9505 w.A.toAuxStruct53 fun o => T (X o)) := (aux_sym_9660 hL).mono fun ω ω' h => congrArg T h
  intro g hg
  simp only [nnrealDef_200]
  rw [aux_sym_5795, smul_comm, h₁ g hg, h₂ g hg]

variable (m) in
def nnrealDef_133 (v : AuxNs269) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) : AuxStruct302 w Γ where
  Y := nnrealDef_200 v ρ₀ T
  eqv := of_nnreal_lem_385 v ρ₀ T
  mean := eq_zero_of_nnreal_lem_52 v ρ₀ T
  fix := of_nnreal_lem_405 v ρ₀ T

def aux_sym_9864 {r : ℕ} (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ) : Γ → Φ × Fin (m + 1) → ℤ :=
  fun γ p => T γ (p.1, Fin.castLE (Nat.succ_le_succ hm) p.2)

end h_step_17976

section h_step_11221

variable {Γ Θ : Type} [Fintype Γ]

theorem of_nnreal_lem_49 (c : ℝ≥0) (T : Γ → Θ) : Eqv fun X : aux_sym_1797 → Γ => c • aux_sym_9505 w.A.toAuxStruct53 fun o => T (X o) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [smul_comm, aux_sym_7913 g hL]
  rfl

theorem eq_zero_of_nnreal_lem_51 (c : ℝ≥0) (T : Γ → Θ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    (c • aux_sym_9505 w.A.toAuxStruct53 fun o => T (X o)).aux_sym_181 = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [aux_sym_6440.aux_sym_1080, (aux_lem_13361 hL).aux_sym_181, mul_zero]

theorem of_nnreal_lem_17 (c : ℝ≥0) (T : Γ → Θ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_34 X (c • aux_sym_9505 w.A.toAuxStruct53 fun o => T (X o)) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h : aux_sym_34 X (aux_sym_9505 w.A.toAuxStruct53 fun o => T (X o)) := (aux_sym_9660 hL).mono fun ω ω' h => congrArg T h
  intro g hg
  rw [smul_comm, h g hg]

def nnrealDef_222 (c : ℝ≥0) (T : Γ → Θ) : AuxStruct302 w Γ where
  Y X := c • aux_sym_9505 w.A.toAuxStruct53 fun o => T (X o)
  eqv := of_nnreal_lem_49 c T
  mean := eq_zero_of_nnreal_lem_51 c T
  fix := of_nnreal_lem_17 c T

end h_step_11221

end aux_sym_10207.aux_sym_86
