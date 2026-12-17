module

public import Proofs.Measure.MeasureZmodDist14
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasureMatrixDetNeZero2
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureFilterDist21
public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Matrix.MatrixDetNnreal2
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureLinIndepZmodEq2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Finset.SubgroupFinsetIff
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasureFilterDistEq10
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasureSubmoduleLinearMapEqZero4
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureMatrixFilterDefs8
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasureNnreal11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207


section AuxStruct209

def aux_sym_439 (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -a; 0, 1]

theorem det_lem_46 (a : ℤ) : (aux_sym_439 a).det = 1 := by
  simp [aux_sym_439, Matrix.det_fin_two]

theorem aux_lem_11125 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) :
    Pairwise fun v v' => aux_sym_439 (ν v) 0 0 * aux_sym_439 (ν v') 0 1 - aux_sym_439 (ν v) 0 1 * aux_sym_439 (ν v') 0 0 ≠ 0 := by
  intro v v' h
  have h' := hν.ne h
  simp [aux_sym_439]
  omega

def auxDef_4804 {k : ℕ} (ν : Fin k → ℤ) (pt : ℤ × ℤ) : Prop :=
  Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, pt.1 - ν v * pt.2 ≠ 0

variable {Γ : Type} [Fintype Γ] {k : ℕ}

def nnrealDef_29 {ν : Fin k → ℤ} (hν : Function.Injective ν) (t : ℝ≥0) (R : ℕ) (z : Fin k → AuxStruct302 w Γ)
    (X : aux_sym_1797 → Γ) : aux_sym_10033.AuxStruct29 w.A.M k :=
  matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
    (fun v => aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) R (fun v => aux_sym_10033.aux_lem_6400 R _)

def nnrealDef_80 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) : w.A.M.F :=
  ((k : ℝ≥0) * t)⁻¹ • ((nnrealDef_29 hν t R z X).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728

theorem of_nnreal_lem_59 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → AuxStruct302 w Γ) : Eqv (nnrealDef_80 hν pt t R z) := by
  intro g X hX
  have h : ∀ v, t • (z v).Y (aux_decl_574 g X) = g • (t • (z v).Y X) := fun v => by
    rw [← (z v).eqv g X hX]
    exact (smul_comm g t _).symm
  simp only [nnrealDef_80, nnrealDef_29]
  rw [smul_comm g, AuxNs6437.of_matrix_det_lem_44]
  simp only [h]

theorem eq_zero_of_nnreal_lem_49 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : (nnrealDef_80 hν pt t R z X).aux_sym_181 = 0 := by
  simp only [nnrealDef_80]
  rw [aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_eq_zero_lem_991 (aux_eq_lem_4943 w.A), mul_zero]

theorem of_nnreal_lem_230 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : aux_sym_34 X (nnrealDef_80 hν pt t R z X) :=
  (of_nnreal_lem_59 hν pt t R z).aux_sym_35 hX

def aux_sym_5632 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → AuxStruct302 w Γ) : AuxStruct302 w Γ where
  Y := nnrealDef_80 hν pt t R z
  eqv := of_nnreal_lem_59 hν pt t R z
  mean := eq_zero_of_nnreal_lem_49 hν pt t R z
  fix := of_nnreal_lem_230 hν pt t R z

end AuxStruct209

section h_step_9607

variable {Γ Θ aux_sym_2771 : Type} [Fintype Γ] [Fintype Θ] [Fintype aux_sym_2771]

def aux_sym_314 (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → aux_sym_2771) (y : AuxStruct302 w Γ) : AuxStruct302 w Γ :=
  aux_sym_1960 ρ (nnreal_aux ρ ψ (nnreal_aux ρ φ y))

end h_step_9607

section AuxNs1836

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

theorem zmod_lem_163 :
    AuxNs234 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmodDef_292 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // zmodDef_292 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [zmodDef_292]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [zmodDef_292] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem zmod_lem :
    AuxNs234 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_292 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zmodDef_292 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [zmodDef_292]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zmodDef_292] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem zmod_of_nnreal_lem_12 (θ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α))) :
    Eqv fun V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) =>
      y.Y (fun o => zmodDef_292 (V o).1 (V o).2) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2 := by
  intro g V hV
  have hu : AuxNs2909 fun o => zmodDef_292 (V o).1 (V o).2 := hV.comp zmod_lem_163
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [aux_sym_5795, smul_comm, aux_sym_7913 g hL, y.eqv g _ hu]
  rfl

theorem eq_zero_of_zmod_nnreal_lem_7 (θ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : AuxNs2909 V) :
    (y.Y (fun o => zmodDef_292 (V o).1 (V o).2) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2).aux_sym_181 = 0 := by
  have hu : AuxNs2909 fun o => zmodDef_292 (V o).1 (V o).2 := hV.comp zmod_lem_163
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, y.mean _ hu, aux_eq_zero_lem_1193 _ hL, mul_zero, add_zero]

theorem of_zmod_nnreal_lem_14 (θ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : AuxNs2909 V) :
    aux_sym_34 V (y.Y (fun o => zmodDef_292 (V o).1 (V o).2) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2) := by
  have hu : AuxNs2909 fun o => zmodDef_292 (V o).1 (V o).2 := hV.comp zmod_lem_163
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : aux_sym_34 V (y.Y fun o => zmodDef_292 (V o).1 (V o).2) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : aux_sym_34 V (aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2) :=
    (aux_sym_9660 hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [aux_sym_5795, smul_comm, h₁ g hg, h₂ g hg]

def zmodNnrealDef_21 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : AuxStruct302 w (∀ α, ZMod (q α))) :
    AuxStruct302 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  Y V := y.Y (fun o => zmodDef_292 (V o).1 (V o).2) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2
  eqv := zmod_of_nnreal_lem_12 θ y
  mean := eq_zero_of_zmod_nnreal_lem_7 θ y
  fix := of_zmod_nnreal_lem_14 θ y

def zmod_nnreal_aux_2 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : AuxStruct302 w (∀ α, ZMod (q α))) :
    AuxStruct302 w (∀ α, ZMod (q α)) :=
  push (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y))

theorem zmod_of_nnreal_lem_20 (ρ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α))) :
    Eqv fun V : aux_sym_1797 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) =>
      y.Y (fun o => zmodDef_292 (V o).2 (V o).1) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2 := by
  intro g V hV
  have hu : AuxNs2909 fun o => zmodDef_292 (V o).2 (V o).1 := hV.comp zmod_lem
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [aux_sym_5795, smul_comm, aux_sym_7913 g hL, y.eqv g _ hu]
  rfl

theorem eq_zero_of_zmod_nnreal_lem_12 (ρ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (V : aux_sym_1797 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : AuxNs2909 V) :
    (y.Y (fun o => zmodDef_292 (V o).2 (V o).1) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2).aux_sym_181 = 0 := by
  have hu : AuxNs2909 fun o => zmodDef_292 (V o).2 (V o).1 := hV.comp zmod_lem
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, y.mean _ hu, aux_eq_zero_lem_1193 _ hL, mul_zero, add_zero]

theorem of_zmod_nnreal_lem_36 (ρ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (V : aux_sym_1797 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : AuxNs2909 V) :
    aux_sym_34 V (y.Y (fun o => zmodDef_292 (V o).2 (V o).1) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2) := by
  have hu : AuxNs2909 fun o => zmodDef_292 (V o).2 (V o).1 := hV.comp zmod_lem
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : aux_sym_34 V (y.Y fun o => zmodDef_292 (V o).2 (V o).1) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : aux_sym_34 V (aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2) :=
    (aux_sym_9660 hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [aux_sym_5795, smul_comm, h₁ g hg, h₂ g hg]

def zmodNnrealDef_24 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : AuxStruct302 w (∀ α, ZMod (q α))) :
    AuxStruct302 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y V := y.Y (fun o => zmodDef_292 (V o).2 (V o).1) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2
  eqv := zmod_of_nnreal_lem_20 ρ y
  mean := eq_zero_of_zmod_nnreal_lem_12 ρ y
  fix := of_zmod_nnreal_lem_36 ρ y

def aux_decl_105 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : AuxStruct302 w (∀ α, ZMod (q α))) :
    AuxStruct302 w (∀ α, ZMod (q' α)) :=
  push (zmodNnrealDef_24 ρ q' y)

end AuxNs1836

section Relations

variable {Γ : Type} [Fintype Γ]

def aux_sym_7087 (y y' : AuxStruct302 w Γ) (e : ℝ) : Prop := ∀ X : aux_sym_1797 → Γ, AuxNs2909 X → dist (y.Y X) (y'.Y X) ≤ e

def AuxNs243 (y : AuxStruct302 w Γ) (R D o : ℝ) : Prop := ∀ X : aux_sym_1797 → Γ, AuxNs2909 X → w.aux_sym_49 (y.Y X) R D o

def AuxNs5581 (y : AuxStruct302 w Γ) (R o : ℝ) : Prop :=
  ∀ X : aux_sym_1797 → Γ, AuxNs2909 X → ∃ u : w.A.M.F, aux_sym_740 u R ∧ dist u (y.Y X) ≤ o

def AuxNs462 (y : AuxStruct302 w Γ) (S Λ e : ℝ) : Prop :=
  ∀ X X' : aux_sym_1797 → Γ, AuxNs2909 X → AuxNs2909 X' → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → aux_sym_297 (fun o => X o ≠ X' o) ≤ τ →
    dist (y.Y X) (y.Y X') ≤ e + Λ * aux_sym_406 τ S

end Relations


section Laws

variable {Γ Γ' Φ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ]

theorem aux_lem_18682 (e : Γ' ≃ Γ) : AuxNs234 e := by
  intro c
  have h1 : Nat.card {a // e a = c} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨e.symm c, e.apply_symm_apply c⟩, fun x =>
      Subtype.ext ((e.symm_apply_apply x.1).symm.trans (congrArg e.symm x.2))⟩
  rw [h1, one_mul, Fintype.card_congr e]

theorem aux_lem_22134 : AuxNs234 (Prod.snd : Φ × Γ → Γ) := by
  intro c
  have e : {a : Φ × Γ // a.2 = c} ≃ Φ :=
    { toFun := fun a => a.1.1
      invFun := fun x => ⟨(x, c), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem aux_lem_22755 : AuxNs234 (Prod.fst : Γ × Φ → Γ) := by
  intro c
  have e : {a : Γ × Φ // a.1 = c} ≃ Φ :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c, x), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem aux_eq_lem_14559 (y : AuxStruct302 w (Γ × Φ)) (X : aux_sym_1797 → Γ) (U : aux_sym_1797 → Φ) (h : AuxNs2909 (aux_sym_352 X U)) :
    (push y).Y X = aux_decl_921 X (y.Y (aux_sym_352 X U)) :=
  aux_eq_lem_8753 y X U h

theorem aux_eq_lem_7095 (y : AuxStruct302 w Γ) (X X' : aux_sym_1797 → Γ) (hX : AuxNs2909 X) (hX' : AuxNs2909 X') :
    aux_sym_2804 (y.Y X) = aux_sym_2804 (y.Y X') := by
  obtain ⟨g, hg⟩ := AuxNs4126.aux_lem_17624 hX hX'
  rw [← hg, ← y.eqv g X hX]
  have hip : aux_sym_6129 (g • y.Y X) (g • y.Y X) = aux_sym_6129 (y.Y X) (y.Y X) := aux_sym_5245 g _ _
  have hsq : ∀ x : w.A.M.F, aux_sym_6129 x x = aux_sym_2804 x ^ 2 := fun x => by
    simp only [aux_sym_6129, dist_self]; ring
  rw [hsq, hsq] at hip
  exact ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hip).symm

open Classical in
def aux_sym_1607 (y : AuxStruct302 w Γ) : ℝ := if h : ∃ X : aux_sym_1797 → Γ, AuxNs2909 X then aux_sym_2804 (y.Y h.choose) else 0

theorem aux_eq_lem_14495 (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : aux_sym_1607 y = aux_sym_2804 (y.Y X) := by
  have hex : ∃ X : aux_sym_1797 → Γ, AuxNs2909 X := ⟨X, hX⟩
  rw [aux_sym_1607, dif_pos hex]
  exact aux_eq_lem_7095 y _ _ hex.choose_spec hX

end Laws

end AuxNs207

end aux_sym_10207
