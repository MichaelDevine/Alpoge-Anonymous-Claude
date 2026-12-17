module

public import Proofs.Measure.MeasureZmodDistDefs2
import Proofs.Measure.MeasureLinIndepZmodEq2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Metric.DistLogNnrealEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (w : aux_sym_9833.AuxNs1686)

structure AuxStruct302 (Γ : Type) [Fintype Γ] where
  Y : (aux_sym_1797 → Γ) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, AuxNs2909 X → (Y X).aux_sym_181 = 0
  fix : ∀ X, AuxNs2909 X → aux_sym_34 X (Y X)

namespace AuxStruct302

variable {w}

section Aux

theorem aux_lem_4574 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (α : σ) : AuxNs234 (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

theorem aux_sym_9113 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : aux_sym_1797 → Γ × Δ} (aux_sym_5944 : AuxNs2909 Z) :
    AuxNs2909 fun o => (Z o).1 :=
  AuxNs2909.aux_decl_90 (E := fun o => (Z o).1) (E' := fun o => (Z o).2) aux_sym_5944

theorem aux_sym_10511 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : aux_sym_1797 → Γ × Δ} (aux_sym_5944 : AuxNs2909 Z) :
    AuxNs2909 fun o => (Z o).2 :=
  AuxNs2909.snd (E := fun o => (Z o).1) (E' := fun o => (Z o).2) aux_sym_5944

theorem aux_lem_32191 {Δ : Type} {Z : aux_sym_1797 → Δ} {x y : w.A.M.F} (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) :
    aux_sym_34 Z (x ⊞₂ y) := by
  intro g hg
  rw [aux_sym_5795, hx g hg, hy g hg]

theorem of_nnreal_lem_92 {Δ : Type} {Z : aux_sym_1797 → Δ} {x : w.A.M.F} (hx : aux_sym_34 Z x) (c : ℝ≥0) : aux_sym_34 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem of_finset_lem_120 {Δ τ : Type} {Z : aux_sym_1797 → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, aux_sym_34 Z (u i)) : aux_sym_34 Z (aux_sym_4518 s u) := by
  intro g hg
  rw [eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun i hi => hu i hi g hg

end Aux

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

def auxDef_6884 (F : ∀ α, AuxStruct302 w (Γ α)) (X : aux_sym_1797 → ∀ α, Γ α) : w.A.M.F :=
  aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α

theorem aux_lem_5561 (F : ∀ α, AuxStruct302 w (Γ α)) : Eqv (auxDef_6884 F) := by
  intro g X hX
  simp only [auxDef_6884]
  rw [eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun α _ => (F α).eqv g _ (hX.comp (aux_lem_4574 α))

theorem aux_eq_zero_lem_210 (F : ∀ α, AuxStruct302 w (Γ α)) (X : aux_sym_1797 → ∀ α, Γ α) (hX : AuxNs2909 X) : (auxDef_6884 F X).aux_sym_181 = 0 := by
  simp only [auxDef_6884]
  rw [aux_sym_9833.of_finset_lem_230]
  exact Finset.sum_eq_zero fun α _ => (F α).mean _ (hX.comp (aux_lem_4574 α))

theorem aux_lem_6642 (F : ∀ α, AuxStruct302 w (Γ α)) (X : aux_sym_1797 → ∀ α, Γ α) (hX : AuxNs2909 X) : aux_sym_34 X (auxDef_6884 F X) := by
  simp only [auxDef_6884]
  exact of_finset_lem_120 _ fun α _ =>
    ((F α).fix _ (hX.comp (aux_lem_4574 α))).mono fun ω ω' h => congrFun h α

def aux_decl_151 (F : ∀ α, AuxStruct302 w (Γ α)) : AuxStruct302 w (∀ α, Γ α) where
  Y := auxDef_6884 F
  eqv := aux_lem_5561 F
  mean := aux_eq_zero_lem_210 F
  fix := aux_lem_6642 F

end Pi

section Box

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def auxDef_1428 (ξ : AuxStruct302 w Γ) (y : AuxStruct302 w Δ) (Z : aux_sym_1797 → Γ × Δ) : w.A.M.F :=
  ξ.Y (fun o => (Z o).1) ⊞₂ y.Y (fun o => (Z o).2)

theorem aux_lem_27945 (ξ : AuxStruct302 w Γ) (y : AuxStruct302 w Δ) : Eqv (auxDef_1428 ξ y) := by
  intro g Z aux_sym_5944
  simp only [auxDef_1428]
  rw [aux_sym_5795, ξ.eqv g _ (aux_sym_9113 aux_sym_5944), y.eqv g _ (aux_sym_10511 aux_sym_5944)]
  rfl

theorem aux_eq_zero_lem_261 (ξ : AuxStruct302 w Γ) (y : AuxStruct302 w Δ) (Z : aux_sym_1797 → Γ × Δ) (aux_sym_5944 : AuxNs2909 Z) :
    (auxDef_1428 ξ y Z).aux_sym_181 = 0 := by
  simp only [auxDef_1428]
  rw [aux_sym_6440.aux_eq_lem_2289, ξ.mean _ (aux_sym_9113 aux_sym_5944), y.mean _ (aux_sym_10511 aux_sym_5944), add_zero]

theorem aux_lem_17372 (ξ : AuxStruct302 w Γ) (y : AuxStruct302 w Δ) (Z : aux_sym_1797 → Γ × Δ) (aux_sym_5944 : AuxNs2909 Z) : aux_sym_34 Z (auxDef_1428 ξ y Z) := by
  simp only [auxDef_1428]
  exact aux_lem_32191 ((ξ.fix _ (aux_sym_9113 aux_sym_5944)).mono fun ω ω' h => congrArg Prod.fst h)
    ((y.fix _ (aux_sym_10511 aux_sym_5944)).mono fun ω ω' h => congrArg Prod.snd h)

def box (ξ : AuxStruct302 w Γ) (y : AuxStruct302 w Δ) : AuxStruct302 w (Γ × Δ) where
  Y := auxDef_1428 ξ y
  eqv := aux_lem_27945 ξ y
  mean := aux_eq_zero_lem_261 ξ y
  fix := aux_lem_17372 ξ y

end Box

section h_step_28245

variable {Γ : Type} [Fintype Γ]

theorem of_nnreal_lem_41 (c : ℝ≥0) (ξ : AuxStruct302 w Γ) : Eqv fun X => c • ξ.Y X := by
  intro g X hX
  rw [smul_comm, ξ.eqv g X hX]

theorem eq_zero_of_nnreal_lem_37 (c : ℝ≥0) (ξ : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : (c • ξ.Y X).aux_sym_181 = 0 := by
  rw [aux_sym_6440.aux_sym_1080, ξ.mean X hX, mul_zero]

theorem of_nnreal_lem_376 (c : ℝ≥0) (ξ : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : aux_sym_34 X (c • ξ.Y X) := by
  exact of_nnreal_lem_92 (ξ.fix X hX) c

def smul (c : ℝ≥0) (ξ : AuxStruct302 w Γ) : AuxStruct302 w Γ where
  Y X := c • ξ.Y X
  eqv := of_nnreal_lem_41 c ξ
  mean := eq_zero_of_nnreal_lem_37 c ξ
  fix := of_nnreal_lem_376 c ξ

theorem of_nnreal_lem_93 (c : ℝ≥0) : Eqv fun X : aux_sym_1797 → Γ => c • aux_sym_9505 w.A.toAuxStruct53 X := by
  intro g X hX
  rw [smul_comm, aux_sym_7913 g hX.1]

theorem eq_zero_of_nnreal_lem_8 (c : ℝ≥0) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : (c • aux_sym_9505 w.A.toAuxStruct53 X).aux_sym_181 = 0 := by
  rw [aux_sym_6440.aux_sym_1080, (aux_lem_13361 hX.1).aux_sym_181, mul_zero]

theorem of_nnreal_lem_370 (c : ℝ≥0) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : aux_sym_34 X (c • aux_sym_9505 w.A.toAuxStruct53 X) := by
  exact of_nnreal_lem_92 (aux_sym_9660 hX.1) c

def aux_sym_8746 (c : ℝ≥0) : AuxStruct302 w Γ where
  Y X := c • aux_sym_9505 w.A.toAuxStruct53 X
  eqv := of_nnreal_lem_93 c
  mean := eq_zero_of_nnreal_lem_8 c
  fix := of_nnreal_lem_370 c

end h_step_28245

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem aux_lem_27604 (ξ : AuxStruct302 w Γ) (f : Γ' → Γ) (hf : ∀ X : aux_sym_1797 → Γ', AuxNs2909 X → AuxNs2909 fun o => f (X o)) :
    Eqv fun X : aux_sym_1797 → Γ' => ξ.Y fun o => f (X o) := by
  intro g X hX
  exact ξ.eqv g _ (hf X hX)

theorem aux_eq_zero_lem_51 (ξ : AuxStruct302 w Γ) (f : Γ' → Γ) (hf : ∀ X : aux_sym_1797 → Γ', AuxNs2909 X → AuxNs2909 fun o => f (X o))
    (X : aux_sym_1797 → Γ') (hX : AuxNs2909 X) : (ξ.Y fun o => f (X o)).aux_sym_181 = 0 :=
  ξ.mean _ (hf X hX)

theorem aux_lem_16143 (ξ : AuxStruct302 w Γ) (f : Γ' → Γ) (hf : ∀ X : aux_sym_1797 → Γ', AuxNs2909 X → AuxNs2909 fun o => f (X o))
    (X : aux_sym_1797 → Γ') (hX : AuxNs2909 X) : aux_sym_34 X (ξ.Y fun o => f (X o)) := by
  exact (ξ.fix _ (hf X hX)).mono fun ω ω' h => congrArg f h

def aux_sym_254 (ξ : AuxStruct302 w Γ) (f : Γ' → Γ) (hf : ∀ X : aux_sym_1797 → Γ', AuxNs2909 X → AuxNs2909 fun o => f (X o)) :
    AuxStruct302 w Γ' where
  Y X := ξ.Y fun o => f (X o)
  eqv := aux_lem_27604 ξ f hf
  mean := aux_eq_zero_lem_51 ξ f hf
  fix := aux_lem_16143 ξ f hf

end Comap

section h_step_14000

variable {Γ : Type} [Fintype Γ]

theorem aux_lem_2427 (ξ y : AuxStruct302 w Γ) : Eqv fun X => ξ.Y X ⊞₂ y.Y X := by
  intro g X hX
  rw [aux_sym_5795, ξ.eqv g X hX, y.eqv g X hX]

theorem aux_eq_zero_lem_729 (ξ y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : (ξ.Y X ⊞₂ y.Y X).aux_sym_181 = 0 := by
  rw [aux_sym_6440.aux_eq_lem_2289, ξ.mean X hX, y.mean X hX, add_zero]

theorem aux_lem_27583 (ξ y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : aux_sym_34 X (ξ.Y X ⊞₂ y.Y X) := by
  exact aux_lem_32191 (ξ.fix X hX) (y.fix X hX)

def auxDef_12680 (ξ y : AuxStruct302 w Γ) : AuxStruct302 w Γ where
  Y X := ξ.Y X ⊞₂ y.Y X
  eqv := aux_lem_2427 ξ y
  mean := aux_eq_zero_lem_729 ξ y
  fix := aux_lem_27583 ξ y

end h_step_14000

end AuxStruct302

def _root_.aux_sym_9833.AuxNs1686.AuxStruct96.toAuxStruct302 {ω : AuxNs26} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (J : w.AuxStruct96 ω q n a R B e τ ε) : AuxStruct302 w (ZMod q) where
  Y := J.Y
  eqv := J.eqv
  mean := J.mean
  fix := J.fix

end aux_sym_10207
