module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureFilterNnreal12
public import Proofs.Measure.MeasureDistLogLe7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureMatrixNs42

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.AuxNs77.MeasureFilterNs20

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

omit [Fintype Φ] [DecidableEq Φ] in
theorem aux_eq_lem_13500 (v : AuxNs269) (x y : Φ × Fin (r + 1) → ℤ) :
    aux_decl_980 v (x + y) = aux_decl_980 v x + aux_decl_980 v y := by
  funext p
  cases v with
  | none => rfl
  | some s =>
    change (matrixDef_314 r s).mulVec ((fun l => x (p.1, l)) + fun l => y (p.1, l)) p.2 = _
    rw [Matrix.mulVec_add]
    rfl

def zmodDef_202 (v : AuxNs269) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
    (γ : Γ) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (zmodDef_66 p.1 (T γ), zmodDef_66 p.2 (aux_decl_980 v (lift p.1) - aux_decl_980 v (lift (zmodDef_66 p.1 (T γ)))))

omit [DecidableEq Φ] [Fintype Γ] in
theorem zmod_bijective_lem_13 (v : AuxNs269) (T : Γ → Φ × Fin (r + 1) → ℤ) (γ : Γ) :
    Function.Bijective fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_202 v T p γ := by
  rw [← Finite.injective_iff_bijective]
  rintro ⟨Z₁, A₁⟩ ⟨Z₂, A₂⟩ h
  simp only [zmodDef_202, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have aux_sym_5944 : Z₁ = Z₂ := by
    funext α
    have := congrFun h1 α
    simpa [zmodDef_66] using this
  subst aux_sym_5944
  refine Prod.ext rfl ?_
  funext α
  have := congrFun h2 α
  simpa [zmodDef_66] using this

def aux_sym_363 (v : AuxNs269) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : ∀ α, ZMod (q α) :=
  zmodDef_66 p.2 (aux_decl_980 v (lift p.1))

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [Fintype Γ] in
theorem eq_of_zmod_lem_10 (v : AuxNs269) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) : aux_sym_363 v (zmodDef_202 v T p γ) = aux_sym_363 v p := by
  funext α
  simp only [aux_sym_363, zmodDef_202, zmodDef_66, Pi.sub_apply]
  push_cast
  ring

def zmodDef_253 (v : AuxNs269) :
    ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ≃ ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  toFun p := (p.1, zmodDef_66 p.2 (aux_decl_980 v (lift p.1)))
  invFun p := (p.1, zmodDef_66 p.2 (-aux_decl_980 v (lift p.1)))
  left_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [zmodDef_66]
  right_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [zmodDef_66]

theorem of_zmod_lem_271 (v : AuxNs269) (X : aux_sym_1797 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : AuxNs2909 X) :
    AuxNs2909 fun o => aux_sym_363 v (X o) :=
  aux_lem_24513 AuxNs207.aux_lem_22134 _ (aux_lem_24513 (AuxNs207.aux_lem_18682 (zmodDef_253 v)) X hX)

def zmodDef_198 (v : AuxNs269) (Y : AuxStruct302 w (∀ α, ZMod (q α))) : AuxStruct302 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :=
  Y.aux_sym_254 (aux_sym_363 v) (of_zmod_lem_271 v)

theorem of_zmod_lem_188 (v : AuxNs269) (T : Γ → Φ × Fin (r + 1) → ℤ) (Y : AuxStruct302 w (∀ α, ZMod (q α))) :
    Le (zmodDef_202 v T) (zmodDef_198 (q' := q') v Y) (aux_sym_256 : AuxStruct302 w Γ) 0 := by
  refine ⟨zmod_bijective_lem_13 v T, fun A X _ => ?_⟩
  have e : (fun o => aux_sym_363 v (zmodDef_202 v T (A o) (X o))) = fun o => aux_sym_363 v (A o) :=
    funext fun o => eq_of_zmod_lem_10 v T (A o) (X o)
  change dist (Y.Y (fun o => aux_sym_363 v (A o)) ⊞₂ _) (Y.Y (fun o => aux_sym_363 v (zmodDef_202 v T (A o) (X o))) ⊞₂ _) ≤ 0
  rw [e, dist_self]

def aux_decl_489 (v : AuxNs269) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) :
    Φ × Fin (r + 1) → ℤ :=
  aux_decl_980 v (lift p.1) - aux_decl_980 v (lift (zmodDef_66 p.1 (T γ))) + aux_decl_980 v (T γ)

end aux_sym_10207.aux_sym_86.MeasureMatrixNs42
