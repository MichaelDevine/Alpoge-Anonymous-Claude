module
public import Proofs.ZMod.ZmodNnreal2
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasurableMeasureIntegrable95

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

variable {w : aux_sym_9833.AuxNs1686} {Pl h_step_43816 σ : Type} [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)

theorem aux_lem_29417 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    AuxNs234 fun V : Box Q × Box N => zmodDef_292 V.1 V.2 := by
  intro c
  let f : {V : Box Q × Box N // zmodDef_292 V.1 V.2 = c} ≃ Box N :=
    { toFun := fun V => V.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (Q α)), d), by
        funext α; simp [zmodDef_292]⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        subst h
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        simp [zmodDef_292]
      right_inv := fun d => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

def zmodDef_145 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, AuxStruct302 w (ZMod (Q α))) (u : ℤ) : AuxStruct302 w (Box Q) :=
  AuxNs207.aux_sym_254 (e.aux_sym_4519 u) (e.aux_lem_9120 u) (AuxStruct302.aux_decl_151 J)

def auxDef_11928 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, AuxStruct302 w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : AuxStruct302 w (Box N) :=
  AuxStruct302.proj (AuxNs207.nnreal_aux 1 Prod.fst (AuxNs207.aux_sym_254 (fun V : Box Q × Box N => zmodDef_292 V.1 V.2) aux_lem_29417
    (zmodDef_145 e J u)))

def auxDef_2464 (N : σ → ℕ) (H J : ℝ) : Prop := ∀ π, H * J * N (e.lo π) ≤ N (e.up π)

def nnrealSumDef_5 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, integralNnrealFinsetDef n (st α) (st α)

def nnrealSumDef_3 [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, (integralNnrealFinsetDef_5 n (st (e.up π)) - integralNnrealFinsetDef_5 n (st (e.lo π)))

def nnrealSumDef_16 [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ π, integralNnrealFinsetDef_3 n (st (e.up π))

def nnrealSumDef_20 [Fintype Pl] [Fintype h_step_43816] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, integralNnrealFinsetDef_3 n (st (e.lo π)) + ∑ i, integralNnrealFinsetDef_3 n (st (e (Sum.inr i)))

def nnrealDef_121 (st : σ → ℕ → ℝ → ℝ≥0) : Prop :=
  ∀ π m μ, st (e.lo π) m μ ≤ st (e.up π) m μ ∧ st (e.up π) (m + 1) μ ≤ st (e.lo π) m μ ∧
    st (e.up π) m μ ≤ 1 ∧ (st (e.up π) m μ = st (e.lo π) m μ ∨ 1 / 2 ≤ (st (e.up π) m μ : ℝ) - st (e.lo π) m μ)

def aux_sym_8068 : Pl ⊕ h_step_43816 → σ := Sum.elim e.lo fun i => e (Sum.inr i)

def zmodDef_281 {N : σ → ℕ} (v : ℤ) (Z : aux_sym_1797 → Box N) : aux_sym_1797 → ∀ π, ZMod (N (e.up π)) :=
  fun o π => e.aux_sym_4519 v (Z o) (e.up π)

def zmodDef_73 {N : σ → ℕ} (Z : aux_sym_1797 → Box N) : aux_sym_1797 → ∀ x, ZMod (N (aux_sym_8068 e x)) := fun o x => Z o (aux_sym_8068 e x)

end aux_sym_10207.AuxNs124
