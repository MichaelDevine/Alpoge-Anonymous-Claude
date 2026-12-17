module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs9
public import Proofs.Galois.GaloisNumberFieldDist12

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_2505

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p}

def aux_sym_7087 (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : aux_sym_1797 → 𝓞 L, Loc V₀ ∧ aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o + u * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x

def auxDef_1186 (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) (x : w.W.M.F) : Prop :=
  w.AuxNs6522 sc (D.aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.aux_sym_7877.τ) (some (.inr ()), D.aux_sym_7877.τ)) D.aux_sym_7877.V x

end aux_sym_2505

structure AuxNs4385 (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] (N : ℕ) [NeZero N]
    (aux_sym_4014 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt}
    {p : aux_sym_360 L} (S : AuxNs2966 w.toAuxStruct6 cp p) where
  D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S
  E : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S
  X_eq : E.aux_sym_7877.X = D.aux_sym_7877.X
  aux_sym_8968 : E.Y = D.Y
  fld_2483 : E.aux_sym_7877.T₀ = D.aux_sym_7877.T₀
  aux_sym_7830 : E.ul = D.ul
  fld_2551 : E.c₀ = D.c₀
  fld_974 : D.aux_sym_7877.aux_sym_998 = g.β
  fld_533 : E.aux_sym_7877.aux_sym_998 = g.β
  b : ℕ
  b' : ℕ
  node : ∀ a : 𝓞 L, ∃ s : aux_sym_7243 p.1.P,
    s ^ ((p.1.P : ℕ) ^ b) = p.1.ι (D.aux_sym_7877.τ • a) ∧ s ^ ((p.1.P : ℕ) ^ b') = p.1.ι (E.aux_sym_7877.τ • a)
  wide : max (((p.1.P : ℕ) : ℝ) ^ b * D.hi) (((p.1.P : ℕ) : ℝ) ^ b' * E.hi) ≤
    Fintype.card C / 2 * min (((p.1.P : ℕ) : ℝ) ^ b * D.lo) (((p.1.P : ℕ) : ℝ) ^ b' * E.lo)
  aux_sym_6434 : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b' * E.lo) ∨
    ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b * D.lo)
  xs : C → w.W.M.F
  fld_833 : ∀ v, D.aux_sym_7087 (D.ul v) (xs v)
  us : C → w.W.M.F
  fld_2148 : ∀ v, E.aux_sym_7087 (D.ul v) (us v)
  aux_sym_7192 : ∀ v, aux_sym_2804 (S.aux_sym_27 (xs v)) = aux_sym_2804 (S.aux_sym_27 (xs D.c₀))
  aux_sym_10794 : ∀ v, aux_sym_2804 (S.aux_sym_27 (us v)) = aux_sym_2804 (S.aux_sym_27 (us D.c₀))
  aux_sym_4277 : ∀ v, aux_sym_6129 (S.aux_sym_27 (xs v)) (S.aux_sym_27 (us v)) = aux_sym_6129 (S.aux_sym_27 (xs D.c₀)) (S.aux_sym_27 (us D.c₀))
  u' : w.W.M.F
  fld_2762 : E.auxDef_1186 u'
  v₁ : C
  aux_sym_10320 : ℝ
  fld_2892 : 0 ≤ aux_sym_10320
  fld_71 : aux_sym_6129 (S.aux_sym_27 (us v₁)) (E.aux_sym_7528 E.aux_sym_7877.X) ≤ E.aux_sym_1612 + aux_sym_10320
  aux_sym_10766 : w.W.M.F
  aux_sym_4386 : w.W.M.F
  fld_1687 : aux_sym_9833.Field.AuxNs305.AuxNs6591 w.toAuxStruct6 (aux_sym_9505 w.W D.aux_sym_7877.X)
  fld_1181 : aux_sym_9833.Field.AuxNs305.AuxNs6591 w.toAuxStruct6 aux_sym_10766
  fld_2449 : aux_sym_9833.Field.AuxNs305.AuxNs6591 w.toAuxStruct6 (aux_sym_9505 w.W D.Y)
  fld_30 : aux_sym_9833.Field.AuxNs305.AuxNs6591 w.toAuxStruct6 aux_sym_4386
  fld_522 : aux_sym_6440.aux_sym_9799 (aux_sym_9505 w.W D.aux_sym_7877.X) aux_sym_10766
  fld_2713 : aux_sym_6440.aux_sym_9799 (aux_sym_9505 w.W D.Y) aux_sym_4386
  fld_938 : aux_sym_6440.AuxNs5301 (aux_sym_9505 w.W D.aux_sym_7877.X) aux_sym_10766 (xs D.c₀)
  fld_1708 : aux_sym_6440.AuxNs5301 (aux_sym_9505 w.W D.aux_sym_7877.X) aux_sym_10766 u'
  fld_515 : aux_sym_6440.AuxNs5301 (aux_sym_9505 w.W D.Y) aux_sym_4386 (xs D.c₀)
  fld_823 : aux_sym_6440.AuxNs5301 (aux_sym_9505 w.W D.Y) aux_sym_4386 u'
  fld_1303 : aux_sym_6129 (xs D.c₀) (aux_sym_9505 w.W D.aux_sym_7877.X) ≤ D.sumDef_92 + aux_sym_10320
  fld_1541 : aux_sym_6129 (xs D.c₀) (aux_sym_9505 w.W D.Y) ≤ D.aux_sym_1612 + aux_sym_10320
  fld_2142 : aux_sym_6129 u' (aux_sym_9505 w.W D.aux_sym_7877.X) ≤ E.aux_sym_1612 + aux_sym_10320
  fld_1380 : aux_sym_6129 u' (aux_sym_9505 w.W D.Y) ≤ E.sumDef_92 + aux_sym_10320
  aux_sym_10773 : |aux_sym_2804 (S.aux_sym_27 u') ^ 2 - aux_sym_2804 (S.aux_sym_27 (us D.c₀)) ^ 2| ≤ aux_sym_10320
  aux_sym_924 : ℝ
  fld_1782 : 1 ≤ aux_sym_924
  aux_sym_6003 : D.hi ≤ g.β * aux_sym_924 ∧ E.hi ≤ g.β * aux_sym_924
  fld_2477 : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ g.β * aux_sym_924 ∧ ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ g.β * aux_sym_924
  pow_le : ((p.1.P : ℕ) : ℝ) ^ b ≤ aux_sym_924 ^ 3 ∧ ((p.1.P : ℕ) : ℝ) ^ b' ≤ aux_sym_924 ^ 3
  aux_sym_9458 : aux_sym_2804 (S.aux_sym_27 (xs D.c₀)) ^ 2 ≤ aux_sym_924 ∧ aux_sym_2804 (S.aux_sym_27 (us D.c₀)) ^ 2 ≤ aux_sym_924 ∧ aux_sym_2804 (S.aux_sym_27 u') ^ 2 ≤ aux_sym_924
  fld_1677 : g.η⁻¹ ≤ aux_sym_924
  aux_sym_6187 : g.η ≤ 1
  aux_sym_1658 : D.aux_sym_1718 ≤ aux_sym_924 ∧ D.aux_sym_1612 ≤ aux_sym_924 ∧ D.sumDef_92 ≤ aux_sym_924 ∧ E.aux_sym_1718 ≤ aux_sym_924 ∧ E.aux_sym_1612 ≤ aux_sym_924 ∧ E.sumDef_92 ≤ aux_sym_924
  fld_2578 : aux_sym_924 ≤ sc.T ^ ((1 : ℝ) / 10)
  aux_sym_2657 : aux_sym_2804 (S.aux_sym_7528 D.aux_sym_7877.X) ^ 2 ≤ aux_sym_924 ∧ aux_sym_2804 (S.aux_sym_7528 D.Y) ^ 2 ≤ aux_sym_924

end aux_sym_10207.AuxNs316
