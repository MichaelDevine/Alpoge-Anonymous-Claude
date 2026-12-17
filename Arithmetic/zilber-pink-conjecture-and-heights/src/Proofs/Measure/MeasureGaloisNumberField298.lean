module
public import Proofs.Measure.MeasureIntegralGaloisLe8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_2505

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}

def aux_sym_7087 (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : aux_sym_1797 → 𝓞 L, Loc V₀ ∧ aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o + u * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x

def auxDef_1186 (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p) (x : w.W.M.F) : Prop :=
  w.AuxNs6522 sc (D.aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.aux_sym_7877.τ) (some (.inr ()), D.aux_sym_7877.τ)) D.aux_sym_7877.V x

end aux_sym_2505

structure AuxNs3891 (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] (N : ℕ) [NeZero N]
    (aux_sym_4014 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (C : Type) [Fintype C] [DecidableEq C] (p : aux_sym_360 L) where
  D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p
  E : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p
  X_eq : E.aux_sym_7877.X = D.aux_sym_7877.X
  aux_sym_8968 : E.Y = D.Y
  fld_2483 : E.aux_sym_7877.T₀ = D.aux_sym_7877.T₀
  aux_sym_7830 : E.ul = D.ul
  fld_2551 : E.c₀ = D.c₀
  fld_974 : D.aux_sym_7877.aux_sym_998 = g.β
  aux_sym_5427 : ℝ
  fld_1559 : 100 ≤ aux_sym_5427
  T_eq : sc.T = aux_sym_5427 ^ 30
  B : aux_sym_788
  hB : B.Is fun o => (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o, D.Y o)
  aux_sym_6369 : aux_sym_788
  hBX : aux_sym_6369.Is D.aux_sym_7877.X
  aux_sym_2822 : aux_sym_788
  aux_sym_2192 : aux_sym_2822.Is D.Y
  xs : C → w.W.M.F
  fld_833 : ∀ v, D.aux_sym_7087 (D.ul v) (xs v)
  us : C → w.W.M.F
  fld_2148 : ∀ v, E.aux_sym_7087 (D.ul v) (us v)
  u' : w.W.M.F
  fld_2762 : E.auxDef_1186 u'
  aux_sym_7192 : ∀ v, aux_sym_2804 (w.auxDef_6224 p (xs v)) = aux_sym_2804 (w.auxDef_6224 p (xs D.c₀))
  aux_sym_10794 : ∀ v, aux_sym_2804 (w.auxDef_6224 p (us v)) = aux_sym_2804 (w.auxDef_6224 p (us D.c₀))
  aux_sym_4277 : ∀ v, aux_sym_6129 (w.auxDef_6224 p (xs v)) (w.auxDef_6224 p (us v)) = aux_sym_6129 (w.auxDef_6224 p (xs D.c₀)) (w.auxDef_6224 p (us D.c₀))
  aux_sym_663 : aux_sym_2804 (w.auxDef_6224 p (xs D.c₀)) ^ 2 ≤ aux_sym_5427 ^ 6
  aux_sym_6410 : aux_sym_2804 (w.auxDef_6224 p (us D.c₀)) ^ 2 ≤ aux_sym_5427 ^ 6
  aux_sym_7832 : aux_sym_2804 (w.auxDef_6224 p u') ^ 2 ≤ aux_sym_5427 ^ 6
  aux_sym_3172 : ℝ
  fld_2038 : 0 ≤ aux_sym_3172
  fld_2660 : aux_sym_3172 ≤ aux_sym_5427 ^ (-145 : ℤ)
  aux_sym_10773 : |aux_sym_2804 (w.auxDef_6224 p u') ^ 2 - aux_sym_2804 (w.auxDef_6224 p (us D.c₀)) ^ 2| ≤ aux_sym_3172
  aux_sym_1658 : aux_sym_2804 (w.auxDef_6224 p (us D.c₀)) ^ 2 ≤ E.aux_sym_1718 + aux_sym_3172
  aux_sym_4994 : E.aux_sym_1718 + E.aux_sym_1612 ≤ aux_sym_2804 (w.auxDef_6224 p (us D.c₀)) ^ 2 + aux_sym_3172
  aux_sym_10747 : aux_sym_6129 (w.auxDef_6224 p (xs D.c₀)) (D.aux_sym_7528 D.aux_sym_7877.X) ≤ D.sumDef_92 + aux_sym_3172
  aux_sym_10615 : aux_sym_6129 (w.auxDef_6224 p u') (D.aux_sym_7528 D.Y) ≤ E.sumDef_92 + aux_sym_3172
  aux_sym_938 : -aux_sym_3172 ≤ aux_sym_6129 (w.auxDef_6224 p u') (w.auxDef_6224 p (aux_sym_6369.aux_sym_191 w.W))
  negY : -(D.aux_sym_1612 + aux_sym_3172) ≤ aux_sym_6129 (w.auxDef_6224 p (xs D.c₀)) (w.auxDef_6224 p (aux_sym_2822.aux_sym_191 w.W))
  aux_sym_1129 : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (B.top w.W)) (w.auxDef_6224 p (B.aux_sym_191 w.W))
  aux_sym_7448 : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (aux_sym_6369.top w.W)) (w.auxDef_6224 p (aux_sym_6369.aux_sym_191 w.W))
  aux_sym_7652 : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (aux_sym_2822.top w.W)) (w.auxDef_6224 p (aux_sym_2822.aux_sym_191 w.W))
  aux_sym_8226 : aux_sym_6440.AuxNs5301 (w.auxDef_6224 p (aux_sym_2822.top w.W)) (w.auxDef_6224 p (aux_sym_2822.aux_sym_191 w.W)) (w.auxDef_6224 p u')
  aux_sym_4535 : aux_sym_6440.AuxNs5301 (w.auxDef_6224 p (aux_sym_6369.top w.W)) (w.auxDef_6224 p (aux_sym_6369.aux_sym_191 w.W)) (w.auxDef_6224 p (xs D.c₀))
  aux_sym_7323 : E.sumDef_92 ≤ aux_sym_5427
  aux_sym_2004 : aux_sym_2804 (D.aux_sym_7528 D.aux_sym_7877.X) ^ 2 ≤ aux_sym_5427
  aux_sym_7424 : aux_sym_2804 (D.aux_sym_7528 D.Y) ^ 2 ≤ aux_sym_5427
  aux_sym_667 : ∀ q, 2 * auxDef_5197 sc g ≤ q →
    (w.res p).aux_sym_83 E.cur.D.aux_sym_228 OnePoint.infty q ≤ E.aux_sym_7097 (6 * E.aux_sym_2174 * √sc.T)

namespace AuxNs3891

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (S : AuxNs3891 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

def Φ (v : C) : (w.A.res p.1.P).M.F := w.auxDef_6224 p (S.xs v)

def u (v : C) : (w.A.res p.1.P).M.F := w.auxDef_6224 p (S.us v)

def aux_sym_6063 : ℝ := aux_sym_2804 (S.Φ S.D.c₀) ^ 2

def aux_sym_6170 : ℝ := aux_sym_2804 (S.u S.D.c₀) ^ 2

def δ : ℝ≥0 := (S.aux_sym_5427 ^ (-40 : ℤ)).toNNReal

def aux_sym_2487 : ℝ := g.β * S.aux_sym_5427 ^ (-140 : ℤ)

def nnrealDef_102 (ζ : AuxNs4528 (primeDef_6 p.1.P) (w.A.res p.1.P).M) (aux_sym_2277 HI : ℝ≥0) (aux_sym_1718 aux_sym_1612 : ℝ) : Prop :=
  ζ.AuxNs1207 ∧ aux_sym_2804 ζ ^ 2 ≤ S.aux_sym_6063 + S.aux_sym_5427 ^ (-200 : ℤ) ∧
  (HI : ℝ) * aux_sym_1612 - S.aux_sym_2487 ≤ AuxNs4528.aux_sym_281 OnePoint.infty (HI • S.E.aux_sym_7528 S.E.Y) ζ - ζ.aux_sym_92 ∧
  (∀ v, (aux_sym_2277 : ℝ) * aux_sym_1718 - S.aux_sym_2487 ≤ AuxNs4528.aux_sym_281 (S.E.aux_sym_283 v) (aux_sym_2277 • S.E.aux_sym_7528 fun o => (S.E.aux_sym_3073 v o, S.E.aux_sym_7877.T₀ o)) ζ) ∧
  (∀ v, ((S.δ * aux_sym_2277 : ℝ≥0) : ℝ) * S.aux_sym_6063 - S.aux_sym_2487 ≤ AuxNs4528.aux_sym_281 (S.E.aux_sym_283 v) ((S.δ * aux_sym_2277) • S.Φ v) ζ) ∧
  -(HI : ℝ) * (aux_sym_1718 + aux_sym_1612) - S.aux_sym_2487 ≤ HI * aux_sym_6129 ζ (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) (w.auxDef_6224 p (S.B.aux_sym_191 w.W)))

end AuxNs3891

end aux_sym_9833.Field.AuxNs305.AuxNs6869
