module
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Ideal.IdealRingHomEnnreal

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


structure AuxStruct29 (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] (N : ℕ) [NeZero N]
    (aux_sym_4014 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (C : Type) [Fintype C] [DecidableEq C] (p : aux_sym_360 L) where
  aux_sym_7877 : AuxNs4655 w sc g c σ₀ Unit h_step_41925 h_step_39495 N aux_sym_4014
  aux_sym_7415 : w.AuxNs3444 c sc g
  fld_1772 : 1000 ≤ c
  F : Finset (𝓞 L)
  cur : NumberFieldDistExpStruct aux_sym_7877 F
  lo : ℝ
  hi : ℝ
  aux_sym_4805 : g.β ≤ lo
  lo_le : lo ≤ hi
  aux_sym_6003 : hi ≤ g.β * sc.T ^ 2
  aux_sym_3054 : aux_sym_7877.AuxNs6111 lo hi
  ratio : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T)
  c₀ : C
  ul : C → 𝓞 L
  fld_1501 : ul c₀ = 0
  card_eq : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C
  card_le : (Fintype.card C : ℝ) ≤ sc.T
  inj : Function.Injective fun v => p.1.ι (aux_sym_7877.τ • ul v)
  off : ∀ v v', aux_sym_7877.τ • ul v ≠ (cur.cN v' : 𝓞 L)
  aux_sym_7599 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62
  ord : ∀ v q, (w.res p).aux_sym_83 cur.D.aux_sym_228 ((p.1.ι (aux_sym_7877.τ • ul v) : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace AuxStruct29

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (D : AuxStruct29 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

abbrev Y : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 (.inr ())) := D.aux_sym_7877.U (.inr ())

def auxDef_261 : AuxNs4528 (primeDef_6 p.1.P) (w.A.res p.1.P).M := (w.res p).aux_decl_713 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal

def aux_sym_283 (v : C) : OnePoint (aux_sym_7243 p.1.P) := ((p.1.ι (D.aux_sym_7877.τ • D.ul v) : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P))

def aux_sym_3073 (v : C) : aux_sym_1797 → aux_sym_8728 w.D N := w.auxDef_6287 1 D.aux_sym_7877.X fun o => D.ul v * w.algHomDef_175 1 D.Y o

def aux_sym_1612 : ℝ := ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (some (.inr ()), τ'))

def sumDef_92 : ℝ := ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (none, τ'))

def aux_sym_1718 : ℝ := D.sumDef_92 + ∑ γ : σ₀, ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (some (.inl γ), τ'))

def o (h_step_52147 : AuxStruct29 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def aux_sym_2174 (h_step_52147 : AuxStruct29 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev aux_sym_7528 {Γ : Type} (D : AuxStruct29 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p) (Z : aux_sym_1797 → Γ) : (w.A.res p.1.P).M.F :=
  aux_sym_9505 (w.A.res p.1.P) Z

end AuxStruct29

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601
