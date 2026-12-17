module
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Ideal.IdealRingHomEnnreal
public import Proofs.Matrix.MatrixDetIdealLe3
public import Proofs.Measure.MeasureGaloisNumberFieldLe317
public import Proofs.Measure.MeasureGaloisNumberFieldLe309
public import Proofs.Measure.MeasureGaloisNumberFieldLe338
public import Proofs.Measure.MeasureGaloisNumberFieldEq145
public import Proofs.Measure.MeasureGaloisNumberFieldLe319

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


structure aux_sym_2505 (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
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

namespace aux_sym_2505

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

abbrev Y : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 (.inr ())) := D.aux_sym_7877.U (.inr ())

def auxDef_261 : AuxNs4528 (primeDef_6 p.1.P) (w.A.res p.1.P).M := (w.res p).aux_decl_713 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal

def aux_sym_283 (v : C) : OnePoint (aux_sym_7243 p.1.P) := ((p.1.ι (D.aux_sym_7877.τ • D.ul v) : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P))

def aux_sym_3073 (v : C) : aux_sym_1797 → aux_sym_8728 w.D N := w.auxDef_6287 1 D.aux_sym_7877.X fun o => D.ul v * w.algHomDef_175 1 D.Y o

def aux_sym_1612 : ℝ := ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (some (.inr ()), τ'))

def sumDef_92 : ℝ := ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (none, τ'))

def aux_sym_1718 : ℝ := D.sumDef_92 + ∑ γ : σ₀, ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (some (.inl γ), τ'))

def o (h_step_52147 : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def aux_sym_2174 (h_step_52147 : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

def auxDef_5956 : AuxNs1601.AuxStruct29 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p := { D with }

variable {D}

abbrev aux_sym_7528 {Γ : Type} (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p) (Z : aux_sym_1797 → Γ) : (w.A.res p.1.P).M.F :=
  aux_sym_9505 (w.A.res p.1.P) Z

variable (D)

theorem aux_sym_4288 : D.auxDef_261.AuxNs1207 :=
  (w.res p).of_nnreal_lem_184 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal

theorem le_of_nnreal_lem_193 (t : ℝ≥0) (aux_sym_799 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.aux_sym_1612 - D.o ≤ AuxNs4528.aux_sym_281 OnePoint.infty (t • D.aux_sym_7528 D.Y) D.auxDef_261 - D.auxDef_261.aux_sym_92 :=
  D.auxDef_5956.le_of_nnreal_lem_193 t aux_sym_799 ht ht'

theorem le_of_nnreal_lem_50 (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.aux_sym_1718 - D.o ≤ AuxNs4528.aux_sym_281 (D.aux_sym_283 v) (t • D.aux_sym_7528 fun o => (D.aux_sym_3073 v o, D.aux_sym_7877.T₀ o)) D.auxDef_261 :=
  D.auxDef_5956.le_of_nnreal_lem_50 v t ht

theorem aux_lem_6402 (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.sumDef_92 - D.o ≤ AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (t • D.aux_sym_7528 D.aux_sym_7877.X) D.auxDef_261 :=
  D.auxDef_5956.aux_lem_6402 t ht

theorem le_of_nnreal_lem_99 (t : ℝ≥0) (aux_sym_799 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (t • D.aux_sym_7528 D.aux_sym_7877.X) D.auxDef_261 - D.auxDef_261.aux_sym_92 :=
  D.auxDef_5956.le_of_nnreal_lem_99 t aux_sym_799 ht ht'

theorem dist_le_of_number_field_log_lem (u : 𝓞 L) (hu : ∀ v', D.aux_sym_7877.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.aux_sym_7877.τ • u) = p.1.ι (D.aux_sym_7877.τ • D.ul v)) (V₀ : aux_sym_1797 → 𝓞 L) (h_step_47763 : Loc V₀)
    (hpr : aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o + u * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x) :
    dist (D.auxDef_261.aux_sym_347 (D.aux_sym_283 v)) (w.auxDef_6224 p x) ≤ D.aux_sym_2174 :=
  D.auxDef_5956.dist_le_of_number_field_log_lem u hu hh v huv V₀ h_step_47763 hpr x hx

theorem le_of_number_field_log_lem_3 (u : 𝓞 L) (hu : ∀ v', D.aux_sym_7877.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.aux_sym_7877.τ • u) = p.1.ι (D.aux_sym_7877.τ • D.ul v)) (V₀ : aux_sym_1797 → 𝓞 L) (h_step_47763 : Loc V₀)
    (hpr : aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o + u * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.aux_sym_7877.aux_sym_998) :
    t * aux_sym_2804 (w.auxDef_6224 p x) ^ 2 - t * (aux_sym_2804 (w.auxDef_6224 p x) + 1) * sc.T ^ (-8 : ℤ) ≤ AuxNs4528.aux_sym_281 (D.aux_sym_283 v) (t • w.auxDef_6224 p x) D.auxDef_261 :=
  D.auxDef_5956.le_of_number_field_log_lem_3 u hu hh v huv V₀ h_step_47763 hpr x hx t ht

theorem aux_le_lem_6281 (B : aux_sym_788) (hB : B.Is fun o => (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o, D.Y o)) :
    -(D.aux_sym_1718 + D.aux_sym_1612) - D.o / (g.β * sc.T ^ 2) ≤
      aux_sym_6129 D.auxDef_261 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) (w.auxDef_6224 p (B.aux_sym_191 w.W))) :=
  D.auxDef_5956.aux_le_lem_6281 B hB

theorem aux_sym_4155 : D.auxDef_261.aux_sym_92 ≤ (D.cur.k * D.aux_sym_7877.D₁ + D.cur.err) / (D.cur.k * D.aux_sym_7877.aux_sym_998) := by
  have hA : 0 ≤ D.aux_sym_7877.aux_sym_998 := le_trans g.fld_2271.le D.aux_sym_7877.fld_529
  have h1 := (w.res p).le_of_nnreal_lem_83 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.aux_sym_4155 (by positivity))

theorem le_of_number_field_log_lem_2 (u : 𝓞 L) (hu : ∀ v', D.aux_sym_7877.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : aux_sym_1797 → 𝓞 L) (h_step_47763 : Loc V₀)
    (hpr : aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o + u * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x) :
    aux_sym_2804 D.auxDef_261 ^ 2 ≤ aux_sym_2804 (w.auxDef_6224 p x) ^ 2 + (aux_sym_2804 (w.auxDef_6224 p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.auxDef_5956.le_of_number_field_log_lem_2 u hu hh V₀ h_step_47763 hpr x hx

theorem aux_le_lem_236 (x : w.W.M.F)
    (hx : w.AuxNs6522 sc (D.aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.aux_sym_7877.τ) (some (.inr ()), D.aux_sym_7877.τ)) D.aux_sym_7877.V x) :
    aux_sym_2804 D.auxDef_261 ^ 2 ≤ aux_sym_2804 (w.auxDef_6224 p x) ^ 2 + (aux_sym_2804 (w.auxDef_6224 p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.auxDef_5956.aux_le_lem_236 x hx

end aux_sym_2505

end aux_sym_9833.Field.AuxNs305.AuxNs6869
