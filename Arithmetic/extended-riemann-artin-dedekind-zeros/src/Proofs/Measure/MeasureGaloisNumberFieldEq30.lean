module

public import Proofs.Measure.MeasureGaloisNumberField105
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurableMeasureZmod34

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def AuxStruct286.depth (sc : AuxStruct286) (m : ℕ) : AuxStruct286 where
  ω := sc.ω
  n := max 1 (min m sc.n)
  T := sc.T
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := le_max_left _ _
  log_fld_46 := by
    rcases le_or_gt 0 (Real.log sc.Y) with h | h
    · calc ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ (sc.n : ℝ) * Real.log sc.Y := by
            apply mul_le_mul_of_nonneg_right _ h
            exact_mod_cast max_le sc.aux_sym_1418 (min_le_right _ _)
        _ ≤ sc.T := sc.log_fld_46
    · have h0 : ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le
      linarith [sc.aux_sym_5686]
  aux_sym_5686 := sc.aux_sym_5686
  aux_sym_10381 := sc.aux_sym_10381
  aux_sym_1729 := sc.aux_sym_1729
  aux_sym_2272 := sc.aux_sym_2272
  aux_sym_3445 := sc.aux_sym_3445
  fld_2523 := sc.fld_2523
  fld_1990 := sc.fld_1990

theorem AuxStruct286.aux_eq_lem_8452 {sc : AuxStruct286} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ sc.n) : (AuxStruct286.depth sc m).n = m := by
  show max 1 (min m sc.n) = m
  rw [min_eq_left h2, max_eq_right h1]

theorem AuxStruct286.aux_eq_lem_9253 (sc : AuxStruct286) (m : ℕ) :
    (AuxStruct286.depth sc m).ω = sc.ω ∧ (AuxStruct286.depth sc m).T = sc.T ∧ (AuxStruct286.depth sc m).e = sc.e ∧
      (AuxStruct286.depth sc m).τ = sc.τ ∧ (AuxStruct286.depth sc m).G = sc.G ∧ (AuxStruct286.depth sc m).lo = sc.lo ∧
      (AuxStruct286.depth sc m).Y = sc.Y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev aux_sym_4209 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0

def aux_sym_4209.aux_sym_7508 (g : aux_sym_6503) (m : ℕ) (a : aux_sym_4209 L) : Prop :=
  ∀ τ, AuxNs5949 m (a τ) ∧ g.AuxNs4445 (a τ) ∧ ∀ k μ, a τ k μ ≤ 1

def aux_sym_10827 (m : ℕ) (a a' : aux_sym_4209 L) : ℝ := ∑ τ, integralNnrealFinsetDef m (a τ) (a' τ)

def sumDef_210 (m : ℕ) (a : aux_sym_4209 L) : ℝ := ∑ τ, integralNnrealFinsetDef_3 m (a τ)

def auxDef_1180 (m : ℕ) (a a' : aux_sym_4209 L) : ℝ := aux_sym_10827 m a a + aux_sym_10827 m a' a' - 2 * aux_sym_10827 m a a'

def AuxNs5212 (w : AuxNs305.AuxNs1686 L) (sc : AuxStruct286) (c : ℕ) (B : ℝ) (m : ℕ) (a : aux_sym_4209 L) : Prop :=
  1 ≤ m ∧ m ≤ sc.n ∧ ∃ g : aux_sym_6503, w.AuxNs3444 c sc g ∧ g.β * sc.T ≤ B ∧ aux_sym_4209.aux_sym_7508 g m a

def aux_sym_7570 (w : AuxNs305.AuxNs1686 L) (sc : AuxStruct286) (m q : ℕ) : Prop :=
  sc.Y ^ m * sc.lo ≤ q ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

structure AuxNs205 (w : AuxNs305.AuxNs1686 L) (sc : AuxStruct286) (c : ℕ) (B : ℝ) where
  aux_sym_3555 : aux_sym_4209 L → (q : ℕ) → [NeZero q] → (aux_sym_1797 → aux_sym_8728 w.D q) → w.W.M.F
  eqv : ∀ {m q : ℕ} [NeZero q] {a : aux_sym_4209 L}, AuxNs5212 w sc c B m a → aux_sym_7570 w sc m q → Eqv (aux_sym_3555 a q)
  aux_sym_3123 : ∀ {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (X : aux_sym_1797 → aux_sym_8728 w.D q), AuxNs5212 w sc c B m a → aux_sym_7570 w sc m q →
    AuxNs2909 X → AuxNs3846 (aux_sym_3555 a q X)
  fix : ∀ {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (X : aux_sym_1797 → aux_sym_8728 w.D q), AuxNs5212 w sc c B m a → aux_sym_7570 w sc m q →
    AuxNs2909 X → aux_sym_34 X (aux_sym_3555 a q X)
  approx : ∀ {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (X : aux_sym_1797 → aux_sym_8728 w.D q), AuxNs5212 w sc c B m a → aux_sym_7570 w sc m q →
    AuxNs2909 X → w.aux_sym_49 (aux_sym_3555 a q X) sc.G sc.G (sc.e / sc.T ^ 2)
  zero : ∀ (q : ℕ) [NeZero q] (X : aux_sym_1797 → aux_sym_8728 w.D q), aux_sym_3555 0 q X = 0
  fld_2934 : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i)) (κ : ν → ℝ≥0), (Fintype.card ν : ℝ) ≤ sc.T →
    (∀ i, AuxNs5212 w sc c B m (a i)) → (∀ i, aux_sym_7570 w sc m (q i)) → (∀ i, AuxNs2909 (X i)) → (∀ i, κ i ≤ 1) →
    w.AuxNs6522 (AuxStruct286.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.algHomDef_175 1 (X i))
      (aux_sym_4518 Finset.univ fun i => κ i • aux_sym_3555 (a i) (q i) (X i))

end aux_sym_10207
