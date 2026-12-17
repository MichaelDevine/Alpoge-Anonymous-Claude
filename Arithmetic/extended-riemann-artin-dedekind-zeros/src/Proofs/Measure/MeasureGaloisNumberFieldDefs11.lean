module

public import Proofs.Measure.MeasureGaloisNumberField227
public import Proofs.Measure.MeasureIntegralGalois8
public import Proofs.Measure.MeasureIntegrableIntegralEq68
public import Proofs.Measure.MeasureIntegrableMatrixDefs2
public import Proofs.Measure.MeasureFilterEnnrealEq11

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure FinsetStruct (h : Ext L) where
  φ : h.W.M.F → h.W.M.F
  spec : ∀ I : Finset aux_sym_247, ∃ g : aux_sym_4202 aux_sym_247, ∀ y : h.W.M.F, AuxNs6681 I y → φ y = g • y

structure AuxNs2966 (h : AuxStruct6 L) (c : FinsetStruct h.toExt) (p : aux_sym_360 L) where
  aux_sym_7739 : AuxNs281 L (𝓞 L) h.W.M p.1.P p.1.aux_decl_50
  R : aux_sym_3844.{0} (aux_sym_7243 p.1.P)
  res : aux_sym_5890 aux_sym_7739 p.1.ι R
  aux_sym_2198 : aux_sym_7739.T.AuxStruct247 (aux_sym_4202 aux_sym_247)
  aux_sym_8677 : ∀ (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    aux_sym_2198.app g (aux_sym_7739.aux_sym_2528 S) = aux_sym_7739.aux_sym_2528 ((h.W.act.hom g).app κ S)
  aux_sym_10596 : ∀ (g : aux_sym_4202 aux_sym_247) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ aux_sym_7739.T.C κ, aux_sym_2198.app g (aux_sym_7739.aux_decl_385 t S) = aux_sym_7739.aux_decl_385 t (aux_sym_2198.app g S)
  aux_sym_4719 : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) R
  aux_sym_510 : ∀ (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    res.red ((h.W.act.hom g).app κ S) = (aux_sym_4719.hom g).app κ (res.red S)
  line : ∀ x x' : aux_sym_1917 aux_sym_247, x.AuxNs392 → x'.AuxNs392 → aux_sym_6440.aux_sym_9799 (h.W.F x) (h.W.F x') →
    ∀ n : aux_sym_7739.aux_sym_195.T.toAuxStruct262.X, aux_sym_7739.aux_sym_195.aux_sym_10069 n = 0 →
      aux_sym_7739.aux_sym_195.b (h.W.F x) n + aux_sym_7739.aux_sym_195.b (h.W.F x') n ≤ 0
  len : ℝ
  aux_sym_596 : 0 ≤ len
  off : h.W.M.F → ℝ
  aux_sym_10282 : ∀ (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F), off (g • y) = off y
  aux_sym_7543 : ∀ y y' : h.W.M.F, y.aux_sym_181 = 0 → y'.aux_sym_181 = 0 → |off y - off y'| ≤ dist y y' * len
  aux_sym_1396 : off 0 = 0
  aux_sym_9573 : ∀ y : h.W.M.F, y.aux_sym_181 = 0 → -(aux_sym_2804 (aux_sym_10645 y) * len) ≤ off y
  aux_sym_6076 : ∀ y : h.W.M.F, off y = off y.aux_sym_2728
  link : ∀ n' : aux_sym_7739.aux_sym_195.T.toAuxStruct262.X, aux_sym_7739.aux_sym_195.aux_sym_10069 n' = 0 →
    ∃ n : (h.aux_sym_195 p).T.toAuxStruct262.X, (h.aux_sym_195 p).aux_sym_10069 n = 0 ∧
      ∀ y : h.W.M.F, (h.aux_sym_195 p).b (c.φ y) n = off y + aux_sym_7739.aux_sym_195.b y n'

namespace AuxNs2966
variable {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L} (S : AuxNs2966 h c p)

abbrev aux_sym_195 : aux_sym_9762 (h.W.M.Sub Unit) := S.aux_sym_7739.aux_sym_195

abbrev X : Type := S.aux_sym_7739.T.X

abbrev aux_sym_10069 (n : S.X) : ℝ := S.aux_sym_195.aux_sym_10069 n

abbrev b (y : h.W.M.F) (n : S.X) : ℝ := S.aux_sym_195.b y n

abbrev aux_sym_344 (y : h.W.M.F) : S.X := S.aux_sym_195.aux_sym_344 y

abbrev aux_sym_27 (y : h.W.M.F) : S.R.F := S.res.auxDef_6224 y

abbrev aux_sym_7528 {Γ : Type} (Z : aux_sym_1797 → Γ) : S.R.F := S.aux_sym_27 (aux_sym_9505 h.W Z)

instance h_step_42396 : MulAction (aux_sym_4202 aux_sym_247) S.R.F := S.aux_sym_4719.auxDef_183

instance h_step_44858 : IsIsometricSMul (aux_sym_4202 aux_sym_247) S.R.F :=
  ⟨fun g => aux_sym_3844.aux_lem_16599 (S.aux_sym_4719.hom g) (S.aux_sym_4719.aux_sym_6360 g Unit)⟩

instance h_step_26145 : SMulCommClass (aux_sym_4202 aux_sym_247) ℝ≥0 S.R.F :=
  ⟨fun g t x => aux_sym_3844.aux_sym_10195 (S.aux_sym_4719.hom g) (S.aux_sym_4719.aux_sym_6360 g Unit) t x⟩

instance h_step_34753 : MulAction (aux_sym_4202 aux_sym_247) S.X := S.aux_sym_2198.auxDef_183

end AuxNs2966

def AuxNs2807 (h : Ext L) (A B : Set h.W.M.F) : Prop :=
  ∃ (g : aux_sym_4202 aux_sym_247) (I I' : Finset aux_sym_247), Disjoint I I' ∧ (∀ y ∈ A, AuxNs6681 I (g • y)) ∧
    ∀ z ∈ B, AuxNs6681 I' (g • z)

def aux_sym_7723 (h : Ext L) (ρ o : ℝ) (z : h.W.M.F) : Prop := ∃ z' : h.W.M.F, aux_sym_740 z' ρ ∧ dist z z' ≤ o

def aux_sym_270 (h : Ext L) (ρ : ℝ) (z : h.W.M.F) : Prop := z.aux_sym_181 = 0 ∧ aux_sym_2804 z ≤ ρ

structure Indep {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L} (S : AuxNs2966 h c p) (𝒢 : Set (h.W.M.F × h.W.M.F))
    (A : ℝ≥0) (ρ γ : ℝ) : Prop where
  size : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → aux_sym_270 h.toExt ρ y ∧ aux_sym_270 h.toExt ρ u
  sup : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, aux_sym_270 h.toExt ρ z → AuxNs2807 h.toExt {y} {z} →
    ∀ m : S.X, S.aux_sym_10069 m = 0 → dist m AuxNs423.o ≤ A * ρ → S.b y m + S.b z m - A * γ ≤ S.b (y ⊞₂ z) m
  aux_sym_8686 : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, aux_sym_270 h.toExt ρ z → AuxNs2807 h.toExt {y} {z} →
    ∀ o : ℝ, 0 ≤ o → aux_sym_7723 h.toExt ρ o z → aux_sym_6129 (S.aux_sym_27 y) (S.aux_sym_27 z) ≤ γ + ρ * o
  aux_sym_4038 : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, aux_sym_270 h.toExt ρ z → aux_sym_270 h.toExt ρ w →
    AuxNs2807 h.toExt {y, u} {z, w} → |S.b y (S.aux_sym_344 (A • (u ⊞₂ w))) - S.b y (S.aux_sym_344 (A • u))| ≤ A * γ
  drop : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, aux_sym_270 h.toExt ρ z → aux_sym_270 h.toExt ρ w →
    AuxNs2807 h.toExt {u} {z, w} → |S.b z (S.aux_sym_344 (A • (u ⊞₂ w))) - S.b z (S.aux_sym_344 (A • w))| ≤ A * γ
  sub : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, aux_sym_270 h.toExt ρ z → aux_sym_270 h.toExt ρ w →
    AuxNs2807 h.toExt {y, u} {z, w} →
      S.b (y ⊞₂ z) (S.aux_sym_344 (A • (u ⊞₂ w))) ≤ S.b y (S.aux_sym_344 (A • u)) + S.b z (S.aux_sym_344 (A • (u ⊞₂ w))) + A * γ
  strip : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, aux_sym_270 h.toExt ρ z → aux_sym_270 h.toExt ρ w →
    AuxNs2807 h.toExt {y} {z, w} → ∀ o : ℝ, 0 ≤ o → aux_sym_7723 h.toExt ρ o w →
      aux_sym_6129 (S.aux_sym_27 (y ⊞₂ z)) (S.aux_sym_27 w) ≤ aux_sym_6129 (S.aux_sym_27 z) (S.aux_sym_27 w) + γ + 3 * ρ * o

def aux_decl_482 (h : Ext L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (o : ℝ) : Set (h.W.M.F × h.W.M.F) :=
  {q | q.1.aux_sym_181 = 0 ∧ q.2.aux_sym_181 = 0 ∧ ∃ (i : ι) (g : aux_sym_4202 aux_sym_247), dist q.1 (g • (ℓ i).1) ≤ o ∧ dist q.2 (g • (ℓ i).2) ≤ o}

def galoisNumberFieldExpDef (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : AuxStruct6 L) (aux_sym_9065 : ℝ) (m0 : ℕ), AuxNs263 h aux_sym_9065 m0 → ∃ cp : FinsetStruct h.toExt,
    ∀ (p : aux_sym_360 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, aux_sym_2804 (aux_sym_10645 (ℓ i).1) ≤ o ∧ aux_sym_2804 (aux_sym_10645 (ℓ i).2) ≤ o) →
      (∀ i, aux_sym_2804 (ℓ i).1 ≤ ρ / 2 ∧ aux_sym_2804 (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → aux_sym_9065 ≤ Real.exp E →
      ∃ S : AuxNs2966 h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (aux_decl_482 h.toExt ℓ o) A ρ (c * aux_sym_9065 * ρ ^ 2 * o)

structure AuxNs880 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) where
  supp : Finset (aux_sym_360 L)
  n : ∀ p : aux_sym_360 L, (S p).X
  aux_sym_10069 : ∀ p : aux_sym_360 L, (S p).aux_sym_10069 (n p) = 0

namespace AuxNs880
variable {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {S : ∀ p : aux_sym_360 L, AuxNs2966 h c p}

def aux_sym_9779 (ν : AuxNs880 S) (y : h.W.M.F) : ℝ :=
  h.aux_decl_136 y - ∑ p ∈ ν.supp, h.logCardDef_9 p * ((S p).off y + (S p).b y (ν.n p))

end AuxNs880

def aux_sym_4240 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) (y : h.W.M.F) : ℝ :=
  h.aux_decl_136 y - ∑ p ∈ s, h.logCardDef_9 p * (S p).off y

def aux_sym_153 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) : ℝ :=
  ∑ p ∈ s, h.logCardDef_9 p * (S p).len

end aux_sym_10207
