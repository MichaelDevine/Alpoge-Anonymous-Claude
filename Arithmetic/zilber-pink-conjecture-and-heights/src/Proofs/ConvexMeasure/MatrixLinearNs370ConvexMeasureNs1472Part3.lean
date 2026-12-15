module
public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part3
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part6

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n C₀ : ℕ)
def _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1472 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (V : towerBound → ℤ), ArtinGaloisNs1154 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) (s.lam ^ c) ∧ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
structure _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs2 {s : Sc} (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) {j : ℕ} (B : convexMeasureDef_764 s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) D
  lift : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (core_arithmetic_iff_lem_206 B.Y)
  off : ∃ I, ConvexMeasureConeNs26 I G ∧ val_iff_lem_8 (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)) B.val_fld_4726 ∉ I
structure _root_.Arithmetic2.ConvexMeasureBoxNs.MatrixLinearStateNs {s : Sc} (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) {j : ℕ} (B : convexMeasureDef_764 s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  prop_fld_452 : dist y (absDef_484 B.X y) ≤ s.convexMeasureDef_126 2
  shadow : ConvexMeasureNs2124 ε fun p => ∃ yo, PolynomialRingsNs1658 (𝒮 p).T j (ε * s.lam) yo ∧ ConvexMeasureExactNs (yo B.X) R ∧
    dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yo B.X)) ≤ ε * s.lam
def _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1152 {s : Sc} {j : ℕ} (B : convexMeasureDef_764 s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  ConvexMeasureNs2124 ς fun p : PolynomialRingsNs922 C₀ s.J => dist (B.g p.1 • (A.primeDef_126 p.1 y ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • A.primeDef_126 p.1 G))
    (A.primeDef_126 p.1 y ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • A.primeDef_126 p.1 G) ≤ e
variable (n C₀)
def _root_.Arithmetic2.ConvexMeasureBoxNs.CoreArithmeticNs6 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ 𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ ConvexMeasureNs2124 ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) fun p => ∃ yo, PolynomialRingsNs1658 (𝒮 p).T j ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam) yo ∧
    ConvexMeasureNs2114 (𝒮 p).T s j ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam) (s.matrix_linear_le_lem_4 n C₀ (ex n j)) yo ∧
    dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yo (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)) l))) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam
def _root_.Arithmetic2.ConvexMeasureBoxNs.CoreArithmeticNs128 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ 𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ ConvexMeasureNs2124 ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) fun p => ∃ yh, CoreArithmeticNs2922 (𝒮 p).T j ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam) yh ∧
    ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yh E)) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam
def _root_.Arithmetic2.ConvexMeasureBoxNs.WittSubspaceNs66 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ 𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam) y (fun p => (𝒮 p).T.q j) (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def _root_.Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 {s : Sc} (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (x : ∀ p : PolynomialRingsNs922 C₀ s.J, (towerBound → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, ConvexMeasureNs40 s.J z L → ∃ y, IsRat d y ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) D ∧ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ε ε y x L
def _root_.Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 (s : Sc) : ℝ := (1 + 3 / √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) * lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)
variable (n C₀)
def _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs136 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (z : ℝ), 10 * s.CoreArithmeticNs2686 n C₀ ≤ z →
  z ≤ C₁ * s.J → Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) z ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) ((Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * j * z + s.lam ^ c)
end PlacedTensorLiouville.MatrixLinearNs370
