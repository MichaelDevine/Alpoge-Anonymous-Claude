import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002Part2

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}

def MatrixZmodStruct6 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) a b,
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def MatrixZmodStruct12 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p))
    (t : ℝ≥0) a, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z w (t • a) = t • ξ Z w a

def MatrixSumZmodStruct (ξ : MatrixZmodStruct10 W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) a b, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
    tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Heights.matrixMatrixDef_4 σ n κ x y * b y

def IsMatrixZmodEqZeroPred2 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) (i : τ ↪ σ) a, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def ConvexMeasureNs1274 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) a,
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → PolynomialRingsNs74 (ξ Z w a)

def MatrixZmodStruct16 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) a
    (u : σ → WittSubspaceNs46 p), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def ConvexMeasureNs1456 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) a (α γ : σ) (i : ℕ) (χ : WittSubspaceNs46 p), α ≠ γ → MatrixLinearNs1134 (fun ω α => Z α ω) →
        IsFrame w →
    (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (m + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittSubspaceNs46 p) ^ i * χ) • w γ)) a = ξ Z w a

def MatrixSumZmodStruct6 (ξ : MatrixZmodStruct10 W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → towerBound → ZMod (p ^ n))
      (v : Matrix Unit A (WittSubspaceNs46 p)) (j : Fin n),
    MatrixLinearNs1134 (fun ω α => Z α ω) → MatrixLinearNs1134 (fun ω α => Z' α ω) → IsFrame v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω)

def matrixDef_822 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ)
    (t : MatrixLinearNs370.AlgClosureLoc6 p) :
    Matrix Unit (A ⊕ B) (WittSubspaceNs46 p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x =
      Sum.inl l then (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t else 0

def ConvexMeasureNs1152 (ξ : MatrixZmodStruct10 W n) {B : Type} [Fintype B] [DecidableEq B]
    (g : Matrix B B (WittSubspaceNs46 p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → towerBound → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)]
      [Finite I]
    (L : ∀ i, Matrix (τ i) B (WittSubspaceNs46 p)) (a : ∀ i, τ i × Fin n → ℝ≥0), MatrixLinearNs1134 (fun ω α => Z α ω) →
        (∀ i, IsFrame (L i)) →
    ∃ E : B → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hΦ : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (hΨ : ConvexMeasureNs826.ConvexMeasureNs748 Ψ),
        (∀ y, artin_galois_eq_lem_1890 hΦ (artin_galois_eq_lem_1890 hΨ y) = y) ∧ ∀ i,
            MatrixLinearExpansionNs (artin_galois_eq_lem_1890 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

def WittSubspaceNs1136 : Prop := IsPrimePrimeNePred fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  ConvexMeasureNs1152 ξ (1 : Matrix B B (WittSubspaceNs46 _)) ∧ ∀ g h : Matrix B B (WittSubspaceNs46 _), ConvexMeasureNs1152 ξ g → ConvexMeasureNs1152 ξ h →
      ConvexMeasureNs1152 ξ (g * h)

def WittSubspaceNs646 : Prop := IsPrimePrimeNePred fun {p} _ _ {_} {n} _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (WittSubspaceNs46 p)), (∀ a b, (p : WittSubspaceNs46 p) ^ n ∣ g a b - h a b) → ConvexMeasureNs1152 ξ g → ConvexMeasureNs1152 ξ h

def IsMatrixNePred : Prop := IsPrimePrimeNePred fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → ConvexMeasureNs1152 ξ (Matrix.transvection a b (c : WittSubspaceNs46 p))

def WittSubspaceNs204 : Prop := IsPrimePrimeNePred fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ), ConvexMeasureNs1152 ξ
      (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p))))

def MatrixLinearNs1096 : Prop := WittSubspaceNs544 → IsPrimePrimeNePred fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittSubspaceNs46 p)), g.det = 1 → ConvexMeasureNs1152 ξ g) →
      IsMatrixZmodExistsPred6 ξ

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

def IsWittSubspaceEqPred638 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun _ ξ _ => IsMatrixZmodExistsPred6 ξ → MatrixZmodStruct6 ξ ∧ MatrixZmodStruct12 ξ

def CoreArithmeticNs1820 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun _ ξ κ => IsMatrixZmodExistsPred6 ξ → MatrixSumZmodStruct ξ κ

def CoreArithmeticNs3982 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun _ ξ _ => IsMatrixZmodExistsPred6 ξ → IsMatrixZmodEqZeroPred2 ξ

def ConvexMeasureNs1516 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun _ ξ _ => IsMatrixZmodExistsPred6 ξ → ConvexMeasureNs1274 ξ

def WittSubspaceNs986 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ => IsMatrixZmodExistsPred6 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittSubspaceNs46 p)) (a : σ × Fin n → ℝ≥0),
      IsUnit M.det →
    (∀ E : σ → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)),
      MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z (M * w) a = ξ Z w a

def WittSubspaceNs888 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ => IsMatrixZmodExistsPred6 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a
      (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ),
    MatrixLinearNs1134 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : MatrixLinearNs370.AlgClosureLoc6 p)) a = ζ E a

def IsMatrixZmodDvdPred : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ => IsMatrixZmodExistsPred6 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (u : σ → WittSubspaceNs46 p),
    MatrixLinearNs1134 (fun ω α => E α ω) → (∀ α, (p : WittSubspaceNs46 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def WittSubspaceNs530 : Prop := CoreArithmeticNs2248 → WittSubspaceNs986 → WittSubspaceNs888 → IsMatrixZmodDvdPred →
  IsPrimePrimeNePred fun _ ξ _ => IsMatrixZmodExistsPred6 ξ → MatrixZmodStruct16 ξ

def WittSubspaceRuleNs4 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ => IsMatrixZmodExistsPred6 ξ →
    MatrixZmodStruct16 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : WittSubspaceNs46 p), α ≠ γ →
    MatrixLinearNs1134 (fun ω α => E α ω) → (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (m + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittSubspaceNs46 p)).updateRow α (Pi.single α (1 : WittSubspaceNs46 p) + ((p : WittSubspaceNs46 p) ^ i * χ) •
        (Pi.single γ (1 : WittSubspaceNs46 p) : σ → WittSubspaceNs46 p))) a = ζ E a

def MatrixLinearNs1256 : Prop := CoreArithmeticNs2248 → WittSubspaceNs986 → WittSubspaceRuleNs4 → IsPrimePrimeNePred fun _ ξ _ =>
    IsMatrixZmodExistsPred6 ξ → MatrixZmodStruct16 ξ →
  ConvexMeasureNs1456 ξ

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_prop_lem_110 (mul : WittSubspaceNs1136) (congr : WittSubspaceNs646) (absMeasurableDef : IsMatrixNePred)
    (sc : WittSubspaceNs204)
    (fin : MatrixLinearNs1096) : IsWittSubspaceEqPred1508 := by
  intro IsCombinatoricsGraphIffPred16 frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (IsCombinatoricsGraphIffPred16 p n B (fun g => ConvexMeasureNs1152 ξ g) (fun a b c hab => absMeasurableDef p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem core_arithmetic_prop_lem_858 (h_step_hyp_7424 : IsWittSubspaceEqPred638) (gram : CoreArithmeticNs1820) (sub : CoreArithmeticNs3982) (normal : ConvexMeasureNs1516)
    (h_step_hyp_41156 : WittSubspaceNs986)
    (witt_teichmuller_prop_lem_4 : WittSubspaceNs888) (one : IsMatrixZmodDvdPred) (unit : WittSubspaceNs530) (h_step_hyp_38226 : WittSubspaceRuleNs4)
    (wittSubspaceDef_454 : MatrixLinearNs1256) :
    IsWittSubspaceEqPred832 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : MatrixZmodStruct16 ξ := unit lim h_step_hyp_41156 witt_teichmuller_prop_lem_4 one p W n ζ ξ κ hn hp ex rule tr
  have as : MatrixZmodStruct6 ξ ∧ MatrixZmodStruct12 ξ := h_step_hyp_7424 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.zmod_eq_lem_226, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    wittSubspaceDef_454 lim h_step_hyp_41156 h_step_hyp_38226 p W n ζ ξ κ hn hp ex rule tr u⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceNs1136

variable {p : ℕ} [Fact p.Prime] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}

theorem witt_subspace_prop_of_matrix_det_lem_4 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittSubspaceNs46 p)}
    {g : Matrix B B (WittSubspaceNs46 p)}
    (hL : IsFrame L) (hg : IsUnit g.det) : IsFrame (L * g) := by
  set r : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold IsFrame
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem witt_subspace_eq_lem_2816 (x : W.M.F) : artin_galois_eq_lem_1890 (ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 W.M) x = x := FilteredRingGrading.ext (funext fun _ => rfl)

theorem matrix_linear_eq_lem_544 {φ ψ : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) (hψ : ConvexMeasureNs826.ConvexMeasureNs748 ψ)
    (x : W.M.F) :
    artin_galois_eq_lem_1890 (hφ.comp hψ) x = artin_galois_eq_lem_1890 hψ (artin_galois_eq_lem_1890 hφ x) := FilteredRingGrading.ext (funext fun _ => rfl)

theorem witt_subspace_eq_lem_3474 (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : MatrixLinearExpansionNs x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem convex_measure_eq_lem_3854 {x y z : W.M.F} {c c' : ℝ} (h : MatrixLinearExpansionNs x y c) (h' : MatrixLinearExpansionNs y z c') :
    MatrixLinearExpansionNs x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem convex_measure_eq_lem_1628 (ξ : MatrixZmodStruct10 W n) {B : Type} [Fintype B] [DecidableEq B] :
    ConvexMeasureNs1152 ξ (1 : Matrix B B (WittSubspaceNs46 p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a IsConvexMeasureExistsPred82 _ => ⟨Z, IsConvexMeasureExistsPred82, fun ε hε => ?_⟩⟩
  refine ⟨CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _, CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _, ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 W.M, ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 W.M,
      fun y => by rw [witt_subspace_eq_lem_2816, witt_subspace_eq_lem_2816],
    fun i => ?_⟩
  rw [witt_subspace_eq_lem_2816, Matrix.mul_one]
  exact witt_subspace_eq_lem_3474 _ hε.le

theorem polynomial_rings_prop_lem_1096 (ξ : MatrixZmodStruct10 W n) {B : Type} [Fintype B] [DecidableEq B]
    {g h : Matrix B B (WittSubspaceNs46 p)}
    (hg : ConvexMeasureNs1152 ξ g) (hh : ConvexMeasureNs1152 ξ h) : ConvexMeasureNs1152 ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a IsConvexMeasureExistsPred82 hL => ?_⟩
  obtain ⟨h_mvpoly_poly_hyp_118, h_ideal_hyp_78, combinatorics_graph_mem_lem_360⟩ := hh.2 Z (fun i => L i * g) a IsConvexMeasureExistsPred82 (fun i => witt_subspace_prop_of_matrix_det_lem_4 (hL i) hg.1)
  obtain ⟨IsPolynomialRingsExistsPred178, h_le_hyp_1616, matrix_linear_eq_lem_8260⟩ := hg.2 h_mvpoly_poly_hyp_118 L a h_ideal_hyp_78 hL
  refine ⟨IsPolynomialRingsExistsPred178, h_le_hyp_1616, fun ε hε => ?_⟩
  obtain ⟨h_step_hyp_1620, h_step_hyp_47646, h_step_hyp_21084, h_step_hyp_6800, h_step_hyp_33504, h_step_hyp_48484⟩ := combinatorics_graph_mem_lem_360 (ε / 2) (half_pos hε)
  obtain ⟨h_step_hyp_9406, h_step_hyp_24138, h_step_hyp_30718, h_step_hyp_50150, h_step_hyp_20294, h_step_hyp_41576⟩ := matrix_linear_eq_lem_8260 (ε / 2) (half_pos hε)
  refine ⟨h_step_hyp_1620.comp h_step_hyp_9406, h_step_hyp_24138.comp h_step_hyp_47646, h_step_hyp_30718.comp h_step_hyp_21084, h_step_hyp_6800.comp h_step_hyp_50150, fun y => ?_, fun i => ?_⟩
  · rw [matrix_linear_eq_lem_544 h_step_hyp_6800 h_step_hyp_50150, matrix_linear_eq_lem_544 h_step_hyp_30718 h_step_hyp_21084, h_step_hyp_20294, h_step_hyp_33504]
  · have step := convex_measure_eq_lem_3854 ((MatrixLinearNs1650.convex_measure_iff_lem_46 h_step_hyp_21084).2 (h_step_hyp_41576 i)) (h_step_hyp_48484 i)
    rw [add_halves, ← matrix_linear_eq_lem_544 h_step_hyp_30718 h_step_hyp_21084, Matrix.mul_assoc] at step
    exact step

end WittSubspaceNs1136

theorem witt_subspace_eq_lem_3064 : WittSubspaceNs1136 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨WittSubspaceNs1136.convex_measure_eq_lem_1628 ξ, fun _ _ hg hh => WittSubspaceNs1136.polynomial_rings_prop_lem_1096 ξ hg hh⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceNs646

variable {p : ℕ} [Fact p.Prime]

theorem witt_eq_lem_150 {n : ℕ} (hn : 0 < n) {x y : WittSubspaceNs46 p}
    (hxy : (p : WittSubspaceNs46 p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : WittSubspaceNs46 p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem witt_eq_of_matrix_lem_8 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (WittSubspaceNs46 p)}
    (hgh : ∀ a b, (p : WittSubspaceNs46 p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => witt_eq_lem_150 hn (hgh a b)

theorem witt_det_eq_of_matrix_lem {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittSubspaceNs46 p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem witt_subspace_prop_of_matrix_det_lem_4 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittSubspaceNs46 p)}
    {g : Matrix B B (WittSubspaceNs46 p)}
    (hL : IsFrame L) (hg : IsUnit g.det) : IsFrame (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← witt_det_eq_of_matrix_lem]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g',
        Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold IsFrame
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem witt_subspace_dvd_of_matrix_lem {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (WittSubspaceNs46 p))
    {g h : Matrix B B (WittSubspaceNs46 p)}
    (hgh : ∀ a b, (p : WittSubspaceNs46 p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : WittSubspaceNs46 p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end WittSubspaceNs646

open WittSubspaceNs646 in
theorem witt_subspace_eq_lem_926 : WittSubspaceNs646 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨diff_det_eq_of_matrix_lem_6, matrix_linear_mem_of_ideal_lem_42⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a IsConvexMeasureExistsPred82 hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, witt_det_eq_of_matrix_lem, ← witt_eq_of_matrix_lem_8 hn hgh,
        ← witt_det_eq_of_matrix_lem]
    exact (diff_det_eq_of_matrix_lem_6.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, h_step_hyp_47996⟩ := matrix_linear_mem_of_ideal_lem_42 Z L a IsConvexMeasureExistsPred82 hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h_mem_hyp_2430⟩ := h_step_hyp_47996 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_det_lem_4 (hL i) diff_det_eq_of_matrix_lem_6)
        (witt_subspace_dvd_of_matrix_lem (L i) hgh)
    have hi : MatrixLinearExpansionNs (artin_galois_eq_lem_1890 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := h_mem_hyp_2430 i
    rw [hc] at hi
    exact hi

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 Arithmetic2.AllDegreesForm

private theorem matrix_eq_lem_2752 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

private def matrixLinearDef_1044 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B}
    (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem matrix_det_sum_eq_lem_12 : IsMatrixNePred := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x IsConvexMeasureExistsPred82 hL
  have hE : MatrixLinearNs1134 (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
      Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
        Z β ω) =
        fun ω => matrixLinearDef_1044 hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← matrix_eq_lem_2752]
      rfl
    rw [key]
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 IsConvexMeasureExistsPred82 _
  have coreArithmeticDef_2274 : ∀ y, MatrixLinearNs1650.artin_galois_eq_lem_1890 (ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _, CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _, ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 _, ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 _,
    fun y => by rw [coreArithmeticDef_2274, coreArithmeticDef_2274], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) IsConvexMeasureExistsPred82 hE (hL i)
  rw [matrix_eq_lem_2752] at hp
  rw [coreArithmeticDef_2274]
  convert MatrixLinearNs1650.MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (ξ Z (L i * Matrix.transvection a b (c : WittSubspaceNs46 p)) (x i)) hε.le using 2

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end
