module
public import Proofs.TensorLiouville.PlaquetteModelsMatrixLinearNs1124

@[expose] public section

open Finset

namespace PlacedTensorLiouville.PlaquetteModels
noncomputable section

abbrev WittSubspaceNs304 := ℕ →₀ ℤ
abbrev ConvexMeasureNs1494 := AddMonoidAlgebra ℤ WittSubspaceNs304

def mono (i : ℕ) (p : SignType × ℤ) : ConvexMeasureNs1494 := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def tensorLiouvilleDef_130 (e : WittSubspaceNs304) : ConvexMeasureNs1494 := AddMonoidAlgebra.single e 1

def witt_subspace_eq_lem_40 (e : WittSubspaceNs304) : ℤ := e.sum fun _ a => a
def mvpolyPolySuppDef (e : WittSubspaceNs304) : ℕ := e.sum fun _ a => a.natAbs

def norm_integral_eq_of_measurable_lem (D : ℕ) (w : ConvexMeasureNs1494) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((mvpolyPolySuppDef e : ℝ) / D)

def WittSubspaceNs1200 (lo hi : ℕ) (w : ConvexMeasureNs1494) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def coeffDef_46 (P : WittSubspaceNs304 → Prop) (w : ConvexMeasureNs1494) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-witt_subspace_eq_lem_40 e) else 0
def ev (w : ConvexMeasureNs1494) : ℚ := coeffDef_46 (fun _ => True) w

def IsSumLePred60 (H : ℕ → ℕ) (i : ℕ) (e : WittSubspaceNs304) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def abs_le_lem_984 (H : ℕ → ℕ) (i : ℕ) (w : ConvexMeasureNs1494) : ℚ := coeffDef_46 (IsSumLePred60 H i) w

def TensorLiouvilleNs68 (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def TensorLiouvilleNs192 (i : ℕ) (g' g : ConvexMeasureNs1494) : Prop :=
  ∀ P : WittSubspaceNs304 → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, coeffDef_46 P (L * g') = coeffDef_46 P (L * g)

def IsTensorLiouvilleExistsPred12 (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure TensorLiouvilleNs32 where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev tensorLiouvilleDef_140 := Option Bool

open Classical in
structure CoreArithmeticNs1322 (D i : ℕ) (p : TensorLiouvilleNs32) (I : Prop) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) : Prop where
  tensor_liouville_eq_lem : ∀ s, WittSubspaceNs1200 i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : IsTensorLiouvilleExistsPred12 (-p.b) (ev (g (some false)))
  div : IsTensorLiouvilleExistsPred12 p.ζ (ev (g (some true)))
  norm : ∀ s, norm_integral_eq_of_measurable_lem D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  matrix_linear_le_lem_2436 : 0 < D

def Frame.Flat (MatrixLinearNs718 : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ MatrixLinearNs718.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → MatrixLinearNs718.H j = h
lemma Frame.Flat.core_arithmetic_prop_lem_12 {MatrixLinearNs718 : Frame} {i i' h j j' : ℕ} (H : MatrixLinearNs718.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    MatrixLinearNs718.Flat j j' h := by
  obtain ⟨hi, hH, hw⟩ := H
  refine ⟨by omega, ?_, fun k hk hk' => hw k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | hlt
  · exact hH
  · exact (hw (j - 1) (by omega) (by omega)).le

def TensorLiouvilleNs32.MatrixLinearNs364 (p : TensorLiouvilleNs32) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def CoreArithmeticNs2044 {X Y : Type} (n : ℝ) (T : X → Y → ConvexMeasureNs1494) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → ConvexMeasureNs1494) (B : M → Y → ConvexMeasureNs1494), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end PlacedTensorLiouville.PlaquetteModels
