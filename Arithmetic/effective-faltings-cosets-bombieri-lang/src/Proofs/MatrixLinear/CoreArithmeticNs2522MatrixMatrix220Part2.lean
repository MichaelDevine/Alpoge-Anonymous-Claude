import Proofs.ArtinGalois.AbelianHeightsNs338ArtinGaloisNs3006
import Proofs.CoreArithmetic.CoreArithmeticNs2522Matrix428Part2
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixMatrix12Part2

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

def matrixMatrixDef_220 (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure MatrixLinearNs54 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  matrix_eq_fld : IsUnit E.det

noncomputable def matrixMatrixDef_10 (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def MatrixLinearNs2098 (j : Matrix κ κ ℝ) (N : ℕ) : Prop :=
  ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, MatrixLinearNs54 j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ matrixMatrixDef_220 j, Uᵀ * F a * U = F b

def CoreArithmeticNs2872 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop :=
  ∀ T ∈ matrixMatrixDef_220 j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ matrixMatrixDef_220 j ∧ matrixMatrixDef_10 E S ≤ t}

def IsMatrixMatrixExistsPred8 (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop :=
  ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def PolynomialRingsNs46 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → MatrixLinearNs54 j E → CoreArithmeticNs2872 j E t → ∀ e ∈ matrixMatrixDef_220 j, e * e = e →
    IsMatrixMatrixExistsPred8 j e (H t).factorial

abbrev matrixMatrixDef_136 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  fromCols Ω 1

def MatrixLinearNs2484 (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i =>
    (x i : ℂ)

def CoreArithmeticNs2958 (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, ComplexAnalyticNs12 Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ matrixMatrixDef_12 Ω) ∧ ∀ z ∈ matrixMatrixDef_12 Ω, k • N *ᵥ z ∈ Λ

def MatrixLinearNs2824 {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop :=
  ComplexAnalyticNs12 Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ matrixMatrixDef_12 Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ matrixMatrixDef_12 Ω

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22 ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

open Matrix Module NumberField

theorem core_arithmetic_prop_of_matrix_lem_16 {K M : artinGaloisDef_1604} [NumberField K] [NumberField M] {A : SchemesCurvesPointsNs K}
    {e ε g l h}
    {X : MatrixLinearStruct148 M e ε (Fin g)} {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A}
      {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : AbelianHeightsNs338.ArtinGaloisNs3006 X π W φ l) :
      ∃ ψ : Fin 4 × Fin 8 → _, AbelianHeightsNs338.ArtinGaloisNs3006 X π (matrixMatrixDef_58 W) ψ l ∧ ∀ γ,
      AbelianHeightsNs338.IsArtinGaloisPropPred144 ε π φ γ → AbelianHeightsNs338.IsArtinGaloisPropPred144 ε π ψ γ := by
  let q := matrixDef_428 h
  have rr : ∀ a, combinatoricsGraphDef_394 q.symm (combinatoricsGraphDef_394 q a) = a := combinatorics_graph_eq_lem_1644 q.symm
  have l₁ : IsMatrixPropPred48 (matrixMatrixDef_58 W) (blockDiagonal' fun _ : Fin 4 =>
    W) (combinatoricsGraphDef_394 q.symm) := by
    simpa [matrixMatrixDef_58, q] using AbelianHeightsNs338.artin_galois_prop_of_matrix_lem_8 q.symm (matrixMatrixDef_58 W)
  have mem : ∀ a ∈ submoduleMatrixPrimeDef _, ∀ k,
    IsMatrixLinearEqPred254 k (combinatoricsGraphDef_394 q.symm a) ∈ submoduleMatrixPrimeDef _ :=
    fun a o => matrix_linear_iff_lem_476.1 (combinatorics_graph_mem_lem_72 q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ IsMatrixLinearEqPred254 x.1 ∘ₗ combinatoricsGraphDef_394 q.symm,
    ⟨z.abs_lt_lem_418, combinatorics_graph_eq_lem_5004 q (matrix_linear_prop_lem_1190 fun _ => z.sg),
    ⟨fun x => matrix_linear_prop_of_matrix_lem_240
    (matrix_linear_prop_of_matrix_lem_240 l₁ (matrix_linear_prop_lem_1446 x.1)) (z.iso.lin x.2), fun a b => ?_,
      z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ =>
      ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← combinatorics_graph_eq_lem_4598 q.symm a b,
      sum_eq_lem_1352]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.combinatorics_graph_eq_lem_462 fun i => x (k, i)
    exact ⟨combinatoricsGraphDef_394 q (matrixLinearDef_798 a), fun y =>
      (congrArg (fun b => φ y.2 (IsMatrixLinearEqPred254 y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [combinatorics_graph_eq_lem_1644] using combinatorics_graph_mem_lem_72 q
      (matrix_linear_iff_lem_476.2 fun k =>
      z.low (IsMatrixLinearEqPred254 k (combinatoricsGraphDef_394 q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, tensorLiouvilleDef_56⟩ := k N U d u
  refine ⟨combinatoricsGraphDef_394 q ∘ₗ infPlaceMatrixDef_4 (fun _ => U') ∘ₗ combinatoricsGraphDef_394 q.symm, fun x a => ?_,
    fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, matrix_linear_eq_lem_5536, u₁]
  · have := combinatorics_graph_mem_lem_72 q ((matrix_linear_iff_lem_476 (a := infPlaceMatrixDef_4 (fun _ =>
      U') (combinatoricsGraphDef_394 q.symm a) - combinatoricsGraphDef_394 q.symm a)).2 fun k => by
      rw [map_sub, matrix_linear_eq_lem_5536]
      exact tensorLiouvilleDef_56 _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, combinatorics_graph_eq_lem_1644] at this

theorem core_arithmetic_le_of_log_abs_lem_4 {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧
    a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) :
      b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

end CoreArithmeticNs2522

end
