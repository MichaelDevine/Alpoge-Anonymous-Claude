module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic36
public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiTendsto8
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticLatticeNsLatticeCoreArithmeticNe
import Proofs.TensorLiouville.CoreArithmeticLatticeNsUniqueTensorLiouvilleEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

def matrixDef_440 {C : Type} (r : PolynomialRingsNs2058 C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open CoreArithmeticLatticeNs in
theorem tensor_liouville_prop_of_matrix_lem_12 {C C' : Type} {r : PolynomialRingsNs2058 C Unit} {r' : PolynomialRingsNs2058 C' Unit} {r₂ : PolynomialRingsNs2058 (C × C') Unit} {c₀ : C} {h_step_hyp_55408 : C'}
    (h₀ : r.mvpoly_poly_eq_lem ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.mvpoly_poly_eq_lem ⟨(), 0⟩ ⟨h_step_hyp_55408, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ'] [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    matrixDef_440 r c₀ a v * matrixDef_440 r' h_step_hyp_55408 a' v' ≤ matrixDef_440 r₂ (c₀, h_step_hyp_55408) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨ω⟩ := r₂.core_arithmetic_eq_lem_7472
  let e : ρ → Tag C := fun _ => ⟨c₀, 0⟩
  let e' : ρ' → Tag C' := fun _ => ⟨h_step_hyp_55408, 0⟩
  let k : Tag Unit := ⟨(), 0⟩
  have he : (r.N (fun _ : ρ => k) e 1 : ℝ) = Fintype.card ρ := by rw [card_eq_lem_608, h₀, mul_one]
  have matrix_linear_eq_zero_lem_1192 : (r'.N (fun _ : ρ' => k) e' 1 : ℝ) = Fintype.card ρ' := by rw [card_eq_lem_608, h₀', mul_one]
  have len {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : IsCoreArithmeticNePred24 ω.M.toCoreArithmeticNs3730 (.pow (ρ × ρ') (ω.K k)) (IsMatrixMatrixLePred2 ω k a v a' v') =
        r.N (fun _ => k) a v * r'.N (fun _ => k) a' v' := by
    rw [IsMatrixMatrixLePred2, core_arithmetic_eq_of_matrix_lem_748, mul, NNReal.coe_mul]
  have fin {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : ω.M.rel (IsMatrixMatrixLePred2 ω k a v a' v') (.pow (ρ × ρ') (ω.K k)) ≠ ∞ :=
    matrix_ne_lem ω k _ _
  have meet {ι' : Type} [Fintype ι'] (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
      IsCoreArithmeticNePred24 ω.M.toCoreArithmeticNs3730 (.pow (ρ × ρ') (ω.K k)) (IsMatrixMatrixLePred2 ω k a v a' v' ⊓ IsMatrixMatrixLePred2 ω k e 1 a' v') =
        matrixDef_440 r c₀ a v * r'.N (fun _ => k) a' v' := by
    rw [core_arithmetic_eq_lem_6832 (T := IsMatrixMatrixLePred2 ω k a v a' v' ⊔ IsMatrixMatrixLePred2 ω k e 1 a' v') (by rw [matrix_eq_lem_454]; exact fin _ _ _ _)
      (core_arithmetic_le_of_matrix_lem_30 ..) (core_arithmetic_le_of_matrix_lem_30 ..) le_sup_left le_sup_right, matrix_eq_lem_454, len, len, len, he, matrixDef_440]
    ring
  have four := core_arithmetic_le_lem_866 (core_arithmetic_le_of_matrix_lem_30 ω k a v a' v') (core_arithmetic_le_of_matrix_lem_30 ω k a v e' 1) (core_arithmetic_le_of_matrix_lem_30 ω k e 1 a' v')
    (core_arithmetic_le_of_matrix_lem_30 ω k e 1 e' 1) (by rw [matrix_eq_lem_734, matrix_eq_lem_734, matrix_eq_lem_454]; exact fin _ _ _ _)
  rw [matrix_eq_lem_734, matrix_eq_lem_734, meet, meet, meet, matrix_linear_eq_zero_lem_1192] at four
  have unit : IsMatrixMatrixLePred2 (σ := ρ) (σ' := ρ') ω k e 1 e' 1 =
      submodule_abs_le_of_matrix_lem ω k (fun _ : ρ × ρ' => ⟨(c₀, h_step_hyp_55408), 0⟩) (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp only [IsMatrixMatrixLePred2, e, e', Tag.mul, add_zero, Matrix.one_kronecker_one]
  have h_eq_hyp_5968 := len e 1 e' 1
  rw [unit, core_arithmetic_eq_of_matrix_lem_748, he, matrix_linear_eq_zero_lem_1192] at h_eq_hyp_5968
  rw [unit, IsMatrixMatrixLePred2, matrix_eq_lem_1580, h_eq_hyp_5968] at four
  rw [matrixDef_440.eq_1 r', matrixDef_440.eq_1 r₂, Fintype.card_prod, Nat.cast_mul]
  linarith

section powers
variable {F : Flat} (hF : F.WittSubspaceNs908) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem MatrixStruct106 (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}
    {c₀ : C} {r : PolynomialRingsNs2058 C Unit}, CoreArithmeticLatticeNs.CombinatoricsGraphNs232 F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * matrixDef_440 r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa only [pow_zero, pow_one, matrixDef_440] using W.matrix_card_le_lem hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, mul⟩ := W.matrix_linear_eq_lem_146 hF
    have square := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    have convexMeasureDef_530 := mul (fun i => ⟨(a i).c, l * (a i).h⟩) v (fun i => ⟨(a i).c, l * (a i).h⟩) v
    simp only [Tag.mul, ← mul_add] at convexMeasureDef_530
    simp only [Tag.mul] at square
    rw [convexMeasureDef_530, NNReal.coe_mul, ← sq] at square
    have matrix_linear_le_of_matrix_lem_70 := tensor_liouville_prop_of_matrix_lem_12 W.exp_norm_eq_lem W.exp_norm_eq_lem mul a v a v
    rw [pow_succ' 2, pow_mul, pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) h0.le) square
    rwa [sq]

private theorem tensor_liouville_le_of_matrix_lem_12 {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {c₀ : C}
    {r : PolynomialRingsNs2058 C Unit} (W : CoreArithmeticLatticeNs.CombinatoricsGraphNs232 F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    matrixDef_440 r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  set N : ℝ := ↑(r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v)
  have hN : 0 ≤ N := NNReal.coe_nonneg _
  refine le_of_not_gt fun hlt => ?_
  have hα := hN.trans_lt hlt
  have small : Tendsto (fun k : ℕ => (N / matrixDef_440 r c₀ a v) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hN hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h0.not_ge (ge_of_tendsto' small fun k => ?_)
  rw [div_pow, le_div_iff₀ (pow_pos hα _)]
  exact MatrixStruct106 hF h0 h1 k W a v
end powers

theorem tensor_liouville_prop_lem_184 {F : Flat} (hF : F.WittSubspaceNs908) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} (hu : ConvexMeasureNs784 (𝒱 : Filter S) u)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u fun (_ : Unit) σ => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).WittSubspaceSystemNs) {r : PolynomialRingsNs2058 C Unit}
    (hr : TensorLiouvilleNs54 F (A := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)) 1 (matrixDef_808 u)
      (fun _ z => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 z.2)) r) (hc : ∀ c, r.MatrixStruct16 c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : CoreArithmeticLatticeNs.CombinatoricsGraphNs232 F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  refine le_antisymm ?_ ?_
  ·
    have h := CoreArithmeticLatticeNs.matrix_le_lem_166 r ⟨(), 0⟩ hc a v h0
    rw [W.exp_eq_of_matrix_lem_14 hF _ a v c, CoreArithmeticLatticeNs.card_eq_lem_608, W.exp_norm_eq_lem] at h
    linarith
  ·
    have bound : matrixDef_440 r c₀ (fun i => ⟨a i, c⟩) v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
      have cont : Continuous fun l : ℝ => Real.exp (l * c) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
        fun_prop
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_mul, Real.exp_zero, one_mul] at lim
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      exact (tensor_liouville_le_of_matrix_lem_12 hF hl.1 hl.2 W _ v).trans_eq (W.exp_eq_of_matrix_lem_14 hF _ a v (l * c))
    rw [matrixDef_440, W.exp_eq_of_matrix_lem_14 hF _ a v c] at bound
    linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction
