module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic36Part2
public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiTendsto8Part2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart6
import Proofs.CoreArithmetic.CoreArithmeticLatticeNsLatticeCoreArithmeticNePart2
import Proofs.TensorLiouville.CoreArithmeticLatticeNsUniqueTensorLiouvilleEqPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

def matrixDef_440 {C : Type} (r : PolynomialRingsNs2058 C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open CoreArithmeticLatticeNs in
theorem tensor_liouville_prop_of_matrix_lem_12 {C C' : Type} {r : PolynomialRingsNs2058 C Unit} {r' : PolynomialRingsNs2058 C' Unit} {r₂ : PolynomialRingsNs2058 (C × C') Unit}
    {c₀ : C} {h_step_hyp_55408 : C'}
    (h₀ : r.mvpoly_poly_eq_lem ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.mvpoly_poly_eq_lem ⟨(), 0⟩ ⟨h_step_hyp_55408, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ']
    [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    matrixDef_440 r c₀ a v * matrixDef_440 r' h_step_hyp_55408 a' v' ≤
      matrixDef_440 r₂ (c₀, h_step_hyp_55408) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨Z⟩ := r₂.core_arithmetic_eq_lem_7472
  have hK : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (b : κ → Tag C) w (b' : κ' → Tag C') w',
      IsCoreArithmeticNePred24 Z.M.toCoreArithmeticNs3730 (CoreArithmeticNs170.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) (IsMatrixMatrixLePred2 Z ⟨(), 0⟩ b w b' w') =
        (r.N (fun _ => ⟨(), 0⟩) b w : ℝ) * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ κ' _ _ b w b' w'
    rw [IsMatrixMatrixLePred2, core_arithmetic_eq_of_matrix_lem_748]
    exact_mod_cast mul b w b' w'
  have hL : ∀ {κ' : Type} [Fintype κ'] (b' : κ' → Tag C') (w' : Matrix ρ' κ' ℚ),
      IsCoreArithmeticNePred24 Z.M.toCoreArithmeticNs3730 (CoreArithmeticNs170.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩))
        (IsMatrixMatrixLePred2 Z ⟨(), 0⟩ a v b' w' ⊓
          IsMatrixMatrixLePred2 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w') =
        matrixDef_440 r c₀ a v * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ' _ b' w'
    have hT : Z.M.rel (IsMatrixMatrixLePred2 Z ⟨(), 0⟩ a v b' w' ⊔
        IsMatrixMatrixLePred2 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w')
        (CoreArithmeticNs170.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) ≠ ∞ := by
      rw [matrix_eq_lem_454]; exact matrix_ne_lem _ _ _ _
    rw [core_arithmetic_eq_lem_6832 hT (core_arithmetic_le_of_matrix_lem_30 _ _ _ _ _ _) (core_arithmetic_le_of_matrix_lem_30 _ _ _ _ _ _) le_sup_left
      le_sup_right, matrix_eq_lem_454, hK, hK, hK, card_eq_lem_608 r, h₀, matrixDef_440]
    ring
  have hd : IsMatrixMatrixLePred2 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨h_step_hyp_55408, 0⟩)
      (1 : Matrix ρ' ρ' ℚ) =
      submodule_abs_le_of_matrix_lem Z ⟨(), 0⟩ (fun _ : ρ × ρ' => ⟨(c₀, h_step_hyp_55408), 0⟩)
        (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp [IsMatrixMatrixLePred2, Tag.mul, Matrix.one_kronecker_one]
  have h_step_hyp_13094 := hK (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨h_step_hyp_55408, 0⟩)
    (1 : Matrix ρ' ρ' ℚ)
  rw [hd, core_arithmetic_eq_of_matrix_lem_748, card_eq_lem_608 r, card_eq_lem_608 r', h₀, h₀'] at h_step_hyp_13094
  have h4 := core_arithmetic_le_lem_866 (M := Z.M.toCoreArithmeticNs3730) (core_arithmetic_le_of_matrix_lem_30 Z ⟨(), 0⟩ a v a' v')
    (core_arithmetic_le_of_matrix_lem_30 Z ⟨(), 0⟩ a v (fun _ : ρ' => ⟨h_step_hyp_55408, 0⟩) (1 : Matrix ρ' ρ' ℚ))
    (core_arithmetic_le_of_matrix_lem_30 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) a' v')
    (core_arithmetic_le_of_matrix_lem_30 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨h_step_hyp_55408, 0⟩) 1)
    (by rw [matrix_eq_lem_734, matrix_eq_lem_734, matrix_eq_lem_454]; exact matrix_ne_lem _ _ _ _)
  rw [hL, hL, matrix_eq_lem_734, matrix_eq_lem_734, hL, hd, IsMatrixMatrixLePred2, matrix_eq_lem_1580, h_step_hyp_13094, card_eq_lem_608 r', h₀'] at h4
  simp only [matrixDef_440, Fintype.card_prod, Nat.cast_mul] at h4 ⊢
  linarith

section powers
variable {F : Flat} (hF : F.WittSubspaceNs908) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem MatrixStruct106 (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}
    {c₀ : C} {r : PolynomialRingsNs2058 C Unit}, CoreArithmeticLatticeNs.CombinatoricsGraphNs232 F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * matrixDef_440 r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa [matrixDef_440] using W.matrix_card_le_lem hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, hmul⟩ := W.matrix_linear_eq_lem_146 hF
    have hα := tensor_liouville_prop_of_matrix_lem_12 W.exp_norm_eq_lem W.exp_norm_eq_lem hmul a v a v
    have h := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    rw [pow_succ', pow_mul, pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; exact hα) _)
      h0.le).trans (h.trans_eq ?_)
    rw [sq, ← NNReal.coe_mul, ← hmul]
    congr 3
    ext i <;> simp [Tag.mul, mul_add]

private theorem tensor_liouville_le_of_matrix_lem_12 {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {c₀ : C}
    {r : PolynomialRingsNs2058 C Unit} (W : CoreArithmeticLatticeNs.CombinatoricsGraphNs232 F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    matrixDef_440 r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  by_contra! hlt
  have hα := (NNReal.coe_nonneg _).trans_lt hlt
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (NNReal.coe_nonneg _) hα.le) ((div_lt_one hα).2 hlt)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).eventually
    (gt_mem_nhds h0)).exists
  simp only [Function.comp_apply, div_pow] at hk
  rw [div_lt_iff₀ (pow_pos hα _)] at hk
  linarith [MatrixStruct106 hF h0 h1 k W a v]
end powers

theorem tensor_liouville_prop_lem_184 {F : Flat} (hF : F.WittSubspaceNs908) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}
    (hu : ConvexMeasureNs784 (𝒱 : Filter S) u)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u fun (_ : Unit) σ => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).WittSubspaceSystemNs) {r : PolynomialRingsNs2058 C Unit}
    (hr : TensorLiouvilleNs54 F (A := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)) 1 (matrixDef_808 u)
      (fun _ z => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 z.2)) r) (hc : ∀ c, r.MatrixStruct16 c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : CoreArithmeticLatticeNs.CombinatoricsGraphNs232 F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  have hle := CoreArithmeticLatticeNs.matrix_le_lem_166 r ⟨(), 0⟩ hc a v h0
  have key (l : ℝ) (hl : l ∈ Set.Ioo (0 : ℝ) 1) :=
    tensor_liouville_le_of_matrix_lem_12 hF hl.1 hl.2 W (fun i => (⟨a i, c⟩ : Tag C)) v
  have hN := W.exp_eq_of_matrix_lem_14 hF (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) a v
  generalize (r.N (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) (fun i => (⟨a i, 0⟩ : Tag C)) v : ℝ) = MatrixLinearNs996
    at hN hle ⊢
  simp only [matrixDef_440, hN] at key
  rw [hN, CoreArithmeticLatticeNs.card_eq_lem_608, W.exp_norm_eq_lem, mul_one] at hle
  have hlim : Tendsto (fun l : ℝ => Real.exp (l * c) * MatrixLinearNs996) (𝓝[>] 0) (𝓝 MatrixLinearNs996) := by
    simpa using ((by fun_prop : Continuous fun l : ℝ => Real.exp (l * c) * MatrixLinearNs996).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) key)
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction
