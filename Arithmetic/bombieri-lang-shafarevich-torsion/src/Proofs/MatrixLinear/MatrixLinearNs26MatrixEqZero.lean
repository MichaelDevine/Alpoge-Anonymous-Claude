import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766
import Proofs.MatrixLinear.ZMatrixCardAbs
import Proofs.MatrixLinear.MatrixLinearNs790LinearRecurrenceEq

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixLinearNs26
open Matrix
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132)
open CoreArithmeticNs1418 (ContainsSpecialLinear)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem matrix_eq_zero_lem_264 {κ : Type} [DecidableEq κ] : IsAbsPropPred2 ℝ (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_eq_zero_lem_140 {α β : Type} : IsAbsPropPred2 ℝ (0 : Matrix α β ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem core_arithmetic_eq_of_matrix_lem_800 {α β γ δ : Type} (A : Matrix α γ ℤ) (B : Matrix α δ ℤ) (C : Matrix β γ ℤ)
    (D : Matrix β δ ℤ) : IsAbsPropPred2 ℝ (fromBlocks A B C D) = fromBlocks (IsAbsPropPred2 ℝ A) (IsAbsPropPred2 ℝ B) (IsAbsPropPred2 ℝ C) (IsAbsPropPred2 ℝ D) :=
  fromBlocks_map _ _ _ _ _

theorem matrix_linear_eq_of_matrix_lem_1348 {ι κ : Type} (A A' : Matrix ι ι ℤ) (B B' : Matrix ι κ ℤ) (C C' : Matrix κ ι ℤ) (D D' : Matrix κ κ ℤ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem matrix_linear_eq_of_matrix_lem_530 {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (C : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem matrix_linear_iff_of_matrix_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (L : WittSubspaceNs1120 Unit ι) (x : Matrix ι ι ℤ) :
    x ∈ Hom L L (⊥ : Subgroup Unit) ↔ IsAbsPropPred2 ℝ x * L.j = L.j * IsAbsPropPred2 ℝ x := by
  show (IsAbsPropPred2 ℝ x * L.j = L.j * IsAbsPropPred2 ℝ x ∧ ∀ s ∈ (⊥ : Subgroup Unit), IsAbsPropPred2 CoreArithmeticNs2548 x * L.ρ s = L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 x) ↔ _
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun s _ => ?_⟩⟩
  rw [Subsingleton.elim s 1, map_one, Matrix.mul_one, Matrix.one_mul]

theorem matrix_iff_lem_54 {ι : Type} [Fintype ι] [DecidableEq ι] (L : WittSubspaceNs1120 Unit ι) (N : ℕ) : Proj (Hom L L ⊥) N ↔ (0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y,
    IsAbsPropPred2 ℝ y * L.j = L.j * IsAbsPropPred2 ℝ y ∧ ∀ z, IsAbsPropPred2 ℝ z * L.j = L.j * IsAbsPropPred2 ℝ z → ((N • x - y) * z).trace = 0) := by
  simp only [Proj, matrix_linear_iff_of_matrix_lem_2]

theorem matrix_eq_lem_2894 {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * -C = -C * A) : A * C = C * A := by
  rwa [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h

theorem matrix_exists_lem_102 {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * C = C * A) : A * -C = -C * A := by
  rw [Matrix.mul_neg, Matrix.neg_mul, h]

theorem matrix_exists_lem_226 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {j : Matrix ι ι ℝ} {M : Matrix κ κ ℝ} (a : Matrix κ ι ℤ) (b : Matrix ι κ ℤ)
    (hba : b * a = 1) (ha : IsAbsPropPred2 ℝ a * j = M * IsAbsPropPred2 ℝ a) (hb : IsAbsPropPred2 ℝ b * M = j * IsAbsPropPred2 ℝ b) {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, IsAbsPropPred2 ℝ y * M = M * IsAbsPropPred2 ℝ y ∧
      ∀ z, IsAbsPropPred2 ℝ z * M = M * IsAbsPropPred2 ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y, IsAbsPropPred2 ℝ y * j = j * IsAbsPropPred2 ℝ y ∧
      ∀ z, IsAbsPropPred2 ℝ z * j = j * IsAbsPropPred2 ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨y, hy, hyz⟩ := h.2 (a * x * b)
  refine ⟨b * y * a, ?_, fun z hz => ?_⟩
  · simp only [matrix_eq_lem_372]
    calc IsAbsPropPred2 ℝ b * IsAbsPropPred2 ℝ y * IsAbsPropPred2 ℝ a * j = IsAbsPropPred2 ℝ b * (IsAbsPropPred2 ℝ y * M) * IsAbsPropPred2 ℝ a := by
          rw [Matrix.mul_assoc _ (IsAbsPropPred2 ℝ a), ha]; simp only [Matrix.mul_assoc]
      _ = IsAbsPropPred2 ℝ b * M * IsAbsPropPred2 ℝ y * IsAbsPropPred2 ℝ a := by rw [hy]; simp only [Matrix.mul_assoc]
      _ = j * (IsAbsPropPred2 ℝ b * IsAbsPropPred2 ℝ y * IsAbsPropPred2 ℝ a) := by rw [hb]; simp only [Matrix.mul_assoc]
  · have hw : IsAbsPropPred2 ℝ (a * z * b) * M = M * IsAbsPropPred2 ℝ (a * z * b) := by
      simp only [matrix_eq_lem_372]
      calc IsAbsPropPred2 ℝ a * IsAbsPropPred2 ℝ z * IsAbsPropPred2 ℝ b * M = IsAbsPropPred2 ℝ a * (IsAbsPropPred2 ℝ z * j) * IsAbsPropPred2 ℝ b := by
            rw [Matrix.mul_assoc _ (IsAbsPropPred2 ℝ b), hb]; simp only [Matrix.mul_assoc]
        _ = IsAbsPropPred2 ℝ a * j * IsAbsPropPred2 ℝ z * IsAbsPropPred2 ℝ b := by rw [hz]; simp only [Matrix.mul_assoc]
        _ = M * (IsAbsPropPred2 ℝ a * IsAbsPropPred2 ℝ z * IsAbsPropPred2 ℝ b) := by rw [ha]; simp only [Matrix.mul_assoc]
    have e1 : (a * x * b * (a * z * b)).trace = (x * z).trace := by
      rw [show a * x * b * (a * z * b) = a * (x * (b * a) * z * b) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, hba, Matrix.mul_one, Matrix.mul_assoc (x * z) b a,
        Matrix.mul_assoc x z (b * a), hba, Matrix.mul_one]
    have e2 : (y * (a * z * b)).trace = (b * y * a * z).trace := by
      rw [show y * (a * z * b) = y * a * z * b by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        show b * (y * a * z) = b * y * a * z by simp only [Matrix.mul_assoc]]
    have key : ((N • (a * x * b) - y) * (a * z * b)).trace = ((N • x - b * y * a) * z).trace := by
      simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, e1, e2]
    rw [← key]; exact hyz _ hw

theorem matrix_exists_lem_122 {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, IsAbsPropPred2 ℝ y * M = M * IsAbsPropPred2 ℝ y ∧
      ∀ z, IsAbsPropPred2 ℝ z * M = M * IsAbsPropPred2 ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ, ∃ y, IsAbsPropPred2 ℝ y * fromBlocks M 0 0 M = fromBlocks M 0 0 M * IsAbsPropPred2 ℝ y ∧
      ∀ z, IsAbsPropPred2 ℝ z * fromBlocks M 0 0 M = fromBlocks M 0 0 M * IsAbsPropPred2 ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  choose f hf1 hf2 using h.2
  obtain ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, rfl⟩ : ∃ a b c d, x = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks x).symm⟩
  refine ⟨fromBlocks (f x1) (f core_arithmetic_le_lem_5742) (f core_arithmetic_le_lem_5916) (f core_arithmetic_le_lem_306), ?_, fun z hz => ?_⟩
  · simp only [core_arithmetic_eq_of_matrix_lem_800, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hf1]
  · obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, rfl⟩ : ∃ a b c d, z = fromBlocks a b c d :=
      ⟨_, _, _, _, (fromBlocks_toBlocks z).symm⟩
    simp only [core_arithmetic_eq_of_matrix_lem_800, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [fromBlocks_smul, matrix_linear_eq_of_matrix_lem_1348, fromBlocks_multiply, matrix_linear_eq_of_matrix_lem_530, Matrix.trace_add, Matrix.trace_add,
      hf2 _ _ h1, hf2 _ _ h2, hf2 _ _ h3, hf2 _ _ h4]
    simp


theorem submodule_iff_lem_46 {h : ℕ} (S : Set (AbelianHeightsNs14 h ℚ)) (x : AbelianHeightsNs14 h ℚ) :
    x ∈ MatrixLinearNs790.matrixLinearDef_916 S ((⊥ : Submodule ℚ (AbelianHeightsNs14 h ℚ)) : Set (AbelianHeightsNs14 h ℚ)) ↔ ∀ y ∈ S, x * y = y * x := by
  simp only [MatrixLinearNs790.matrixLinearDef_916, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero]

def submoduleDef_88 {h : ℕ} (S : Set (AbelianHeightsNs14 h ℚ)) : Submodule ℚ (AbelianHeightsNs14 h ℚ) where
  carrier := MatrixLinearNs790.matrixLinearDef_916 S ((⊥ : Submodule ℚ (AbelianHeightsNs14 h ℚ)) : Set (AbelianHeightsNs14 h ℚ))
  add_mem' {x x'} hx hx' := (submodule_iff_lem_46 S _).2 fun y hy => by
    rw [Matrix.add_mul, Matrix.mul_add, (submodule_iff_lem_46 S x).1 hx y hy, (submodule_iff_lem_46 S x').1 hx' y hy]
  zero_mem' := (submodule_iff_lem_46 S _).2 fun y _ => by rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c x hx := (submodule_iff_lem_46 S _).2 fun y hy => by
    rw [Matrix.smul_mul, Matrix.mul_smul, (submodule_iff_lem_46 S x).1 hx y hy]

theorem submodule_iff_lem_134 {h : ℕ} {a b : MatrixLinearNs2372.Lie h} (hle : a ≤ b) : MatrixLinearNs2372.matrixLinearDef_666 a ≤ MatrixLinearNs2372.matrixLinearDef_666 b := by
  unfold MatrixLinearNs2372.matrixLinearDef_666 MatrixLinearNs2372.submoduleDef_216
  exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 hle))

theorem matrix_linear_iff_lem_1188 {h : ℕ} {τ : ArtinGaloisNs1088 h} (hτ : τ ∈ absDef_314 h) (x : AbelianHeightsNs14 h ℚ) :
    x ∈ submoduleDef_88 (MatrixLinearNs2372.submoduleDef_14 τ : Set (AbelianHeightsNs14 h ℚ)) ↔ MatrixLinearNs2372.toR x * artinGaloisDef_132 τ = artinGaloisDef_132 τ * MatrixLinearNs2372.toR x := by
  obtain ⟨-, -, -, prop_fld_860, hmt⟩ := MatrixLinearNs2372.abs_mem_lem_390 h
  obtain ⟨𝔷, h_step_hyp_1762, h_step_hyp_49690⟩ := prop_fld_860 {x}
  obtain ⟨hadm, artin_galois_exists_of_submodule_matrix_lem⟩ := hmt τ hτ
  refine ⟨fun hx => ?_, fun hx => (submodule_iff_lem_46 _ x).2 fun y hy => ?_⟩
  · have hle : MatrixLinearNs2372.submoduleDef_14 τ ≤ 𝔷 := fun y hy => (h_step_hyp_1762 y).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact ((submodule_iff_lem_46 _ x).1 hx y hy).symm
    exact ((h_step_hyp_49690 (artinGaloisDef_132 τ)).1 (submodule_iff_lem_134 hle hadm.2.2) x (Set.mem_singleton x)).symm
  · have hcx : artinGaloisDef_132 τ ∈ MatrixLinearNs2372.matrixLinearDef_666 𝔷 := (h_step_hyp_49690 (artinGaloisDef_132 τ)).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact hx.symm
    exact ((h_step_hyp_1762 y).1 (artin_galois_exists_of_submodule_matrix_lem 𝔷 hcx hy) x (Set.mem_singleton x)).symm

theorem core_arithmetic_le_lem_6308 {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set (Matrix ι ι ℚ)} {A B : ℝ}
    (h : MatrixLinearNs790.ConvexMeasurePermNs U A) (hAB : A ≤ B) : MatrixLinearNs790.ConvexMeasurePermNs U B := by
  intro x hx
  refine Submodule.span_mono ?_ (h hx)
  rintro y ⟨hy, z, hz, hb⟩
  exact ⟨hy, z, hz, fun i k => (hb i k).trans hAB⟩

theorem matrix_linear_eq_lem_7770 {h : ℕ} (z : AbelianHeightsNs14 h ℤ) : MatrixLinearNs2372.toR (MatrixLinearNs790.matrixMatrixDef_106 z) = IsAbsPropPred2 ℝ z := by
  ext i k; simp [MatrixLinearNs2372.toR, MatrixLinearNs790.matrixMatrixDef_106]

theorem matrix_linear_eq_lem_7458 {h : ℕ} (z : AbelianHeightsNs14 h ℤ) : MatrixLinearNs2372.toR (MatrixLinearNs2372.combinatoricsGraphDef_32 z) = IsAbsPropPred2 ℝ z := by
  ext i k; simp [MatrixLinearNs2372.toR, MatrixLinearNs2372.combinatoricsGraphDef_32]

theorem matrix_linear_eq_lem_8712 {h : ℕ} (N : ℕ) (x B : AbelianHeightsNs14 h ℤ) :
    MatrixLinearNs790.matrixMatrixDef_106 (N • x - B) = (N : ℚ) • MatrixLinearNs790.matrixMatrixDef_106 x - MatrixLinearNs790.matrixMatrixDef_106 B := by
  ext i k
  simp only [MatrixLinearNs790.matrixMatrixDef_106, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp

theorem matrix_mem_lem_104 {h : ℕ} : (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ) = -Matrix.J (Fin h) ℝ := by
  rw [Matrix.map_neg _ Int.cast_neg, Matrix.J, Matrix.J, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_neg _ Int.cast_neg, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem matrix_eq_lem_1506 {h : ℕ} {τ : ArtinGaloisNs1088 h} (hτ : τ ∈ absDef_314 h) :
    TorsionPoints.MatrixLinearNs92 (fun _ => (1 : CoreArithmeticNs2548)) (WittSubspaceNs1120.matrixMatrixDef_216 (-artinGaloisDef_132 τ)) (-Matrix.J (Fin h) ℤ) := by
  obtain ⟨hsq, mvpoly_poly_submodule_exists_lem_6, hpos, -⟩ := (MatrixLinearNs2372.matrix_linear_eq_lem_7998 h).1 τ hτ
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · show -artinGaloisDef_132 τ * -artinGaloisDef_132 τ = -1
    rw [neg_mul_neg]; exact hsq
  · rw [Matrix.transpose_neg, Matrix.J_transpose]
  · show ((-artinGaloisDef_132 τ)ᵀ * (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ)).PosDef
    have e : (artinGaloisDef_132 τ)ᵀ * Matrix.J (Fin h) ℝ = MatrixLinearNs2372.matrixMatrixDef_250 τ := by
      rw [MatrixLinearNs2372.matrixMatrixDef_250]; exact eq_neg_of_add_eq_zero_left mvpoly_poly_submodule_exists_lem_6
    rw [matrix_mem_lem_104, Matrix.transpose_neg, neg_mul_neg, e]; exact hpos
  · simp [WittSubspaceNs1120.matrixMatrixDef_216]

theorem matrix_linear_prop_lem_2466 {h : ℕ} {τ : ArtinGaloisNs1088 h} (adj : IsMatrixLinearEqZeroPred12) (hτ : τ ∈ absDef_314 h) :
    MatrixLinearNs790.IsMatrixMatrixEqZeroPred (submoduleDef_88 (MatrixLinearNs2372.submoduleDef_14 τ : Set (AbelianHeightsNs14 h ℚ)) : Set (AbelianHeightsNs14 h ℚ)) := by
  intro x hx h_step_hyp_7524
  obtain ⟨m, B, hm, hB⟩ := MatrixLinearNs790.Z.tensorLiouvilleDef_6 x
  have h_matrix_eq_hyp_26 := (adj Unit (artinGaloisDef_1040 h) (WittSubspaceNs1120.matrixMatrixDef_216 (-artinGaloisDef_132 τ)) (fun _ => 1) (-Matrix.J (Fin h) ℤ) ⊥ (matrix_eq_lem_1506 hτ)).2
  have hxc := (matrix_linear_iff_lem_1188 hτ x).1 hx
  have h_step_hyp_35344 : IsAbsPropPred2 ℝ B = (m : ℝ) • MatrixLinearNs2372.toR x := by
    rw [← matrix_linear_eq_lem_7770, hB]; ext i k; simp [MatrixLinearNs2372.toR]
  have val_fld_3706 : B ∈ Hom (WittSubspaceNs1120.matrixMatrixDef_216 (-artinGaloisDef_132 τ)) (WittSubspaceNs1120.matrixMatrixDef_216 (-artinGaloisDef_132 τ)) ⊥ := by
    rw [matrix_linear_iff_of_matrix_lem_2]
    show IsAbsPropPred2 ℝ B * -artinGaloisDef_132 τ = -artinGaloisDef_132 τ * IsAbsPropPred2 ℝ B
    rw [h_step_hyp_35344, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, hxc]
  have h_step_hyp_42790 : ∀ z ∈ Hom (WittSubspaceNs1120.matrixMatrixDef_216 (-artinGaloisDef_132 τ)) (WittSubspaceNs1120.matrixMatrixDef_216 (-artinGaloisDef_132 τ)) ⊥, (B * z).trace = 0 := by
    intro z hz
    rw [matrix_linear_iff_of_matrix_lem_2] at hz
    have hz' : MatrixLinearNs790.matrixMatrixDef_106 z ∈ submoduleDef_88 (MatrixLinearNs2372.submoduleDef_14 τ : Set (AbelianHeightsNs14 h ℚ)) :=
      (matrix_linear_iff_lem_1188 hτ _).2 (by rw [matrix_linear_eq_lem_7770]; exact matrix_eq_lem_2894 hz)
    have : (((B * z).trace : ℤ) : ℚ) = 0 := by
      rw [← MatrixLinearNs790.Z.submodule_matrix_eq_zero_lem, hB, Matrix.smul_mul, Matrix.trace_smul, h_step_hyp_7524 _ hz', smul_zero]
    exact_mod_cast this
  have hB0 := h_matrix_eq_hyp_26 B val_fld_3706 h_step_hyp_42790
  subst hB0
  have h0 : (m : ℚ) • x = 0 := by rw [← hB]; ext i k; simp [MatrixLinearNs790.matrixMatrixDef_106]
  exact (smul_eq_zero.1 h0).resolve_left hm

theorem matrix_linear_prop_of_matrix_lem_214 {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} {τ : ArtinGaloisNs1088 h} {j : Matrix ι ι ℝ}
    (hτ : τ ∈ absDef_314 h) (hf : CoreArithmeticNs638 j τ) (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint h) : CoreArithmeticNs638 j (MatrixLinearNs2372.arithmeticAction γ.1 τ) := by
  obtain ⟨a, b, hba, ha, hb⟩ := hf
  obtain ⟨hact, mvpoly_poly_submodule_exists_lem_6, -, hα⟩ := MatrixLinearNs2372.abelian_heights_eq_lem_1568 h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : IsAbsPropPred2 ℝ (γ⁻¹).1 * IsAbsPropPred2 ℝ γ.1 = 1 := by rw [← matrix_eq_lem_372, h1, matrix_eq_zero_lem_264]
  have h_step_hyp_49606 : ∀ {μ : Type} (Y : Matrix (artinGaloisDef_1040 h) μ ℝ), IsAbsPropPred2 ℝ (γ⁻¹).1 * (IsAbsPropPred2 ℝ γ.1 * Y) = Y := by
    intro μ Y; rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]
  have hcx : artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction γ.1 τ) = IsAbsPropPred2 ℝ γ.1 * artinGaloisDef_132 τ * IsAbsPropPred2 ℝ (γ⁻¹).1 := by
    have := ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).2.1
    rw [← hact] at this
    rw [this, matrix_linear_eq_lem_7458, Matrix.inv_eq_left_inv hgi]
  refine ⟨γ.1 * a, b * (γ⁻¹).1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ⁻¹).1, h1, Matrix.one_mul, hba]
  · rw [matrix_eq_lem_372, Matrix.mul_assoc, ha, hcx]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h_step_hyp_49606]
  · calc IsAbsPropPred2 ℝ (b * (γ⁻¹).1) * -artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction γ.1 τ) = -(IsAbsPropPred2 ℝ b * (artinGaloisDef_132 τ * IsAbsPropPred2 ℝ (γ⁻¹).1)) := by
          rw [matrix_eq_lem_372, hcx]; simp only [Matrix.mul_neg, Matrix.mul_assoc, h_step_hyp_49606]
      _ = IsAbsPropPred2 ℝ b * -artinGaloisDef_132 τ * IsAbsPropPred2 ℝ (γ⁻¹).1 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = j * IsAbsPropPred2 ℝ (b * (γ⁻¹).1) := by rw [hb, matrix_eq_lem_372, Matrix.mul_assoc]

theorem matrix_linear_prop_of_matrix_lem {h R X : ℕ} {τ : ArtinGaloisNs1088 h} (adj : IsMatrixLinearEqZeroPred12) (num : CoreArithmeticNs938) (hR : ContainsSpecialLinear R) (h4 : 4 * h ≤ R)
    (hτ : τ ∈ absDef_314 h) (hc : TorsionPoints.Core τ X) : ∃ N ≤ tensorPower 4 R X, (0 < N ∧ ∀ x : Matrix (artinGaloisDef_1040 h) (artinGaloisDef_1040 h) ℤ, ∃ y,
      IsAbsPropPred2 ℝ y * -artinGaloisDef_132 τ = -artinGaloisDef_132 τ * IsAbsPropPred2 ℝ y ∧
        ∀ z, IsAbsPropPred2 ℝ z * -artinGaloisDef_132 τ = -artinGaloisDef_132 τ * IsAbsPropPred2 ℝ z → ((N • x - y) * z).trace = 0) := by
  have hcard : Fintype.card (artinGaloisDef_1040 h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have key := matrix_linear_iff_lem_1188 hτ
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : MatrixLinearNs790.ConvexMeasurePermNs (submoduleDef_88 (MatrixLinearNs2372.submoduleDef_14 τ : Set (AbelianHeightsNs14 h ℚ)) : Set (AbelianHeightsNs14 h ℚ)) (tensorPower 2 R X : ℝ) := by
    obtain ⟨c2, norm_le_lem_26, H2⟩ := MatrixLinearNs790.Z.matrix_linear_eq_lem_838 MatrixLinearNs790.matrixDef_4 (artinGaloisDef_1040 h) R hR hcard
    have hbot : MatrixLinearNs790.ConvexMeasurePermNs ((⊥ : Submodule ℚ (AbelianHeightsNs14 h ℚ)) : Set (AbelianHeightsNs14 h ℚ)) (X : ℝ) := by
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
    have h2 := ((H2 X (Nat.cast_nonneg X)).2.2 (MatrixLinearNs2372.submoduleDef_14 τ).toSubmodule ⊥ hc.2 hbot).2.2
    refine core_arithmetic_le_lem_6308 h2 ?_
    have : (X + 2) ^ c2 ≤ tensorPower 2 R X := by
      show (X + 2) ^ c2 ≤ (X + 2) ^ CoreArithmeticNs1418.E 2 R
      exact Nat.pow_le_pow_right (by omega) norm_le_lem_26
    exact_mod_cast this
  have hnd := matrix_linear_prop_lem_2466 adj hτ
  obtain ⟨c1, hc1, H1⟩ := MatrixLinearNs790.Z.matrix_linear_eq_lem_3956 (artinGaloisDef_1040 h) R hR hcard
  obtain ⟨N, hD, h_abs_le_hyp_192⟩ :=
    (H1 (submoduleDef_88 (MatrixLinearNs2372.submoduleDef_14 τ : Set (AbelianHeightsNs14 h ℚ))) (tensorPower 2 R X : ℝ) (Nat.cast_nonneg _) polynomial_rings_eq_of_mvpoly_poly_lem_560).2 hnd
  have hN : N ≤ tensorPower 4 R X := by
    have h0 : (tensorPower 2 R X + 2) ^ c1 ≤ tensorPower 1 R (tensorPower 2 R X) := by
      show (tensorPower 2 R X + 2) ^ c1 ≤ (tensorPower 2 R X + 2) ^ CoreArithmeticNs1418.E 1 R
      exact Nat.pow_le_pow_right (by omega) hc1
    have h1 : (N : ℝ) ≤ (tensorPower 1 R (tensorPower 2 R X) : ℝ) := h_abs_le_hyp_192.trans (by exact_mod_cast h0)
    have h_eq_hyp_8490 : N ≤ tensorPower 1 R (tensorPower 2 R X) := by exact_mod_cast h1
    exact h_eq_hyp_8490.trans (num.1 1 2 4 R (tensorPower 2 R X) X hR (by norm_num) (by norm_num) le_rfl)
  refine ⟨N, hN, hD.1, fun x => ?_⟩
  obtain ⟨B, hB, val_fld_1154⟩ := hD.2 x
  refine ⟨B, matrix_exists_lem_102 (by rw [← matrix_linear_eq_lem_7770]; exact (key _).1 hB), fun z hz => ?_⟩
  have hz' : MatrixLinearNs790.matrixMatrixDef_106 z ∈ submoduleDef_88 (MatrixLinearNs2372.submoduleDef_14 τ : Set (AbelianHeightsNs14 h ℚ)) :=
    (key _).2 (by rw [matrix_linear_eq_lem_7770]; exact matrix_eq_lem_2894 hz)
  have : ((((N • x - B) * z).trace : ℤ) : ℚ) = 0 := by
    rw [← MatrixLinearNs790.Z.submodule_matrix_eq_zero_lem, matrix_linear_eq_lem_8712]; exact val_fld_1154 _ hz'
  exact_mod_cast this

end TorsionPoints.P.MatrixLinearNs26

open Matrix TorsionPoints TorsionPoints.P.MatrixLinearNs26
open MatrixLinearNs2372 (artinGaloisDef_132)

theorem TorsionPoints.P.matrix_linear_iff_of_submodule_lem_24 (adj : TorsionPoints.IsMatrixLinearEqZeroPred12) (num : TorsionPoints.CoreArithmeticNs938) : TorsionPoints.MatrixStruct20 := by
  intro ι _ _ h R X τ j hR h4 hfac hτ
  refine ⟨fun γ => matrix_linear_prop_of_matrix_lem_214 hτ hfac γ, fun hc => ?_⟩
  obtain ⟨N, hN, hP⟩ := matrix_linear_prop_of_matrix_lem adj num hR h4 hτ hc
  obtain ⟨a, b, hba, ha, hb⟩ := hfac
  have hb' : -(IsAbsPropPred2 ℝ b * artinGaloisDef_132 τ) = j * IsAbsPropPred2 ℝ b := by rw [← Matrix.mul_neg]; exact hb
  refine ⟨N, hN, (matrix_iff_lem_54 _ N).2 (matrix_exists_lem_226 a b hba ha hb hP), (matrix_iff_lem_54 _ N).2 ?_⟩
  exact matrix_exists_lem_226 (j := fromBlocks j 0 0 (-artinGaloisDef_132 τ)) (M := fromBlocks (-artinGaloisDef_132 τ) 0 0 (-artinGaloisDef_132 τ))
    (fromBlocks a 0 0 1) (fromBlocks b 0 0 1) (by simp [fromBlocks_multiply, hba])
    (by rw [core_arithmetic_eq_of_matrix_lem_800]; simp [fromBlocks_multiply, ha])
    (by rw [core_arithmetic_eq_of_matrix_lem_800]; simp [fromBlocks_multiply, hb]) (matrix_exists_lem_122 hP)
