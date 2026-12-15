import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.MatrixLinear.MatrixLinearNs2372AbstractSubmoduleMem200
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.TensorLiouville.MatrixLinearNs2372MatrixLinearLePart2
import Proofs.CoreArithmetic.MatrixLinearNs2372SumEq958
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart9

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma matrix_linear_eq_zero_lem_1634 (val_fld_4420 : ArtinGaloisNs1838) (val_fld_2330 : MatrixLinearNs992) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g}
    (hN : ArtinGaloisNs1668 𝔩 τ) {W : AbelianHeightsNs14 g ℚ} (hW : W ∈ 𝔩) (hWY : ∀ Y ∈ 𝔩, (W * Y).trace = 0) : W = 0 := by
  have hR : toR W ∈ matrixLinearDef_666 𝔩 := Submodule.subset_span ⟨W, hW, rfl⟩
  have h_step_hyp_7524 : ∀ Z ∈ matrixLinearDef_666 𝔩, (toR W * Z).trace = 0 := by
    intro Z IsConvexMeasureExistsPred82
    have hZ' : Z ∈ submoduleDef_216 {A : AbelianHeightsNs14 g ℚ | ∀ B ∈ ({W} : Set (AbelianHeightsNs14 g ℚ)), (B * A).trace = 0} :=
      Submodule.span_mono (Set.image_mono fun Y hY B hB => by
        rw [Set.mem_singleton_iff.mp hB]; exact hWY Y hY) IsConvexMeasureExistsPred82
    exact ((val_fld_4420 g).2.1 {W} Z).1 hZ' W rfl
  have h0 : toR W = 0 := (val_fld_2330 g 𝔩 τ hN).2.1 _ hR h_step_hyp_7524
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private lemma matrix_linear_exists_lem_1398 (X : AbelianHeightsNs14 g ℚ) : ∃ (B : AbelianHeightsNs14 g ℤ) (k : ℤ), k ≠ 0 ∧ combinatoricsGraphDef_32 B = (k : ℚ) • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) (fun p => X p.1 p.2)
  choose z hz using fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => hb p (Finset.mem_univ p)
  refine ⟨Matrix.of fun i j => z (i, j), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  ext i j
  have := hz (i, j)
  simp only [algebraMap_int_eq, eq_intCast] at this
  simp [combinatoricsGraphDef_32, this, zsmul_eq_mul]

private def IsAbsExistsPred214 (N : ℕ) (v : PlacedSiteTensor g ℤ) : Set (AbelianHeightsNs14 g ℚ) :=
  {X | ∃ (B : AbelianHeightsNs14 g ℤ) (k : ℤ), k ≠ 0 ∧ combinatoricsGraphDef_32 B = (k : ℚ) • X ∧ (N : ℚ) • combinatoricsGraphDef_32 B = combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v B)}

private lemma matrix_linear_iff_lem_728 (val_fld_4420 : ArtinGaloisNs1838) (val_fld_2330 : MatrixLinearNs992) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ)
    {N : ℕ} (val_fld_4070 : 0 < N) {v : PlacedSiteTensor g ℤ}
    (core_arithmetic_eq_lem_15176 : ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A)) * Y).trace = 0) (X : AbelianHeightsNs14 g ℚ) :
    X ∈ 𝔩 ↔ X ∈ IsAbsExistsPred214 N v := by
  constructor
  · intro hX
    obtain ⟨B, k, hk, hB⟩ := matrix_linear_exists_lem_1398 X
    refine ⟨B, k, hk, hB, ?_⟩
    have val_fld_3706 : combinatoricsGraphDef_32 B ∈ 𝔩 := hB ▸ 𝔩.smul_mem (k : ℚ) hX
    have hW : (N : ℚ) • combinatoricsGraphDef_32 B - combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v B) ∈ 𝔩 :=
      𝔩.sub_mem (𝔩.smul_mem _ val_fld_3706) (core_arithmetic_eq_lem_15176 B).1
    exact sub_eq_zero.mp (matrix_linear_eq_zero_lem_1634 val_fld_4420 val_fld_2330 hN hW (core_arithmetic_eq_lem_15176 B).2)
  · rintro ⟨B, k, hk, hB, hNB⟩
    have hm : ((N : ℚ) * k) • X ∈ 𝔩 := by
      rw [mul_smul, ← hB, hNB]; exact (core_arithmetic_eq_lem_15176 B).1
    have coeff_ne_zero_of_val_lem : ((N : ℚ) * k) ≠ 0 := mul_ne_zero (by exact_mod_cast val_fld_4070.ne') (by exact_mod_cast hk)
    have h := 𝔩.smul_mem ((N : ℚ) * k)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, one_smul] at h

private lemma mvpoly_poly_abs_eq_lem_76 (K : ℝ) : {v : PlacedSiteTensor g ℤ | ∀ a b, |(v a b : ℝ)| ≤ K}.Finite := by
  set M : ℤ := ⌈K⌉
  refine ((Set.finite_Icc (fun _ : (artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g) => -M) fun _ => M).image
    fun f => Matrix.of fun a b => f (a, b)).subset ?_
  intro v core_arithmetic_eq_lem_15176
  refine ⟨fun p => v p.1 p.2, ⟨fun p => ?_, fun p => ?_⟩, rfl⟩
  · have h := (abs_le.mp ((core_arithmetic_eq_lem_15176 p.1 p.2).trans (Int.le_ceil K))).1
    have : ((-M : ℤ) : ℝ) ≤ (v p.1 p.2 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h := (abs_le.mp ((core_arithmetic_eq_lem_15176 p.1 p.2).trans (Int.le_ceil K))).2
    exact_mod_cast h

private lemma abs_exists_lem_298 (val_fld_4420 : ArtinGaloisNs1838) (val_fld_2330 : MatrixLinearNs992) (hS : IsAbsExistsPred70) (g : ℕ) (c : ℝ) (N : ℕ) (hc : 0 < c) :
    {𝔩 : Lie g | SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N ∧ ∃ τ, CombinatoricsGraphNs10 c τ ∧ ArtinGaloisNs1668 𝔩 τ}.Finite := by
  obtain ⟨C, hC⟩ := hS g c hc
  refine ((mvpoly_poly_abs_eq_lem_76 (C * N ^ 2)).biUnion fun v _ => Set.Subsingleton.finite
    (s := {𝔩 : Lie g | 0 < N ∧ ∃ τ, ArtinGaloisNs1668 𝔩 τ ∧ ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A)) * Y).trace = 0}) ?_).subset ?_
  · rintro 𝔩 ⟨val_fld_4070, τ, hN, core_arithmetic_eq_lem_15176⟩ h_step_hyp_27536 ⟨-, τ', hN', hv'⟩
    ext X
    rw [matrix_linear_iff_lem_728 val_fld_4420 val_fld_2330 hN val_fld_4070 core_arithmetic_eq_lem_15176, matrix_linear_iff_lem_728 val_fld_4420 val_fld_2330 hN' val_fld_4070 hv']
  · rintro 𝔩 ⟨hD, τ, hτ, hN⟩
    obtain ⟨v, hvb, core_arithmetic_eq_lem_15176⟩ := hC 𝔩 τ N hτ hN hD
    exact Set.mem_biUnion hvb ⟨hD.1, τ, hN, core_arithmetic_eq_lem_15176⟩

theorem matrix_linear_eq_lem_3508 : IsAbsExistsPred124 := by
  intro g c N hc
  exact abs_exists_lem_298 artin_galois_eq_lem_5302 matrix_linear_eq_lem_1458 (matrix_linear_eq_lem_11138 matrix_linear_eq_lem_7998 artin_galois_eq_lem_5302 matrix_linear_eq_lem_1458 tensor_liouville_eq_lem_446 core_arithmetic_eq_lem_17102 combinatorics_graph_eq_lem_1990 matrix_linear_eq_lem_1390) g c N hc

end MatrixLinearNs2372
