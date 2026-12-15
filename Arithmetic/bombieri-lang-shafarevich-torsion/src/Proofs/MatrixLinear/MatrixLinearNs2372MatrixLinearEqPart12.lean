import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766
import Proofs.MatrixLinear.MatrixLinearNs2372AbstractSubmoduleMem200
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticNs3616
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearNs1266
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart8

set_option autoImplicit false
namespace MatrixLinearNs2372
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma matrix_linear_eq_lem_7458 (M : AbelianHeightsNs14 g ℤ) : toR (combinatoricsGraphDef_32 M) = matrixMatrixDef_80 M := by
  ext i j; simp [toR, combinatoricsGraphDef_32, matrixMatrixDef_80]

private lemma matrix_eq_lem_2440 (A B : AbelianHeightsNs14 g ℤ) : matrixMatrixDef_80 (A * B) = matrixMatrixDef_80 A * matrixMatrixDef_80 B := by
  ext i j; simp [matrixMatrixDef_80, Matrix.mul_apply]

private lemma matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := by
  ext i j; simp [combinatoricsGraphDef_32, Matrix.mul_apply]

private lemma matrix_eq_lem_766 (A B : AbelianHeightsNs14 g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma matrix_eq_lem_1262 : matrixMatrixDef_80 (1 : AbelianHeightsNs14 g ℤ) = 1 := by
  ext i j; simp [matrixMatrixDef_80, Matrix.one_apply]

private lemma matrix_eq_lem_1702 : combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 := by
  ext i j; simp [combinatoricsGraphDef_32, Matrix.one_apply]

private lemma matrix_linear_eq_lem_7148 (A : AbelianHeightsNs14 g ℤ) : matrixMatrixDef_80 Aᵀ = (matrixMatrixDef_80 A)ᵀ := by
  ext i j; simp [matrixMatrixDef_80]

private lemma matrix_abs_lt_lem_36 : matrixMatrixDef_80 (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [matrixMatrixDef_80, Matrix.J, Matrix.one_apply]

private lemma matrix_linear_eq_lem_11938 (γ : IsMultiplicativeSpectrumPoint g) : γ.1 * (γ⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel γ)

private lemma matrix_linear_exists_lem_144 (γ : IsMultiplicativeSpectrumPoint g) : (γ⁻¹).1 * γ.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel γ)

private lemma matrix_linear_exists_lem_88 (q : AbelianHeightsNs14 g ℚ) : ∃ (d : ℕ) (z : AbelianHeightsNs14 g ℤ), 0 < d ∧ combinatoricsGraphDef_32 z = (d : ℚ) • q := by
  classical
  let d : ℕ := ∏ p, ∏ r, (q p r).den
  have hd : 0 < d := Finset.prod_pos fun p _ => Finset.prod_pos fun r _ => (q p r).den_pos
  refine ⟨d, Matrix.of fun p r => ((d / (q p r).den : ℕ) : ℤ) * (q p r).num, hd, ?_⟩
  ext p r
  have hdvd : (q p r).den ∣ d := dvd_trans (Finset.dvd_prod_of_mem (fun r => (q p r).den) (Finset.mem_univ r))
    (Finset.dvd_prod_of_mem (fun p => ∏ r, (q p r).den) (Finset.mem_univ p))
  have hden : ((q p r).den : ℚ) ≠ 0 := by exact_mod_cast (q p r).den_ne_zero
  have hk : ((d / (q p r).den : ℕ) : ℚ) = (d : ℚ) / (q p r).den := Nat.cast_div hdvd hden
  simp only [combinatoricsGraphDef_32, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, hk]
  rw [← Rat.mul_den_eq_num]
  field_simp

private lemma submodule_le_lem_186 (𝔷 : Lie g) : ∃ F₀ : Finset (AbelianHeightsNs14 g ℤ), (∀ z ∈ F₀, matrixMatrixDef_80 z ∈ matrixLinearDef_666 𝔷) ∧
    matrixLinearDef_666 𝔷 ≤ Submodule.span ℝ (matrixMatrixDef_80 '' (F₀ : Set (AbelianHeightsNs14 g ℤ))) := by
  classical
  let S : Set (AbelianHeightsNs14 g ℤ) := {z | combinatoricsGraphDef_32 z ∈ 𝔷}
  have hle : matrixLinearDef_666 𝔷 ≤ Submodule.span ℝ (matrixMatrixDef_80 '' S) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨d, z, hd, hz⟩ := matrix_linear_exists_lem_88 q
    have h_step_hyp_3496 : z ∈ S := by
      show combinatoricsGraphDef_32 z ∈ 𝔷
      rw [hz]; exact 𝔷.smul_mem _ hq
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have : matrixMatrixDef_80 z = (d : ℝ) • toR q := by
      rw [← matrix_linear_eq_lem_7458, hz]; ext i j; simp [toR]
    have h2 : toR q = (d : ℝ)⁻¹ • matrixMatrixDef_80 z := by rw [this, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    show toR q ∈ _
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, h_step_hyp_3496, rfl⟩)
  have hfg : (Submodule.span ℝ (matrixMatrixDef_80 '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨s', h_mem_hyp_3792, h_sum_eq_hyp_20⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨F₀, h_step_hyp_3172, h_step_hyp_57276⟩ := Finset.subset_set_image_iff.1 h_mem_hyp_3792
  refine ⟨F₀, fun z hz => ?_, ?_⟩
  · rw [← matrix_linear_eq_lem_7458]; exact Submodule.subset_span ⟨combinatoricsGraphDef_32 z, h_step_hyp_3172 hz, rfl⟩
  · rw [← Finset.coe_image, h_step_hyp_57276, ← h_sum_eq_hyp_20]; exact hle


private lemma matrix_linear_eq_lem_8722 (γ : IsMultiplicativeSpectrumPoint g) :
    J (Fin g) ℝ * matrixMatrixDef_80 γ.1 = (matrixMatrixDef_80 (γ⁻¹).1)ᵀ * J (Fin g) ℝ := by
  have hT : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := by
    exact SymplecticGroup.mem_iff'.1 γ.2
  have hR : (matrixMatrixDef_80 γ.1)ᵀ * J (Fin g) ℝ * matrixMatrixDef_80 γ.1 = J (Fin g) ℝ := by
    have := congrArg matrixMatrixDef_80 hT
    simpa only [matrix_eq_lem_2440, matrix_linear_eq_lem_7148, matrix_abs_lt_lem_36] using this
  have hGH : matrixMatrixDef_80 γ.1 * matrixMatrixDef_80 (γ⁻¹).1 = 1 := by rw [← matrix_eq_lem_2440, matrix_linear_eq_lem_11938, matrix_eq_lem_1262]
  calc J (Fin g) ℝ * matrixMatrixDef_80 γ.1 = (matrixMatrixDef_80 γ.1 * matrixMatrixDef_80 (γ⁻¹).1)ᵀ * J (Fin g) ℝ * matrixMatrixDef_80 γ.1 := by
        rw [hGH, transpose_one, Matrix.one_mul]
    _ = (matrixMatrixDef_80 (γ⁻¹).1)ᵀ * ((matrixMatrixDef_80 γ.1)ᵀ * J (Fin g) ℝ * matrixMatrixDef_80 γ.1) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR]

private lemma matrix_linear_eq_lem_3002 (γ : IsMultiplicativeSpectrumPoint g) (τ : ArtinGaloisNs1088 g) (hτ : τ ∈ absDef_314 g) :
    artinGaloisDef_132 (arithmeticAction γ.1 τ) = matrixMatrixDef_80 γ.1 * artinGaloisDef_132 τ * matrixMatrixDef_80 (γ⁻¹).1 ∧
      matrixMatrixDef_250 (arithmeticAction γ.1 τ) = (matrixMatrixDef_80 (γ⁻¹).1)ᵀ * matrixMatrixDef_250 τ * matrixMatrixDef_80 (γ⁻¹).1 := by
  obtain ⟨hact, mvpoly_poly_submodule_exists_lem_6, -, hQ⟩ := abelian_heights_eq_lem_1568 g
  have hα := (mvpoly_poly_submodule_exists_lem_6 γ).1
  have hcx : artinGaloisDef_132 (arithmeticAction γ.1 τ) = matrixMatrixDef_80 γ.1 * artinGaloisDef_132 τ * matrixMatrixDef_80 (γ⁻¹).1 := by
    rw [hact, ((hQ _ hα).2 τ hτ).2.1, matrix_linear_eq_lem_7458,
      Matrix.inv_eq_right_inv (by rw [← matrix_eq_lem_2440, matrix_linear_eq_lem_11938, matrix_eq_lem_1262])]
  refine ⟨hcx, ?_⟩
  rw [matrixMatrixDef_250, matrixMatrixDef_250, hcx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_linear_eq_lem_8722]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

private lemma matrix_linear_eq_lem_112 (G H Q Z : AbelianHeightsNs14 g ℝ) (hHG : H * G = 1) :
    ((G * Z * H)ᵀ * (Hᵀ * Q * H) * (G * Z * H) * (G * Q⁻¹ * Gᵀ)).trace =
      (Z * (Q⁻¹ * Zᵀ * Q)).trace := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : AbelianHeightsNs14 g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have h_step_hyp_7694 : ∀ X : AbelianHeightsNs14 g ℝ, H * (G * X) = X := fun X => by rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT', h_step_hyp_7694]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]
  rw [show Zᵀ * (Q * (Z * Q⁻¹)) = (Zᵀ * Q) * (Z * Q⁻¹) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma matrix_linear_eq_lem_2056 (G H Q Z : AbelianHeightsNs14 g ℝ) (hHG : H * G = 1) :
    G * Q⁻¹ * Gᵀ * (G * Z * H)ᵀ * (Hᵀ * Q * H) = G * (Q⁻¹ * Zᵀ * Q) * H := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : AbelianHeightsNs14 g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT']

theorem matrix_linear_mem_lem_1972 : IsAbsLtPred10 := by
  intro g c 𝔩 τ₀ hc hN
  classical
  have h_step_hyp_15398 : τ₀ ∈ absDef_314 g := hN.1
  obtain ⟨-, -, ⟨N, h_eq_hyp_1110⟩, -, ⟨A₀, hA₀, hcomm⟩, -⟩ := matrix_linear_eq_lem_1458 g 𝔩 τ₀ hN
  obtain ⟨-, -, -, h_le_hyp_5664, -⟩ := abs_mem_lem_390 g
  obtain ⟨𝔷, -, h_step_hyp_1762⟩ := h_le_hyp_5664 (𝔩 : Set (AbelianHeightsNs14 g ℚ))
  obtain ⟨F₀, h_step_hyp_49102, h_step_hyp_42208⟩ := submodule_le_lem_186 𝔷
  have h_mem_hyp_1410 : ∀ B ∈ 𝔩, toR B ∈ matrixLinearDef_666 𝔩 := fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩
  have h_step_hyp_60468 : ∀ Y : AbelianHeightsNs14 g ℝ, (∀ B ∈ 𝔩, Y * toR B = toR B * Y) →
      ∃ b : (↑(F₀ : Set (AbelianHeightsNs14 g ℤ))) → ℝ, ∑ i, b i • matrixMatrixDef_80 i.1 = Y := fun Y hY =>
    (Fintype.mem_span_image_iff_exists_fun ℝ).1 (h_step_hyp_42208 ((h_step_hyp_1762 Y).2 hY))
  have h_mem_hyp_3850 : ∀ z ∈ F₀, ∀ B ∈ 𝔩, matrixMatrixDef_80 z * toR B = toR B * matrixMatrixDef_80 z := fun z hz =>
    (h_step_hyp_1762 _).1 (h_step_hyp_49102 z hz)
  obtain ⟨a, ha⟩ := h_step_hyp_60468 (artinGaloisDef_132 τ₀ - A₀) fun B hB => (hcomm _ (h_mem_hyp_1410 B hB)).1
  let adj : AbelianHeightsNs14 g ℤ → AbelianHeightsNs14 g ℝ := fun z => (matrixMatrixDef_250 τ₀)⁻¹ * (matrixMatrixDef_80 z)ᵀ * matrixMatrixDef_250 τ₀
  let ν : ℝ := 1 + ∑ z ∈ F₀, |(matrixMatrixDef_80 z * adj z).trace|
  have hν : 0 < ν := by positivity
  have h_sum_hyp_166 : ∀ z ∈ F₀, (matrixMatrixDef_80 z * adj z).trace ≤ ν := fun z hz =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |(matrixMatrixDef_80 z * adj z).trace|)
      (fun _ _ => abs_nonneg _) hz).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨c', hc', val_fld_1558⟩ := combinatorics_graph_eq_lem_1990 g c hc
  obtain ⟨C, hC⟩ := matrix_linear_eq_lem_1390 (artinGaloisDef_1040 g) c' hc'
  let K : ℤ := ⌈C * ν⌉
  let E : Set ((↑(F₀ : Set (AbelianHeightsNs14 g ℤ))) → AbelianHeightsNs14 g ℤ) :=
    Set.pi Set.univ fun _ => {M | ∀ p q, M p q ∈ Set.Icc (-K) K}
  have hE : E.Finite := by
    refine Set.Finite.pi fun _ => ?_
    exact (Set.Finite.pi (t := fun _ : artinGaloisDef_1040 g => Set.pi Set.univ fun _ : artinGaloisDef_1040 g => Set.Icc (-K) K)
      fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset fun M hM p _ q _ => hM p q
  let CoreArithmeticNs2910 : ((↑(F₀ : Set (AbelianHeightsNs14 g ℤ))) → AbelianHeightsNs14 g ℤ) → AbelianHeightsNs14 g ℝ := fun e => ∑ i, a i • matrixMatrixDef_80 (e i)
  let coreArithmeticDef_378 : Lie g × AbelianHeightsNs14 g ℝ → Set (ArtinGaloisNs1088 g) := fun p => {σ ∈ absDef_314 g | artinGaloisDef_132 σ - p.2 ∈ matrixLinearDef_666 p.1}
  refine (((matrix_linear_eq_lem_3508 g c N hc).prod (hE.image CoreArithmeticNs2910)).image coreArithmeticDef_378).subset ?_
  rintro _ ⟨⟨γ, rfl⟩, _, ⟨τ, h_step_hyp_56442, rfl⟩, hσ⟩
  have hτ : τ ∈ absDef_314 g := h_step_hyp_56442.1
  obtain ⟨hact, mvpoly_poly_submodule_exists_lem_6, -, -⟩ := abelian_heights_eq_lem_1568 g
  have hα : combinatoricsGraphDef_32 γ.1 ∈ symplecticGroup (Fin g) ℚ := (mvpoly_poly_submodule_exists_lem_6 γ).1
  have hGH : matrixMatrixDef_80 γ.1 * matrixMatrixDef_80 (γ⁻¹).1 = 1 := by rw [← matrix_eq_lem_2440, matrix_linear_eq_lem_11938, matrix_eq_lem_1262]
  have hHG : matrixMatrixDef_80 (γ⁻¹).1 * matrixMatrixDef_80 γ.1 = 1 := by rw [← matrix_eq_lem_2440, matrix_linear_exists_lem_144, matrix_eq_lem_1262]
  have h_step_hyp_37928 : (combinatoricsGraphDef_32 γ.1)⁻¹ = combinatoricsGraphDef_32 (γ⁻¹).1 :=
    Matrix.inv_eq_right_inv (by rw [← matrix_eq_lem_772, matrix_linear_eq_lem_11938, matrix_eq_lem_1702])
  obtain ⟨h_step_hyp_47008, -, h_step_hyp_54752⟩ := det_eq_lem_296 g (combinatoricsGraphDef_32 γ.1) hα
  obtain ⟨h_step_hyp_27536, h_mem_hyp_1386⟩ := h_step_hyp_47008 𝔩
  obtain ⟨-, h_step_hyp_35804, h_step_hyp_51574⟩ := h_step_hyp_54752 𝔩 h_step_hyp_27536 h_mem_hyp_1386
  have hconj : ∀ Y ∈ matrixLinearDef_666 𝔩, matrixMatrixDef_80 γ.1 * Y * matrixMatrixDef_80 (γ⁻¹).1 ∈ matrixLinearDef_666 h_step_hyp_27536 := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨B, hB, rfl⟩
      have h1 : combinatoricsGraphDef_32 γ.1 * B * (combinatoricsGraphDef_32 γ.1)⁻¹ ∈ h_step_hyp_27536 := (h_mem_hyp_1386 B).1 hB
      have h2 : toR (combinatoricsGraphDef_32 γ.1 * B * (combinatoricsGraphDef_32 γ.1)⁻¹) = matrixMatrixDef_80 γ.1 * toR B * matrixMatrixDef_80 (γ⁻¹).1 := by
        rw [matrix_eq_lem_766, matrix_eq_lem_766, h_step_hyp_37928, matrix_linear_eq_lem_7458, matrix_linear_eq_lem_7458]
      show matrixMatrixDef_80 γ.1 * toR B * matrixMatrixDef_80 (γ⁻¹).1 ∈ matrixLinearDef_666 h_step_hyp_27536
      rw [← h2]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, Matrix.add_mul]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ r hx
  have h_step_hyp_53680 : ArtinGaloisNs1668 𝔩 τ := ((matrix_linear_mem_lem_1424 g 𝔩 τ₀ hN).2.1 τ h_step_hyp_56442).1
  obtain ⟨-, h_step_hyp_53766⟩ := matrix_linear_eq_lem_3002 γ τ hτ
  have diff_det_eq_of_matrix_lem_6 : (matrixMatrixDef_250 τ).det = 1 := ((matrix_linear_eq_lem_7998 g).1 τ hτ).2.2.2.1
  have h_matrix_eq_hyp_12 : (matrixMatrixDef_250 τ)⁻¹ * matrixMatrixDef_250 τ = 1 := Matrix.nonsing_inv_mul _ (by rw [diff_det_eq_of_matrix_lem_6]; exact isUnit_one)
  have h_eq_hyp_1586 : (matrixMatrixDef_250 (arithmeticAction γ.1 τ))⁻¹ = matrixMatrixDef_80 γ.1 * (matrixMatrixDef_250 τ)⁻¹ * (matrixMatrixDef_80 γ.1)ᵀ := by
    rw [h_step_hyp_53766]
    refine Matrix.inv_eq_left_inv ?_
    have hT : (matrixMatrixDef_80 γ.1)ᵀ * (matrixMatrixDef_80 (γ⁻¹).1)ᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matrixMatrixDef_80 γ.1)ᵀ, hT, Matrix.one_mul, ← Matrix.mul_assoc (matrixMatrixDef_250 τ)⁻¹, h_matrix_eq_hyp_12,
      Matrix.one_mul, hGH]
  have val_fld_3424 : ∀ i : (↑(F₀ : Set (AbelianHeightsNs14 g ℤ))),
      (∀ B ∈ 𝔩, adj i.1 * toR B = toR B * adj i.1) ∧ (matrixMatrixDef_250 τ)⁻¹ * (matrixMatrixDef_80 i.1)ᵀ * matrixMatrixDef_250 τ = adj i.1 :=
    fun i => by
      obtain ⟨h1, h2⟩ := matrix_linear_eq_lem_3324 g 𝔩 τ₀ (matrixMatrixDef_80 i.1) hN (h_mem_hyp_3850 i.1 i.2)
      exact ⟨h1, h2 τ h_step_hyp_56442⟩
  let 𝒜 : Set (AbelianHeightsNs14 g ℤ) := Set.range fun i : (↑(F₀ : Set (AbelianHeightsNs14 g ℤ))) => γ.1 * i.1 * (γ⁻¹).1
  have h_step_hyp_31780 : ∀ z : AbelianHeightsNs14 g ℤ, matrixMatrixDef_80 (γ.1 * z * (γ⁻¹).1) = matrixMatrixDef_80 γ.1 * matrixMatrixDef_80 z * matrixMatrixDef_80 (γ⁻¹).1 :=
    fun z => by rw [matrix_eq_lem_2440, matrix_eq_lem_2440]
  have matrix_linear_mem_lem_1702 : ∀ A ∈ 𝒜, ((matrixMatrixDef_80 A)ᵀ * matrixMatrixDef_250 (arithmeticAction γ.1 τ) * matrixMatrixDef_80 A * (matrixMatrixDef_250 (arithmeticAction γ.1 τ))⁻¹).trace ≤ ν := by
    rintro _ ⟨i, rfl⟩
    rw [h_eq_hyp_1586, h_step_hyp_53766, h_step_hyp_31780, matrix_linear_eq_lem_112 _ _ _ _ hHG, (val_fld_3424 i).2]
    exact h_sum_hyp_166 i.1 i.2
  have hadj : ∀ A ∈ 𝒜, (matrixMatrixDef_250 (arithmeticAction γ.1 τ))⁻¹ * (matrixMatrixDef_80 A)ᵀ * matrixMatrixDef_250 (arithmeticAction γ.1 τ) ∈
      Submodule.span ℝ (matrixMatrixDef_80 '' 𝒜) := by
    rintro _ ⟨i, rfl⟩
    rw [h_eq_hyp_1586, h_step_hyp_53766, h_step_hyp_31780, matrix_linear_eq_lem_2056 _ _ _ _ hHG, (val_fld_3424 i).2]
    obtain ⟨b, hb⟩ := h_step_hyp_60468 (adj i.1) (val_fld_3424 i).1
    rw [← hb, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← h_step_hyp_31780]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨(h_step_hyp_27536, CoreArithmeticNs2910 fun i => γ.1 * i.1 * (γ⁻¹).1), ⟨⟨h_step_hyp_35804 γ rfl N h_eq_hyp_1110, arithmeticAction γ.1 τ, hσ, ?_⟩,
    _, ?_, rfl⟩, ?_⟩
  · rw [hact]; exact (h_step_hyp_51574 τ hτ).1 h_step_hyp_53680
  · intro i _ p q
    have supp_coeff_le_of_mvpoly_poly_lem_80 := hC (matrixMatrixDef_250 (arithmeticAction γ.1 τ)) _ ν 𝒜 (val_fld_1558 _ hσ).1 hν matrix_linear_mem_lem_1702 _ ⟨i, rfl⟩ (hadj _ ⟨i, rfl⟩) p q
    have h := abs_le.1 (supp_coeff_le_of_mvpoly_poly_lem_80.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have hW : CoreArithmeticNs2910 (fun i => γ.1 * i.1 * (γ⁻¹).1) = matrixMatrixDef_80 γ.1 * (artinGaloisDef_132 τ₀ - A₀) * matrixMatrixDef_80 (γ⁻¹).1 := by
      simp only [CoreArithmeticNs2910, ← ha, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h_step_hyp_31780]
    have h_step_hyp_6472 : arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ = submoduleAbsDef h_step_hyp_27536 (artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) τ₀) := by
      rw [← (h_step_hyp_51574 τ₀ h_step_hyp_15398).2.2.2.1]
      exact Set.image_congr fun x _ => hact _ _
    obtain ⟨h_step_hyp_32954, -⟩ := matrix_linear_eq_lem_3002 γ τ₀ h_step_hyp_15398
    have h_step_hyp_8428 : artinGaloisDef_132 (artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) τ₀) = matrixMatrixDef_80 γ.1 * artinGaloisDef_132 τ₀ * matrixMatrixDef_80 (γ⁻¹).1 := by
      rw [← hact]; exact h_step_hyp_32954
    have hA' := hconj A₀ hA₀
    rw [h_step_hyp_6472]
    ext σ'
    simp only [coreArithmeticDef_378, submoduleAbsDef, Set.mem_ofPred_eq, hW, h_step_hyp_8428]
    have hsplit : artinGaloisDef_132 σ' - matrixMatrixDef_80 γ.1 * (artinGaloisDef_132 τ₀ - A₀) * matrixMatrixDef_80 (γ⁻¹).1 =
        (artinGaloisDef_132 σ' - matrixMatrixDef_80 γ.1 * artinGaloisDef_132 τ₀ * matrixMatrixDef_80 (γ⁻¹).1) + matrixMatrixDef_80 γ.1 * A₀ * matrixMatrixDef_80 (γ⁻¹).1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa using (matrixLinearDef_666 h_step_hyp_27536).sub_mem h2 hA'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (matrixLinearDef_666 h_step_hyp_27536).add_mem h2 hA'⟩

end MatrixLinearNs2372
