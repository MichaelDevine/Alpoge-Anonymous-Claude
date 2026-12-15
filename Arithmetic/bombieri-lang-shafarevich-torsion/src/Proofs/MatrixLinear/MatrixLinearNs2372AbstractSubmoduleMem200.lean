import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma submodule_mem_lem_200 {𝔩 : Lie g} {A : AbelianHeightsNs14 g ℚ} (h : A ∈ 𝔩) : toR A ∈ matrixLinearDef_666 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma matrix_lt_lem_72 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
  unfold Matrix.J
  rw [Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]

private lemma matrix_linear_eq_lem_6466 {A : AbelianHeightsNs14 g ℚ} (h : PolynomialRingsNs660 A) : PolynomialRingsNs660 (toR A) := by
  have e := congrArg (Rat.castHom ℝ).mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, transpose_map] at e
  unfold PolynomialRingsNs660 toR
  rw [← matrix_lt_lem_72]
  exact e

private lemma submodule_abs_eq_lem_20 {𝔩 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔩) : ∀ Y ∈ matrixLinearDef_666 𝔩, PolynomialRingsNs660 Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact matrix_linear_eq_lem_6466 (h A hA)
  | zero => simp [PolynomialRingsNs660]
  | add x y _ _ hx hy =>
    unfold PolynomialRingsNs660 at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold PolynomialRingsNs660 at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma matrix_linear_mem_lem_194 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ) :
    ∀ Y ∈ matrixLinearDef_666 𝔩, artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hx

private lemma matrix_linear_mem_lem_2274 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ) :
    ∀ Y ∈ matrixLinearDef_666 𝔩, artinGaloisDef_132 τ * Y * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩 := by
  intro Y hY
  have matrix_eq_zero_lem_168 : artinGaloisDef_132 τ * artinGaloisDef_132 τ = -1 := ((matrix_linear_eq_lem_7998 g).1 τ h.1).1
  have e : artinGaloisDef_132 τ * Y * artinGaloisDef_132 τ = -Y - (1 / 2 : ℝ) •
      (artinGaloisDef_132 τ * (artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ) - (artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ) * artinGaloisDef_132 τ) := by
    have e1 : artinGaloisDef_132 τ * (artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ) - (artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ) * artinGaloisDef_132 τ =
        (artinGaloisDef_132 τ * artinGaloisDef_132 τ) * Y - (2 : ℝ) • (artinGaloisDef_132 τ * Y * artinGaloisDef_132 τ) + Y * (artinGaloisDef_132 τ * artinGaloisDef_132 τ) := by
      simp only [mul_sub, sub_mul, mul_assoc, two_smul]
      abel
    rw [e1, matrix_eq_zero_lem_168, neg_one_mul, mul_neg_one]
    module
  rw [e]
  exact sub_mem (neg_mem hY) (Submodule.smul_mem _ _ (matrix_linear_mem_lem_194 h _ (matrix_linear_mem_lem_194 h Y hY)))

private lemma matrix_linear_lt_of_matrix_lem_16 {n : Type} [Fintype n] [DecidableEq n]
    {P Q Y : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hY : Y ≠ 0) :
    0 < (Y * P * Yᵀ * Q).trace := by
  obtain ⟨C, hC, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hP.isStrictlyPositive
  obtain ⟨B, hB, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hQ.isStrictlyPositive
  have hX : B * Y * star C ≠ 0 := by
    intro h0
    rw [hC.star.mul_left_eq_zero, hB.mul_right_eq_zero] at h0
    exact hY h0
  have e : (Y * (star C * C) * Yᵀ * (star B * B)).trace =
      ((B * Y * star C) * (B * Y * star C)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, star_star, star_eq_conjTranspose Y,
      conjTranspose_eq_transpose_of_trivial]
    rw [show Y * (star C * C) * Yᵀ * (star B * B) = (Y * star C * C * Yᵀ * star B) * B by
      simp only [mul_assoc], trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  exact lt_of_le_of_ne (posSemidef_self_mul_conjTranspose _).trace_nonneg
    (Ne.symm fun h0 => hX (trace_mul_conjTranspose_self_eq_zero_iff.mp h0))

private lemma matrix_linear_lt_lem_270 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {Y : AbelianHeightsNs14 g ℝ} (hY : PolynomialRingsNs660 Y)
    (h0 : Y ≠ 0) : 0 < (Y * (artinGaloisDef_132 τ * Y * artinGaloisDef_132 τ)).trace := by
  obtain ⟨h_le_hyp_4674, -, hq, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ hτ
  have h_lt_hyp_1466 : J (Fin g) ℝ * J (Fin g) ℝ = -1 := J_squared _ _
  have hsym : J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ) = Y := by
    rw [eq_neg_of_add_eq_zero_left hY, mul_neg, ← mul_assoc, h_lt_hyp_1466]
    simp
  have h_ideal_hyp_104 : matrixMatrixDef_250 τ * (-(artinGaloisDef_132 τ * J (Fin g) ℝ)) = 1 := by
    rw [matrixMatrixDef_250, neg_mul_neg, mul_assoc, ← mul_assoc (artinGaloisDef_132 τ), h_le_hyp_4674, neg_one_mul, mul_neg, h_lt_hyp_1466, neg_neg]
  have hP : (matrixMatrixDef_250 τ)⁻¹ = -(artinGaloisDef_132 τ * J (Fin g) ℝ) := inv_eq_right_inv h_ideal_hyp_104
  have h_lt_hyp_200 := hq.inv
  rw [hP] at h_lt_hyp_200
  have e : Y * (-(artinGaloisDef_132 τ * J (Fin g) ℝ)) * Yᵀ * matrixMatrixDef_250 τ =
      Y * (artinGaloisDef_132 τ * (J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ)) * artinGaloisDef_132 τ) := by
    simp only [matrixMatrixDef_250, mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [hsym] at e
  rw [← e]
  exact matrix_linear_lt_of_matrix_lem_16 h_lt_hyp_200 hq h0

private lemma matrix_linear_eq_zero_lem_546 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ) :
    ∀ Y ∈ matrixLinearDef_666 𝔩, (∀ Z ∈ matrixLinearDef_666 𝔩, (Y * Z).trace = 0) → Y = 0 := by
  intro Y hY IsConvexMeasureExistsPred82
  by_contra h0
  have hpos := matrix_linear_lt_lem_270 h.1 (submodule_abs_eq_lem_20 h.2.1 Y hY) h0
  rw [IsConvexMeasureExistsPred82 _ (matrix_linear_mem_lem_2274 h Y hY)] at hpos
  exact lt_irrefl _ hpos

private lemma matrix_linear_eq_zero_lem_848 (M : AbelianHeightsNs14 g ℚ) : (toR M).trace = (M.trace : ℝ) := by
  simp [toR, trace, Rat.cast_sum]

private lemma matrix_linear_eq_zero_lem_1578 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ) :
    ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0 := by
  intro A hA hB
  have IsConvexMeasureExistsPred82 : ∀ Z ∈ matrixLinearDef_666 𝔩, (toR A * Z).trace = 0 := by
    intro Z IsConvexMeasureExistsPred82
    induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB', rfl⟩ := hx
      have e : toR A * toR B = toR (A * B) := (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      show (toR A * toR B).trace = 0
      rw [e, matrix_linear_eq_zero_lem_848, hB B hB', Rat.cast_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  have h0 := matrix_linear_eq_zero_lem_546 h _ (submodule_mem_lem_200 hA) IsConvexMeasureExistsPred82
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private def IsSubmoduleExistsPred30 (𝔩 : Lie g) : 𝔩.toSubmodule →ₗ[ℚ] Module.Dual ℚ 𝔩.toSubmodule :=
  LinearMap.mk₂ ℚ (fun A B : 𝔩.toSubmodule => ((A : AbelianHeightsNs14 g ℚ) * B).trace)
    (fun A A' B => by simp [add_mul, trace_add]) (fun c A B => by simp [trace_smul])
    (fun A B B' => by simp [mul_add, trace_add]) (fun c A B => by simp [trace_smul])

private lemma matrix_linear_exists_lem_226 {𝔩 : Lie g} (hnd : ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0)
    (X : AbelianHeightsNs14 g ℚ) : ∃ P ∈ 𝔩, ∀ Y ∈ 𝔩, ((X - P) * Y).trace = 0 := by
  have hinj : Function.Injective (IsSubmoduleExistsPred30 𝔩) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    exact Subtype.ext (hnd A A.2 fun B hB => by
      simpa [IsSubmoduleExistsPred30] using LinearMap.congr_fun hA ⟨B, hB⟩)
  have hsurj : Function.Surjective (IsSubmoduleExistsPred30 𝔩) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  let f : Module.Dual ℚ 𝔩.toSubmodule :=
    { toFun := fun B => (X * B).trace
      map_add' := fun B B' => by simp [mul_add, trace_add]
      map_smul' := fun c B => by simp [trace_smul] }
  obtain ⟨P, hP⟩ := hsurj f
  refine ⟨P, P.2, fun Y hY => ?_⟩
  have h := LinearMap.congr_fun hP ⟨Y, hY⟩
  simp only [IsSubmoduleExistsPred30, LinearMap.mk₂_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [sub_mul, trace_sub, h, sub_self]

private lemma core_arithmetic_lt_lem_402 {ι : Type} [Fintype ι] (P : ι → AbelianHeightsNs14 g ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ B : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 B = (N : ℚ) • P k := by
  classical
  refine ⟨∏ k, ∏ i, ∏ j, (P k i j).den,
    Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      (P k i j).den_pos, fun k => ?_⟩
  set N := ∏ k, ∏ i, ∏ j, (P k i j).den
  have hd : ∀ i j, (P k i j).den ∣ N := fun i j =>
    (Finset.dvd_prod_of_mem (fun j => (P k i j).den) (Finset.mem_univ j)).trans
      ((Finset.dvd_prod_of_mem (fun i => ∏ j, (P k i j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ i, ∏ j, (P k i j).den) (Finset.mem_univ k)))
  refine ⟨Matrix.of fun i j => ((N / (P k i j).den : ℕ) : ℤ) * (P k i j).num, ?_⟩
  ext i j
  simp only [combinatoricsGraphDef_32, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]
  rw [Nat.cast_div (hd i j) (by exact_mod_cast (P k i j).den_nz)]
  conv_rhs => rw [← Rat.num_div_den (P k i j)]
  ring

private lemma matrix_linear_eq_lem_11098 {𝔩 : Lie g} {N : ℕ} (hN : 0 < N) (B : artinGaloisDef_1040 g × artinGaloisDef_1040 g → AbelianHeightsNs14 g ℤ)
    (hB : ∀ q, combinatoricsGraphDef_32 (B q) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩,
      (((N : ℚ) • combinatoricsGraphDef_32 (single q.1 q.2 1) - combinatoricsGraphDef_32 (B q)) * Y).trace = 0) :
    MatrixLinearNs80 𝔩 N (fun p q => B q p.1 p.2) := by
  classical
  refine ⟨hN, fun A => ?_⟩
  have happ : combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 (fun p q => B q p.1 p.2) A) = ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, (A q.1 q.2 : ℚ) • combinatoricsGraphDef_32 (B q) := by
    ext i j
    simp [matrix_linear_exists_lem_20, combinatoricsGraphDef_32, Matrix.sum_apply, mul_comm]
  have hA : combinatoricsGraphDef_32 A = ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, (A q.1 q.2 : ℚ) • combinatoricsGraphDef_32 (single q.1 q.2 1) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [combinatoricsGraphDef_32]
    · rintro q - hq
      have coeff_ne_zero_of_val_lem : ¬(q.1 = i ∧ q.2 = j) := fun h => hq (Prod.ext h.1 h.2)
      simp [combinatoricsGraphDef_32, coeff_ne_zero_of_val_lem]
    · simp
  refine ⟨happ ▸ sum_mem fun q _ => 𝔩.smul_mem _ (hB q).1, fun Y hY => ?_⟩
  have e : (N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 (fun p q => B q p.1 p.2) A) =
      ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, (A q.1 q.2 : ℚ) • ((N : ℚ) • combinatoricsGraphDef_32 (single q.1 q.2 1) - combinatoricsGraphDef_32 (B q)) := by
    rw [happ, hA, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [smul_sub, smul_comm]
  rw [e, Finset.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun q _ => by rw [smul_mul_assoc, trace_smul, (hB q).2 Y hY, smul_zero]

private lemma matrix_eq_of_sum_lem {R : Type} [CommRing R] (w : PlacedSiteTensor g R) (Y : AbelianHeightsNs14 g R) :
    matrix_linear_exists_lem_20 w Y = ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, Y q.1 q.2 • Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp [matrix_linear_exists_lem_20, Matrix.sum_apply, mul_comm]

private lemma matrix_linear_eq_lem_8856 {R : Type} [CommRing R] (w : PlacedSiteTensor g R) (q : artinGaloisDef_1040 g × artinGaloisDef_1040 g) :
    matrix_linear_exists_lem_20 w (single q.1 q.2 1) = Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp only [matrix_linear_exists_lem_20, of_apply, single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff.2 fun h => absurd (Prod.ext h.1 h.2).symm hb, mul_zero]
  · simp

private lemma matrix_linear_prop_of_sum_lem_28 {R : Type} [CommRing R] (Y : AbelianHeightsNs14 g R) :
    Y = ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, Y q.1 q.2 • single q.1 q.2 (1 : R) := by
  ext i j
  simp [Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and]

private lemma matrix_linear_eq_lem_7458 (M : AbelianHeightsNs14 g ℤ) : toR (combinatoricsGraphDef_32 M) = M.map (Int.cast : ℤ → ℝ) := by
  ext
  simp [toR, combinatoricsGraphDef_32]

private lemma matrix_eq_lem_766 (M M' : AbelianHeightsNs14 g ℚ) : toR (M * M') = toR M * toR M' :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma matrix_linear_mem_lem_2142 {𝔩 : Lie g} {N : ℕ} {v : PlacedSiteTensor g ℤ} (core_arithmetic_eq_lem_15176 : MatrixLinearNs80 𝔩 N v) (Y : AbelianHeightsNs14 g ℝ) :
    matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) Y ∈ matrixLinearDef_666 𝔩 := by
  rw [matrix_eq_of_sum_lem]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  have h := submodule_mem_lem_200 (core_arithmetic_eq_lem_15176.2 (single q.1 q.2 1)).1
  rw [matrix_linear_eq_lem_7458, matrix_linear_eq_lem_8856] at h
  convert h using 1
  ext i j
  simp

private lemma matrix_linear_eq_zero_lem_1564 {𝔩 : Lie g} {N : ℕ} {v : PlacedSiteTensor g ℤ} (core_arithmetic_eq_lem_15176 : MatrixLinearNs80 𝔩 N v) (Y : AbelianHeightsNs14 g ℝ) :
    ∀ Z ∈ matrixLinearDef_666 𝔩, (((N : ℝ) • Y - matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) Y) * Z).trace = 0 := by
  intro Z IsConvexMeasureExistsPred82
  induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    show (((N : ℝ) • Y - matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) Y) * toR B).trace = 0
    have h_le_hyp_866 : ∀ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g,
        toR ((N : ℚ) • combinatoricsGraphDef_32 (single q.1 q.2 1) - combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v (single q.1 q.2 1))) =
          (N : ℝ) • single q.1 q.2 1 - Matrix.of fun i j => (v.map (Int.cast : ℤ → ℝ)) (i, j) q := by
      intro q
      rw [matrix_linear_eq_lem_8856]
      ext i j
      simp only [toR, combinatoricsGraphDef_32, map_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, of_apply]
      split_ifs <;> simp
    have key : (N : ℝ) • Y - matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) Y = ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, Y q.1 q.2 •
        toR ((N : ℚ) • combinatoricsGraphDef_32 (single q.1 q.2 1) - combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v (single q.1 q.2 1))) := by
      rw [matrix_eq_of_sum_lem]
      conv_lhs => arg 1; arg 2; rw [matrix_linear_prop_of_sum_lem_28 Y]
      simp only [h_le_hyp_866, Finset.smul_sum, smul_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_comm]
    rw [key, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_mul_assoc, trace_smul, ← matrix_eq_lem_766, matrix_linear_eq_zero_lem_848, (core_arithmetic_eq_lem_15176.2 (single q.1 q.2 1)).2 B hB]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

private lemma matrix_linear_eq_lem_11268 (A B C : AbelianHeightsNs14 g ℝ) :
    ((A * B - B * A) * C).trace = -(B * (A * C - C * A)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle B C A]
  ring

private lemma matrix_linear_eq_lem_4212 (A B C : AbelianHeightsNs14 g ℝ) :
    ((A * B - B * A) * C).trace = (A * (B * C - C * B)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle A C B]

section Abstract
variable {R : Submodule ℝ (AbelianHeightsNs14 g ℝ)} (hnd : ∀ Y ∈ R, (∀ Z ∈ R, (Y * Z).trace = 0) → Y = 0)
  {N : ℝ} {e : AbelianHeightsNs14 g ℝ → AbelianHeightsNs14 g ℝ} (hmem : ∀ Y, e Y ∈ R)
  (h_step_hyp_7524 : ∀ Y, ∀ Z ∈ R, ((N • Y - e Y) * Z).trace = 0)
include hnd hmem h_step_hyp_7524

private lemma matrix_linear_ne_zero_lem_296 (Y : AbelianHeightsNs14 g ℝ) (hY : Y ∈ R) : e Y = N • Y :=
  (sub_eq_zero.mp (hnd _ (R.sub_mem (R.smul_mem N hY) (hmem Y)) (h_step_hyp_7524 Y))).symm

omit hnd in
private lemma matrix_linear_eq_lem_14092 (hN : N ≠ 0) (Y Z : AbelianHeightsNs14 g ℝ) : (e Y * Z).trace = (Y * e Z).trace := by
  have h1 := h_step_hyp_7524 Z (e Y) (hmem Y)
  have h2 := h_step_hyp_7524 Y (e Z) (hmem Z)
  rw [trace_mul_comm] at h1 h2
  rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, smul_eq_mul, sub_eq_zero] at h1 h2
  apply mul_left_cancel₀ hN
  rw [h1, trace_mul_comm Y, h2, trace_mul_comm]

private lemma matrix_linear_eq_lem_7980 {J : AbelianHeightsNs14 g ℝ} (matrix_eq_zero_lem_168 : ∀ Y ∈ R, J * Y - Y * J ∈ R) (Y : AbelianHeightsNs14 g ℝ) :
    e (J * Y - Y * J) = J * e Y - e Y * J := by
  have hD : e (J * Y - Y * J) - (J * e Y - e Y * J) ∈ R := R.sub_mem (hmem _) (matrix_eq_zero_lem_168 _ (hmem Y))
  refine sub_eq_zero.mp (hnd _ hD fun Z IsConvexMeasureExistsPred82 => ?_)
  have a1 := h_step_hyp_7524 (J * Y - Y * J) Z IsConvexMeasureExistsPred82
  have a2 := h_step_hyp_7524 Y _ (matrix_eq_zero_lem_168 Z IsConvexMeasureExistsPred82)
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, smul_eq_mul, sub_eq_zero] at a1 a2
  rw [sub_mul, trace_sub, ← a1, matrix_linear_eq_lem_11268 J Y Z, matrix_linear_eq_lem_11268 J (e Y) Z, ← a2]
  ring

private lemma matrix_linear_eq_zero_lem_1438 (hN : N ≠ 0) (h_step_hyp_47926 : ∀ Y ∈ R, ∀ Z ∈ R, Y * Z - Z * Y ∈ R)
    {J : AbelianHeightsNs14 g ℝ} (matrix_eq_zero_lem_168 : ∀ Y ∈ R, J * Y - Y * J ∈ R) :
    ∀ Y ∈ R, (J - N⁻¹ • e J) * Y = Y * (J - N⁻¹ • e J) ∧ ((J - N⁻¹ • e J) * Y).trace = 0 := by
  have hW : J - N⁻¹ • e J = N⁻¹ • (N • J - e J) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have h_mem_hyp_1368 : ∀ Z ∈ R, ((J - N⁻¹ • e J) * Z).trace = 0 := by
    intro Z IsConvexMeasureExistsPred82
    rw [hW, smul_mul_assoc, trace_smul, h_step_hyp_7524 J Z IsConvexMeasureExistsPred82, smul_zero]
  have hA : N⁻¹ • e J ∈ R := R.smul_mem _ (hmem J)
  intro Y hY
  refine ⟨sub_eq_zero.mp (hnd _ ?_ fun Z IsConvexMeasureExistsPred82 => ?_), h_mem_hyp_1368 Y hY⟩
  · have : (J - N⁻¹ • e J) * Y - Y * (J - N⁻¹ • e J) =
        (J * Y - Y * J) - (N⁻¹ • e J * Y - Y * (N⁻¹ • e J)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [this]
    exact R.sub_mem (matrix_eq_zero_lem_168 Y hY) (h_step_hyp_47926 _ hA Y hY)
  · rw [matrix_linear_eq_lem_4212]
    exact h_mem_hyp_1368 _ (h_step_hyp_47926 Y hY Z IsConvexMeasureExistsPred82)

end Abstract

theorem matrix_linear_eq_lem_1458 : MatrixLinearNs992 := by
  intro g 𝔩 τ h
  have hnd := matrix_linear_eq_zero_lem_546 h
  have h_step_hyp_47926 : ∀ Y ∈ matrixLinearDef_666 𝔩, ∀ Z ∈ matrixLinearDef_666 𝔩, Y * Z - Z * Y ∈ matrixLinearDef_666 𝔩 := ((artin_galois_eq_lem_5302 g).2.2 𝔩).2.2.1
  have hiff : ∀ N, SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N ↔ ∃ v, MatrixLinearNs80 𝔩 N v := by
    intro N
    constructor
    · rintro ⟨hN, hD⟩
      choose B hB using fun q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => hD (single q.1 q.2 1)
      exact ⟨_, matrix_linear_eq_lem_11098 hN B fun q => ⟨(hB q).1, (hB q).2⟩⟩
    · rintro ⟨v, hN, core_arithmetic_eq_lem_15176⟩
      exact ⟨hN, fun A => ⟨matrix_linear_exists_lem_20 v A, core_arithmetic_eq_lem_15176 A⟩⟩
  have hex : ∃ N, SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N := by
    choose P hP h_step_hyp_27410 using fun q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => matrix_linear_exists_lem_226 (matrix_linear_eq_zero_lem_1578 h) (single q.1 q.2 1)
    obtain ⟨N, hN, hB⟩ := core_arithmetic_lt_lem_402 P
    choose B hB using hB
    refine ⟨N, (hiff N).2 ⟨_, matrix_linear_eq_lem_11098 hN B fun q => ⟨?_, fun Y hY => ?_⟩⟩⟩
    · rw [hB q]
      exact Submodule.smul_mem _ _ (hP q)
    · have e1 : combinatoricsGraphDef_32 (single q.1 q.2 (1 : ℤ)) = single q.1 q.2 1 := by
        ext i j
        simp only [combinatoricsGraphDef_32, map_apply, single_apply]
        split_ifs <;> simp
      rw [hB q, e1, ← smul_sub, smul_mul_assoc, trace_smul, h_step_hyp_27410 q Y hY, smul_zero]
  obtain ⟨N₀, hN₀⟩ := hex
  obtain ⟨v₀, hv₀⟩ := (hiff N₀).1 hN₀
  have h_ne_zero_hyp_1762 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hv₀.1.ne'
  refine ⟨matrix_linear_mem_lem_2274 h, hnd, ⟨N₀, hN₀⟩, hiff,
    ⟨(N₀ : ℝ)⁻¹ • matrix_linear_exists_lem_20 (v₀.map (Int.cast : ℤ → ℝ)) (artinGaloisDef_132 τ),
      Submodule.smul_mem _ _ (matrix_linear_mem_lem_2142 hv₀ _),
      matrix_linear_eq_zero_lem_1438 hnd (matrix_linear_mem_lem_2142 hv₀) (matrix_linear_eq_zero_lem_1564 hv₀) h_ne_zero_hyp_1762 h_step_hyp_47926 (matrix_linear_mem_lem_194 h)⟩, ?_⟩
  intro N v core_arithmetic_eq_lem_15176
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast core_arithmetic_eq_lem_15176.1.ne'
  exact ⟨matrix_linear_mem_lem_2142 core_arithmetic_eq_lem_15176, matrix_linear_ne_zero_lem_296 hnd (matrix_linear_mem_lem_2142 core_arithmetic_eq_lem_15176) (matrix_linear_eq_zero_lem_1564 core_arithmetic_eq_lem_15176),
    matrix_linear_eq_lem_14092 (matrix_linear_mem_lem_2142 core_arithmetic_eq_lem_15176) (matrix_linear_eq_zero_lem_1564 core_arithmetic_eq_lem_15176) hN,
    matrix_linear_eq_lem_7980 hnd (matrix_linear_mem_lem_2142 core_arithmetic_eq_lem_15176) (matrix_linear_eq_zero_lem_1564 core_arithmetic_eq_lem_15176) (matrix_linear_mem_lem_194 h)⟩

end MatrixLinearNs2372
