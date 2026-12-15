module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphNs838
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem matrix_lt_lem_2 [DecidableEq ι] : matrixMatrixDef_262 ℚ (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_eq_zero_lem_2 : matrixMatrixDef_262 ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem core_arithmetic_eq_of_matrix_lem [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (s * t) = matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t :=
    Matrix.map_mul (f := Int.castRingHom ℚ)

theorem matrix_linear_eq_lem_72 (s t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (s - t) = matrixMatrixDef_262 ℚ s - matrixMatrixDef_262 ℚ t :=
    Matrix.map_sub _ Int.cast_sub s t

theorem matrix_eq_lem_968 (q : ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (q • t) = (q : ℚ) • matrixMatrixDef_262 ℚ t := by
  ext
  simp [matrixMatrixDef_262]

theorem matrix_linear_eq_of_matrix_lem_660 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    matrixMatrixDef_262 ℚ (fromCols t t') = fromCols (matrixMatrixDef_262 ℚ t) (matrixMatrixDef_262 ℚ t') := by ext i (j | j) <;> rfl

theorem matrix_linear_eq_of_matrix_lem_838 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    matrixMatrixDef_262 ℚ (fromRows t t') = fromRows (matrixMatrixDef_262 ℚ t) (matrixMatrixDef_262 ℚ t') := by ext (i | i) j <;> rfl

theorem matrix_linear_eq_of_matrix_lem_1402 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    matrixMatrixDef_262 ℚ (fromBlocks t 0 0 t') = fromBlocks (matrixMatrixDef_262 ℚ t) 0 0 (matrixMatrixDef_262 ℚ t') := by
  ext (i | i) (j | j) <;> simp [matrixMatrixDef_262]

theorem matrix_inj_lt_lem : Function.Injective (matrixMatrixDef_262 ℚ : Matrix κ ι ℤ → _) :=
    Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem matrix_lt_lem_60 (t : Matrix κ ι ℚ) : 0 < matrixProdMatrixDef_6 t := Finset.prod_pos fun p _ => (t p.1 p.2).den_pos

theorem matrix_linear_eq_of_matrix_lem_1218 (t : Matrix κ ι ℚ) : matrixMatrixDef_262 ℚ (matrixMatrixDef_140 t) = (matrixProdMatrixDef_6 t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ matrixProdMatrixDef_6 t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have e : (matrixProdMatrixDef_6 t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [matrixMatrixDef_140, matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e, Rat.num_intCast]

theorem core_arithmetic_ne_zero_lem_692 (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ matrixMatrixDef_262 ℚ u = (q : ℚ) • t :=
    ⟨matrixProdMatrixDef_6 t, matrixMatrixDef_140 t, by exact_mod_cast (matrix_lt_lem_60 t).ne', by rw [matrix_linear_eq_of_matrix_lem_1218, Int.cast_natCast]⟩

theorem matrix_exists_lem_54 (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ matrixMatrixDef_262 ℚ u = (q : ℚ) • t ∧ matrixMatrixDef_262 ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, hu⟩ := core_arithmetic_ne_zero_lem_692 t
  obtain ⟨q', u', hq', hu'⟩ := core_arithmetic_ne_zero_lem_692 t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩ <;>
    simp [matrix_eq_lem_968, hu, hu', smul_smul, mul_comm]

private theorem matrix_linear_iff_lem_1270 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {x : κ → M.W} :
    x ∈ (⊥ : M.Sub κ).1 ↔ x = 0 :=
  Submodule.mem_bot R

omit [Fintype κ] [Fintype κ'] in
private theorem core_arithmetic_iff_lem_94 {W : Type} [Zero W] {a : κ → W} {b : κ' → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

private theorem matrix_linear_eq_of_matrix_lem_1376 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {t t' : Matrix κ ι R}
    (h : arithmeticAction M.W t = arithmeticAction M.W t') (X : M.Sub ι) : X.map t = X.map t' :=
  Subtype.ext (by rw [matrix_eq_lem_12, matrix_eq_lem_12, h])

section Ring
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem matrix_linear_eq_lem_1400 (h : X ≤ tensorLiouvilleDef_10 (t - t') ⊥) {x} (hx : x ∈ X.1) : arithmeticAction M.W t x = arithmeticAction M.W t' x := by
  exact sub_eq_zero.1 <| (matrix_eq_lem_788 t t' x).symm.trans <| matrix_linear_iff_lem_1270.1 ((show X.1 ≤ _ from h) hx)

theorem matrix_linear_eq_of_zmod_lem (h : X ≤ tensorLiouvilleDef_10 (t - t') ⊥) : X.map t = X.map t' := CoreArithmeticNs170.Sub.ext fun y => by
  simp only [polynomial_rings_iff_lem_6]
  exact exists_congr fun x => and_congr_right fun hx => by rw [matrix_linear_eq_lem_1400 h hx]

theorem matrix_eq_lem_1124 (h : X ≤ tensorLiouvilleDef_10 (t - t') ⊥) : X ⊓ tensorLiouvilleDef_10 t ⊥ = X ⊓ tensorLiouvilleDef_10 t' ⊥ := CoreArithmeticNs170.Sub.ext fun x => by
  simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_1270]
  exact and_congr_right fun hx => by rw [matrix_linear_eq_lem_1400 h hx]

theorem matrix_eq_lem_1560 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.convex_measure_eq_lem_4092 X' ⊓ tensorLiouvilleDef_10 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ tensorLiouvilleDef_10 t' (X.map t) := CoreArithmeticNs170.Sub.ext fun y => by
  simp only [polynomial_rings_iff_lem_6, matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, matrix_linear_iff_lem_1270, matrix_eq_lem_122,
    matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, zero_add]
  constructor
  · rintro ⟨z, ⟨⟨hl, hr⟩, h0⟩, rfl⟩
    exact ⟨hr, _, X.1.neg_mem hl, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h0⟩
  · rintro ⟨hy, x, hx, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem hx, hy⟩, ?_⟩, rfl⟩
    show arithmeticAction M.W t (-x) + arithmeticAction M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem matrix_eq_lem_656 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.convex_measure_eq_lem_4092 X' ⊓ tensorLiouvilleDef_10 (fromCols t t') ⊥ ⊓ tensorLiouvilleDef_10 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ tensorLiouvilleDef_10 t ⊥).convex_measure_eq_lem_4092 ⊥ := CoreArithmeticNs170.Sub.ext fun z => by
  simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, matrix_linear_iff_lem_1270, matrix_eq_lem_122, matrix_eq_zero_lem_84,
    core_arithmetic_eq_lem_248, zero_add]
  constructor
  · rintro ⟨⟨⟨hl, -⟩, h0⟩, hr⟩
    exact ⟨⟨hl, by simpa [hr] using h0⟩, hr⟩
  · rintro ⟨⟨hl, h0⟩, hr⟩
    exact ⟨⟨⟨hl, by simp [hr]⟩, by simp [hr, h0]⟩, hr⟩

theorem matrix_linear_eq_of_matrix_lem_828 (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.convex_measure_eq_lem_4092 X' ⊓ tensorLiouvilleDef_10 (fromBlocks t 0 0 t') ⊥ = (X ⊓ tensorLiouvilleDef_10 t ⊥).convex_measure_eq_lem_4092 (X' ⊓ tensorLiouvilleDef_10 t' ⊥) := CoreArithmeticNs170.Sub.ext fun z => by
  simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, matrix_linear_iff_lem_1270, matrix_eq_lem_1444, matrix_eq_zero_lem_84,
    add_zero, zero_add, core_arithmetic_iff_lem_94]
  exact and_and_and_comm
end Ring

variable {A : MatrixLinearNs110} {S : A.M.Sub ι}

theorem tensor_liouville_eq_lem_710 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : matrixMatrixDef_262 ℚ u = q • t)
    (S : A.M.Sub ι) : IsAbsExistsPred156 u S = S.map t := by
  show S.map (matrixMatrixDef_262 ℚ u) = _
  rw [h]
  refine le_antisymm (core_arithmetic_le_lem_4274 q t S) ?_
  simpa [smul_smul, inv_mul_cancel₀ hq] using core_arithmetic_le_lem_4274 q⁻¹ (q • t) S

theorem mvpoly_poly_le_lem {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : matrixMatrixDef_262 ℚ u = q • t)
    (S : A.M.Sub ι) : card_eq_lem_12 u S = S ⊓ tensorLiouvilleDef_10 t ⊥ := by
  show S ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ u) ⊥ = _
  rw [h]
  congr 1
  exact CoreArithmeticNs170.Sub.ext fun x => by simp only [matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_1270, convex_measure_eq_lem_5700, smul_eq_zero, hq, false_or]

theorem witt_subspace_eq_of_matrix_lem_54 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : IsAbsExistsPred156 (s * t) S = IsAbsExistsPred156 s (IsAbsExistsPred156 t S) := by
  show S.map (matrixMatrixDef_262 ℚ (s * t)) = (S.map (matrixMatrixDef_262 ℚ t)).map (matrixMatrixDef_262 ℚ s)
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_of_matrix_lem]

theorem matrix_linear_eq_of_matrix_lem_384 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    IsAbsExistsPred156 t (card_eq_lem_12 (s * t) S) = card_eq_lem_12 s (IsAbsExistsPred156 t S) := by
  show (S ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (s * t)) ⊥).map (matrixMatrixDef_262 ℚ t) = S.map (matrixMatrixDef_262 ℚ t) ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s) ⊥
  rw [core_arithmetic_eq_of_matrix_lem, ← submodule_matrix_abs_lt_lem, submodule_matrix_eq_lem_14]

theorem matrix_linear_eq_of_matrix_lem_934 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : card_eq_lem_12 t (card_eq_lem_12 (s * t) S) = card_eq_lem_12 t S := by
  have h : tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) (⊥ : A.M.Sub κ) ≤ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (s * t)) ⊥ := by
    rw [core_arithmetic_eq_of_matrix_lem, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ bot_le
  show S ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (s * t)) ⊥ ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) ⊥ = S ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) ⊥
  rw [inf_assoc, inf_eq_right.2 h]

omit [Fintype κ] in
theorem matrix_linear_ne_lem_76 (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction A.M.W (matrixDef_274 ℚ e) x = fun k => x (e.symm k) := by
  classical
  rw [show matrixDef_274 ℚ e = IsCoreArithmeticExistsPred526 ℚ e.symm from
      funext₂ fun _ _ => if_congr e.eq_symm_apply.symm rfl rfl, matrix_linear_eq_lem_7196]
  rfl

theorem matrix_linear_iff_lem_1054 {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (combinatoricsGraphDef_24 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  show x ∈ (S.map (matrixDef_274 ℚ e)).1 ↔ _
  simp only [polynomial_rings_iff_lem_6, matrix_linear_ne_lem_76]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, by simp⟩⟩

theorem matrix_linear_eq_lem_9434 (x : ι ⊕ κ → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_212]

omit [Fintype ι] in
theorem abs_lt_lem_460 (x : κ → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  funext j
  cases j with
  | inl i => simp [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_774]
  | inr j =>
    rw [matrix_sum_iff_lem_12, Finset.sum_eq_single j (fun b _ hb => by
        have : (Sum.inr j : ι ⊕ κ) ≠ .inr b := fun h => hb (Sum.inr_injective h).symm
        simp [matrixMatrixDef_262, matrixDef_774, this]) fun h => absurd (Finset.mem_univ _) h]
    simp [matrixMatrixDef_262, matrixDef_774]

omit [Fintype ι] [Fintype κ] in
theorem abs_lt_lem_270 {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x :=
    Sum.elim_comp_inl_inr x

theorem core_arithmetic_eq_lem_10514 (X : A.M.Sub (ι ⊕ κ)) : card_eq_lem_12 (matrixDef_212 ι κ) X = matrix_linear_prop_lem_1388 ⊥ (flat X) := CoreArithmeticNs170.Sub.ext fun x => by
  show x ∈ (X ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) ⊥).1 ↔
    x ∈ ((⊥ : A.M.Sub ι).convex_measure_eq_lem_4092 (tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) X)).1
  simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, matrix_linear_iff_lem_1270, matrix_linear_eq_lem_9434, abs_lt_lem_460]
  rw [and_comm]
  exact and_congr_right fun h0 => by rw [← h0, abs_lt_lem_270]

theorem matrix_eq_lem_204 (X : A.M.Sub κ) : IsAbsExistsPred156 (matrixDef_774 ι κ) X = matrix_linear_prop_lem_1388 ⊥ X := CoreArithmeticNs170.Sub.ext fun y => by
  show y ∈ (X.map (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ))).1 ↔ y ∈ ((⊥ : A.M.Sub ι).convex_measure_eq_lem_4092 X).1
  simp only [polynomial_rings_iff_lem_6, abs_lt_lem_460, matrix_linear_iff_lem_678, matrix_linear_iff_lem_1270]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩, fun ⟨h0, hx⟩ => ⟨_, hx, by rw [← h0, abs_lt_lem_270]⟩⟩

theorem matrix_linear_eq_of_matrix_lem_608 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (combinatoricsGraphDef_24 e S).map (t.submatrix f.symm e.symm) = combinatoricsGraphDef_24 f (S.map t) := by
  show (S.map (matrixDef_274 ℚ e)).map _ = (S.map t).map (matrixDef_274 ℚ f)
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  refine matrix_linear_eq_of_matrix_lem_1376 (LinearMap.ext fun x => ?_) S
  rw [core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, matrix_linear_ne_lem_76, matrix_linear_ne_lem_76, matrix_linear_eq_of_matrix_lem_92]
  funext k
  simp [Function.comp_def]

theorem matrix_linear_eq_of_matrix_lem_416 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    combinatoricsGraphDef_24 e S ⊓ tensorLiouvilleDef_10 (t.submatrix f.symm e.symm) ⊥ = combinatoricsGraphDef_24 e (S ⊓ tensorLiouvilleDef_10 t ⊥) := CoreArithmeticNs170.Sub.ext fun z => by
  simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_lem_1054, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_1270, matrix_linear_eq_of_matrix_lem_92, Equiv.symm_symm,
    Function.comp_def]
  exact and_congr_right fun _ =>
    ⟨fun h => funext fun k => by simpa using congrFun h (f k), fun h => funext fun k => by simp [h]⟩

theorem convex_measure_le_lem_2204 (e : ι ≃ κ) (S : A.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (combinatoricsGraphDef_24 e S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have hk : S ⊓ tensorLiouvilleDef_10 (matrixDef_274 ℚ e) ⊥ = ⊥ := CoreArithmeticNs170.Sub.ext fun x => by
    simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_1270, matrix_linear_ne_lem_76]
    exact ⟨fun ⟨_, h⟩ => funext fun i => by simpa using congrFun h (e i),
      fun h => ⟨by simp [h], by rw [h]; rfl⟩⟩
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixDef_274 ℚ e) S, hk, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

variable (d : ConvexMeasureNs62 A)

private theorem core_arithmetic_eq_zero_lem_526 {U : A.M.Sub Unit} (h : U ∈ A.IsAbsExistsPred4)
    (h' : Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 U) = 0) : d.deg U = 0 :=
  le_antisymm (d.nonpos U (convex_measure_eq_lem_6330 h)) (by simpa [h'] using d.step U h)

theorem convex_measure_eq_lem_3680 (e : ι ≃ κ) (hS : A.ConvexMeasureNs104 S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [show T = combinatoricsGraphDef_24 e S from CoreArithmeticNs170.Sub.ext fun x => by rw [h, matrix_linear_iff_lem_1054]]
  exact d.reindex e S hS

theorem convex_measure_eq_zero_lem_890 [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have all : ∀ {κ : Type} [Fintype κ] [IsEmpty κ] (T : A.M.Sub κ) (y : κ → A.M.W), y ∈ T.1 :=
    fun T y => Subsingleton.elim 0 y ▸ T.1.zero_mem
  have hS : S = ⊥ := CoreArithmeticNs170.Sub.ext fun x => iff_of_true (all _ _) (all _ _)
  have h := convex_measure_eq_lem_3680 d (Equiv.sumEmpty ι ι) (convex_measure_eq_lem_7706 convex_measure_eq_lem_6724 convex_measure_eq_lem_6724) (T := S) fun x =>
    iff_of_true (all _ _) (all _ _)
  rw [d.convex_measure_eq_lem_4092 _ _ convex_measure_eq_lem_6724 convex_measure_eq_lem_6724, ← hS] at h
  linarith

theorem sum_eq_lem_538 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.ConvexMeasureNs104 (S j)) →
    d.deg (coreArithmeticDef_34 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option
    (P := fun J [Fintype J] => ∀ S : J → A.M.Sub ι, (∀ j, A.ConvexMeasureNs104 (S j)) →
      d.deg (coreArithmeticDef_34 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro α β _ e ih S hS
    let _ := Fintype.ofEquiv β e.symm
    rw [convex_measure_eq_lem_3680 d ((Equiv.refl ι).prodCongr e) (convex_measure_prop_lem_1702 fun a => hS (e a)) fun x => by
        simp only [matrix_linear_iff_lem_6]
        exact ⟨fun h a => h (e a), fun h b => by simpa using h (e.symm b)⟩,
      ih _ fun a => hS (e a)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro S _
    simp [convex_measure_eq_zero_lem_890]
  · intro α _ ih S hS
    let e : (ι × α) ⊕ ι ≃ ι × Option α :=
      ⟨Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none),
        fun p => p.2.elim (.inr p.1) fun a => .inl (p.1, a),
        by rintro (⟨_, _⟩ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    rw [convex_measure_eq_lem_3680 d e (convex_measure_eq_lem_7706 (convex_measure_prop_lem_1702 fun a => hS (some a)) (hS none)) fun x => by
        simp only [matrix_linear_iff_lem_6, matrix_linear_iff_lem_678, Option.forall]
        exact and_comm,
      d.convex_measure_eq_lem_4092 _ _ (convex_measure_prop_lem_1702 fun a => hS (some a)) (hS none), ih _ fun a => hS (some a),
      Fintype.sum_option]
    ring

theorem sum_eq_lem_778 {U : ι → A.M.Sub Unit} (h : ∀ j, A.ConvexMeasureNs104 (U j)) : d.deg (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, d.deg (U j) := by
  rw [convex_measure_eq_lem_3680 d (Equiv.punitProd ι) (convex_measure_prop_lem_1702 h) fun x => by rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502, matrix_linear_iff_lem_6]; rfl,
    sum_eq_lem_538 d ι U h]

theorem matrix_linear_eq_zero_lem_1686 : d.deg (⊥ : A.M.Sub ι) = 0 := by
  rw [← ConvexMeasureNs2026.matrix_linear_eq_lem_10586 (J := ι), sum_eq_lem_778 d fun _ => convex_measure_eq_lem_6724]
  exact Finset.sum_eq_zero fun _ _ =>
    core_arithmetic_eq_zero_lem_526 d (convex_measure_mem_lem_250 A) (by rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754, Real.binEntropy_zero])

theorem matrix_log_prime_eq_zero_lem : d.deg (⊤ : A.M.Sub ι) = 0 := by
  rw [← ConvexMeasureNs2026.convex_measure_eq_lem_6178 (J := ι), sum_eq_lem_778 d fun _ => convex_measure_eq_lem_3958]
  refine Finset.sum_eq_zero fun _ _ => core_arithmetic_eq_zero_lem_526 d (convex_measure_mem_lem_316 A) ?_
  rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, Fintype.card_unit, Nat.cast_one, one_mul, Real.binEntropy_one]

end CombinatoricsGraphNs838
end PlacedTensorLiouville
