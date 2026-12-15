module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphNs838
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem matrix_lt_lem_2 [DecidableEq ι] : matrixMatrixDef_262 ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_eq_zero_lem_2 : matrixMatrixDef_262 ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem core_arithmetic_eq_of_matrix_lem [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (s * t) = matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem matrix_linear_eq_lem_72 (s t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (s - t) = matrixMatrixDef_262 ℚ s - matrixMatrixDef_262 ℚ t := Matrix.map_sub _ Int.cast_sub _ _

theorem matrix_eq_lem_968 (q : ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (q • t) = (q : ℚ) • matrixMatrixDef_262 ℚ t := by ext; simp

theorem matrix_linear_eq_of_matrix_lem_660 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    matrixMatrixDef_262 ℚ (fromCols t t') = fromCols (matrixMatrixDef_262 ℚ t) (matrixMatrixDef_262 ℚ t') := Matrix.fromCols_map _ _ _

theorem matrix_linear_eq_of_matrix_lem_838 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    matrixMatrixDef_262 ℚ (fromRows t t') = fromRows (matrixMatrixDef_262 ℚ t) (matrixMatrixDef_262 ℚ t') := Matrix.fromRows_map _ _ _

theorem matrix_linear_eq_of_matrix_lem_1402 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    matrixMatrixDef_262 ℚ (fromBlocks t 0 0 t') = fromBlocks (matrixMatrixDef_262 ℚ t) 0 0 (matrixMatrixDef_262 ℚ t') := by
  simp [matrixMatrixDef_262, Matrix.fromBlocks_map]

theorem matrix_inj_lt_lem : Function.Injective (matrixMatrixDef_262 ℚ : Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem matrix_lt_lem_60 (t : Matrix κ ι ℚ) : 0 < matrixProdMatrixDef_6 t := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem matrix_linear_eq_of_matrix_lem_1218 (t : Matrix κ ι ℚ) : matrixMatrixDef_262 ℚ (matrixMatrixDef_140 t) = (matrixProdMatrixDef_6 t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ matrixProdMatrixDef_6 t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int : (matrixProdMatrixDef_6 t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, matrixMatrixDef_140, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]

theorem core_arithmetic_ne_zero_lem_692 (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ matrixMatrixDef_262 ℚ u = (q : ℚ) • t :=
  ⟨matrixProdMatrixDef_6 t, matrixMatrixDef_140 t, by exact_mod_cast (matrix_lt_lem_60 t).ne', by exact_mod_cast matrix_linear_eq_of_matrix_lem_1218 t⟩

theorem matrix_exists_lem_54 (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ matrixMatrixDef_262 ℚ u = (q : ℚ) • t ∧ matrixMatrixDef_262 ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := core_arithmetic_ne_zero_lem_692 t
  obtain ⟨q', u', hq', h'⟩ := core_arithmetic_ne_zero_lem_692 t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [matrix_eq_lem_968, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [matrix_eq_lem_968, h', smul_smul, Int.cast_mul]

section Ring
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem matrix_linear_eq_lem_1400 (h : X ≤ tensorLiouvilleDef_10 (t - t') ⊥) {x} (hx : x ∈ X.1) : arithmeticAction M.W t x = arithmeticAction M.W t' x := by
  have := submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 (h hx))
  rwa [matrix_eq_lem_788, sub_eq_zero] at this

theorem matrix_linear_eq_of_zmod_lem (h : X ≤ tensorLiouvilleDef_10 (t - t') ⊥) : X.map t = X.map t' :=
  submodule_iff_lem_212 fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [matrix_linear_eq_lem_1400 h hx]

theorem matrix_eq_lem_1124 (h : X ≤ tensorLiouvilleDef_10 (t - t') ⊥) : X ⊓ tensorLiouvilleDef_10 t ⊥ = X ⊓ tensorLiouvilleDef_10 t' ⊥ :=
  submodule_iff_lem_212 fun _ => and_congr_right fun hx => matrix_linear_iff_of_matrix_lem.trans (matrix_linear_eq_lem_1400 h hx ▸ matrix_linear_iff_of_matrix_lem.symm)

theorem matrix_eq_lem_1560 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.convex_measure_eq_lem_4092 X' ⊓ tensorLiouvilleDef_10 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ tensorLiouvilleDef_10 t' (X.map t) := submodule_iff_lem_212 fun y => by
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_122, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change arithmeticAction M.W t (-x) + arithmeticAction M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem matrix_eq_lem_656 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.convex_measure_eq_lem_4092 X' ⊓ tensorLiouvilleDef_10 (fromCols t t') ⊥ ⊓ tensorLiouvilleDef_10 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ tensorLiouvilleDef_10 t ⊥).convex_measure_eq_lem_4092 ⊥ := submodule_iff_lem_212 fun x => by
  simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_122, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]

theorem matrix_linear_eq_of_matrix_lem_828 (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.convex_measure_eq_lem_4092 X' ⊓ tensorLiouvilleDef_10 (fromBlocks t 0 0 t') ⊥ = (X ⊓ tensorLiouvilleDef_10 t ⊥).convex_measure_eq_lem_4092 (X' ⊓ tensorLiouvilleDef_10 t' ⊥) := submodule_iff_lem_212 fun x => by
  simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_1444, matrix_eq_zero_lem_84, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring

variable {A : MatrixLinearNs110} {S : A.M.Sub ι}

theorem tensor_liouville_eq_lem_710 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : matrixMatrixDef_262 ℚ u = q • t)
    (S : A.M.Sub ι) : IsAbsExistsPred156 u S = S.map t := by rw [IsAbsExistsPred156, h, matrix_linear_eq_of_matrix_lem_842 hq.isUnit]

theorem mvpoly_poly_le_lem {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : matrixMatrixDef_262 ℚ u = q • t)
    (S : A.M.Sub ι) : card_eq_lem_12 u S = S ⊓ tensorLiouvilleDef_10 t ⊥ := by rw [card_eq_lem_12, h, matrix_linear_eq_of_matrix_lem_1384 hq.isUnit]

theorem witt_subspace_eq_of_matrix_lem_54 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : IsAbsExistsPred156 (s * t) S = IsAbsExistsPred156 s (IsAbsExistsPred156 t S) := by
  rw [IsAbsExistsPred156, core_arithmetic_eq_of_matrix_lem, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]

theorem matrix_linear_eq_of_matrix_lem_384 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    IsAbsExistsPred156 t (card_eq_lem_12 (s * t) S) = card_eq_lem_12 s (IsAbsExistsPred156 t S) := by rw [card_eq_lem_12, core_arithmetic_eq_of_matrix_lem, ← submodule_matrix_abs_lt_lem, IsAbsExistsPred156, submodule_matrix_eq_lem_14]

theorem matrix_linear_eq_of_matrix_lem_934 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : card_eq_lem_12 t (card_eq_lem_12 (s * t) S) = card_eq_lem_12 t S := by
  rw [card_eq_lem_12, card_eq_lem_12, core_arithmetic_eq_of_matrix_lem, ← submodule_matrix_abs_lt_lem, inf_assoc, ← matrix_eq_lem_32, inf_bot_eq]

omit [Fintype κ] in
theorem matrix_linear_ne_lem_76 (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction A.M.W (matrixDef_274 ℚ e) x = fun k => x (e.symm k) :=
  matrix_linear_eq_of_matrix_lem_370 e.symm _ (fun k => by simp [matrixDef_274]) (fun k i h => by simp [matrixDef_274, ← Equiv.eq_symm_apply, h]) x

theorem matrix_linear_iff_lem_1054 {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (combinatoricsGraphDef_24 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [matrix_linear_ne_lem_76] using hz
  · exact fun h => ⟨_, h, by simp [matrix_linear_ne_lem_76]⟩

theorem matrix_linear_eq_lem_9434 (x : ι ⊕ κ → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) x = fun i => x (.inl i) :=
  matrix_linear_eq_of_matrix_lem_370 Sum.inl _ (fun k => by simp [matrixDef_212]) (fun k i h => by simp [matrixDef_212, h]) x

omit [Fintype ι] in
theorem abs_lt_lem_460 (x : κ → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [matrix_sum_iff_lem_12, matrixDef_774]

omit [Fintype ι] [Fintype κ] in
theorem abs_lt_lem_270 {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

theorem core_arithmetic_eq_lem_10514 (X : A.M.Sub (ι ⊕ κ)) : card_eq_lem_12 (matrixDef_212 ι κ) X = matrix_linear_prop_lem_1388 ⊥ (flat X) := submodule_iff_lem_212 fun x => by
  simp only [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_678, submodule_iff_lem_2, matrix_linear_eq_lem_9434, abs_lt_lem_460]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, abs_lt_lem_270]

theorem matrix_eq_lem_204 (X : A.M.Sub κ) : IsAbsExistsPred156 (matrixDef_774 ι κ) X = matrix_linear_prop_lem_1388 ⊥ X := submodule_iff_lem_212 fun y => by
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, submodule_iff_lem_2, abs_lt_lem_460]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, abs_lt_lem_270]⟩

theorem matrix_linear_eq_of_matrix_lem_608 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (combinatoricsGraphDef_24 e S).map (t.submatrix f.symm e.symm) = combinatoricsGraphDef_24 f (S.map t) := by
  refine Subtype.ext ?_
  simp only [matrix_eq_lem_12, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [matrix_linear_ne_lem_76, matrix_linear_eq_of_matrix_lem_92, Function.comp_def]

theorem matrix_linear_eq_of_matrix_lem_416 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    combinatoricsGraphDef_24 e S ⊓ tensorLiouvilleDef_10 (t.submatrix f.symm e.symm) ⊥ = combinatoricsGraphDef_24 e (S ⊓ tensorLiouvilleDef_10 t ⊥) := submodule_iff_lem_212 fun x => by
  simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_1054, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_linear_eq_of_matrix_lem_92, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => arithmeticAction A.M.W t (fun i => x (e i)) k = 0)

theorem convex_measure_le_lem_2204 (e : ι ≃ κ) (S : A.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (combinatoricsGraphDef_24 e S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have : S ⊓ tensorLiouvilleDef_10 (matrixDef_274 ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hx.2)
    rw [matrix_linear_ne_lem_76] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixDef_274 ℚ e) S, this, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

variable (d : ConvexMeasureNs62 A)

theorem convex_measure_eq_lem_3680 (e : ι ≃ κ) (hS : A.ConvexMeasureNs104 S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (submodule_iff_lem_212 fun x => (h x).trans matrix_linear_iff_lem_1054.symm)

theorem convex_measure_eq_zero_lem_890 [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have hS : A.ConvexMeasureNs104 S := matrix_linear_eq_lem_11300 ⊥ S ▸ convex_measure_eq_lem_6724
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (convex_measure_eq_lem_7706 hS hS)
  rw [matrix_linear_eq_lem_11300 (combinatoricsGraphDef_24 _ _) S, d.convex_measure_eq_lem_4092 S S hS hS] at h
  linarith

theorem sum_eq_lem_538 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.ConvexMeasureNs104 (S j)) →
    d.deg (coreArithmeticDef_34 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι, (∀ j, A.ConvexMeasureNs104 (S j)) →
    d.deg (coreArithmeticDef_34 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine convex_measure_eq_lem_3680 d ((Equiv.refl ι).prodCongr e) (convex_measure_prop_lem_1702 fun j => hS (e j)) fun x => ?_
    rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_6]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (convex_measure_eq_zero_lem_890 d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.ConvexMeasureNs104 (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.convex_measure_eq_lem_4092 _ _ (hS none) (convex_measure_prop_lem_1702 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine convex_measure_eq_lem_3680 d e (convex_measure_eq_lem_7706 (hS none) (convex_measure_prop_lem_1702 hS')) fun x => ?_
    rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_678, matrix_linear_iff_lem_6, Option.forall]
    rfl

theorem sum_eq_lem_778 {U : ι → A.M.Sub Unit} (h : ∀ j, A.ConvexMeasureNs104 (U j)) : d.deg (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, d.deg (U j) := by
  rw [← sum_eq_lem_538 d ι U h]
  refine convex_measure_eq_lem_3680 d (Equiv.uniqueProd ι Unit) (convex_measure_prop_lem_1702 h) fun x => ?_
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502, matrix_linear_iff_lem_6]
  rfl

theorem matrix_linear_eq_zero_lem_1686 : d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ convex_measure_eq_lem_6724) (by
    simpa [ConvexMeasureNs826.convex_measure_eq_zero_lem_754] using d.step ⊥ A.convex_measure_mem_lem_250)
  have e : (⊥ : A.M.Sub ι) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun _ => ⊥ := submodule_iff_lem_212 fun x => by
    simp only [ConvexMeasureNs2026.matrix_linear_iff_lem_502, submodule_iff_lem_2, funext_iff, forall_const, Pi.zero_apply]
  rw [e, sum_eq_lem_778 d fun _ => convex_measure_eq_lem_6724, unit, Finset.sum_const_zero]

theorem matrix_log_prime_eq_zero_lem : d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ convex_measure_eq_lem_3958) (by
    simpa [ConvexMeasureNs826.card_eq_lem_38, A.mass] using d.step ⊤ A.convex_measure_mem_lem_316)
  have e : (⊤ : A.M.Sub ι) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun _ => ⊤ := submodule_iff_lem_212 fun x => by
    simp only [ConvexMeasureNs2026.matrix_linear_iff_lem_502, submodule_iff_lem_4, implies_true]
  rw [e, sum_eq_lem_778 d fun _ => convex_measure_eq_lem_3958, unit, Finset.sum_const_zero]

end CombinatoricsGraphNs838
end PlacedTensorLiouville
