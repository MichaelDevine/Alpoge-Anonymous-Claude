module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix262
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs3282
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Matrix
universe u

section Calculus
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ μ ι' κ' : Type}

theorem matrix_eq_lem_2326 (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℤ t = t := by ext; simp
theorem matrix_inj_exists_lem_8 [DecidableEq ι] : matrixMatrixDef_262 R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_eq_zero_lem_132 : matrixMatrixDef_262 R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem core_arithmetic_eq_of_matrix_lem_752 (t : Matrix κ ι ℤ) : matrixMatrixDef_262 R (-t) = -matrixMatrixDef_262 R t := by ext; simp
theorem matrix_linear_eq_lem_5248 (f : κ → ι) : matrixMatrixDef_262 R (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 R f := submodule_iff_lem_204 (Int.castRingHom R) f
theorem matrix_eq_lem_312 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 R (s * t) = matrixMatrixDef_262 R s * matrixMatrixDef_262 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem core_arithmetic_eq_of_matrix_lem_584 (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    matrixMatrixDef_262 R (fromRows s t) = fromRows (matrixMatrixDef_262 R s) (matrixMatrixDef_262 R t) := fromRows_map ..
theorem core_arithmetic_eq_of_matrix_lem_40 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    matrixMatrixDef_262 R (fromCols s t) = fromCols (matrixMatrixDef_262 R s) (matrixMatrixDef_262 R t) := fromCols_map ..
theorem core_arithmetic_eq_of_matrix_lem_130 (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    matrixMatrixDef_262 R (fromBlocks s 0 0 t) = fromBlocks (matrixMatrixDef_262 R s) 0 0 (matrixMatrixDef_262 R t) := by
  rw [matrixMatrixDef_262, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
theorem matrix_exists_lem_248 [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • matrixMatrixDef_262 ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem core_arithmetic_eq_of_matrix_lem_222 (s : Matrix κ ι R) (t : Matrix μ ι R) :
    tensorLiouvilleDef_10 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = tensorLiouvilleDef_10 s ⊥ ⊓ tensorLiouvilleDef_10 t ⊥ :=
  submodule_iff_lem_212 fun x => by simp [matrix_eq_lem_2080, funext_iff]

theorem core_arithmetic_le_of_matrix_lem_36 (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    submodule_abs_le_of_matrix_lem v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (matrix_le_lem_6 _ ((h i).trans (matrix_mem_lem_262 V).ge)).trans (sum_le_of_matrix_lem_28 _ V)

theorem matrix_eq_lem_180 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (fromCols v v') (Sum.elim U U') = submodule_abs_le_of_matrix_lem v U ⊔ submodule_abs_le_of_matrix_lem v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [submodule_abs_le_of_matrix_lem, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl

theorem core_arithmetic_eq_of_matrix_lem_310 (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (fromBlocks v 0 0 v') (Sum.elim U U') = (submodule_abs_le_of_matrix_lem v U).convex_measure_eq_lem_4092 (submodule_abs_le_of_matrix_lem v' U') := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.matrix_eq_lem (Sub.convex_measure_eq_lem_4092 _ _), e, matrix_eq_lem_624, convex_measure_eq_of_matrix_lem, convex_measure_eq_of_matrix_lem, ← matrix_eq_lem_180, fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]

theorem matrix_eq_lem_2624 (U : κ → M.Sub Unit) : Sub.coreArithmeticDef_34 U = submodule_abs_le_of_matrix_lem (IsCoreArithmeticExistsPred526 R Prod.snd) U := by
  classical
  have e : (fun j p : Unit × κ => IsCoreArithmeticExistsPred526 R Prod.snd j p.2) = (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [IsCoreArithmeticExistsPred526, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [convex_measure_eq_of_matrix_lem_92, e, Sub.matrix_eq_lem]

theorem core_arithmetic_eq_of_matrix_lem_714 (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.convex_measure_eq_lem_4092 X' ⊓ tensorLiouvilleDef_10 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ tensorLiouvilleDef_10 k ⊥).map p ⊓ (X' ⊓ tensorLiouvilleDef_10 k' ⊥).map p' := by
  refine submodule_iff_lem_212 fun y => ?_
  have elim : ∀ (a : κ → M.W) (b : κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [core_arithmetic_eq_of_matrix_lem_222, polynomial_rings_iff_lem_6, matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_1444, matrix_eq_lem_122, matrix_eq_zero_lem_84,
    polynomial_rings_eq_lem_5172, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus

structure CoreArithmeticCalculusNs (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [val_fld_3768 : Fintype ρ]
  [val_fld_5940 : Fintype κ]
  [val_fld_1336 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] CoreArithmeticCalculusNs.val_fld_3768 CoreArithmeticCalculusNs.val_fld_5940 CoreArithmeticCalculusNs.val_fld_1336

namespace CoreArithmeticCalculusNs
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R}

def eval (d : CoreArithmeticCalculusNs A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R d.v) (fun i => U (d.a i)) ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 R d.k) ⊥).map (matrixMatrixDef_262 R d.p)

def gen (a : A) : CoreArithmeticCalculusNs A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : CoreArithmeticCalculusNs A ι) : CoreArithmeticCalculusNs A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def convex_measure_prop_lem_8 (d d' : CoreArithmeticCalculusNs A ι) : CoreArithmeticCalculusNs A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem matrix_eq_lem_812 (a : A) : (gen a).eval U = U a := by
  change (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R (1 : Matrix Unit Unit ℤ)) (fun _ => U a) ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 R (0 : Matrix Unit Unit ℤ)) ⊥).map
    (matrixMatrixDef_262 R (1 : Matrix Unit Unit ℤ)) = U a
  rw [matrix_inj_exists_lem_8, matrix_eq_zero_lem_132, matrix_abs_lt_lem, inf_top_eq, Sub.matrix_eq_lem, submodule_abs_le_of_matrix_lem, Finset.univ_unique, Finset.sup_singleton]
  exact Sub.matrix_eq_lem _

theorem core_arithmetic_eq_of_matrix_lem_12 (t : Matrix κ ι ℤ) (d : CoreArithmeticCalculusNs A ι) : (d.map t).eval U = (d.eval U).map (matrixMatrixDef_262 R t) := by
  rw [eval, eval, Sub.matrix_eq_lem_46, ← matrix_eq_lem_312]; rfl

theorem core_arithmetic_eq_lem_4156 (d d' : CoreArithmeticCalculusNs A ι) : (d.convex_measure_prop_lem_8 d').eval U = d.eval U ⊓ d'.eval U := by
  have e : (fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← core_arithmetic_eq_of_matrix_lem_714, ← core_arithmetic_eq_of_matrix_lem_310, ← e, ← core_arithmetic_eq_of_matrix_lem_130, ← core_arithmetic_eq_of_matrix_lem_130, ← core_arithmetic_eq_of_matrix_lem_752,
    ← core_arithmetic_eq_of_matrix_lem_40, ← core_arithmetic_eq_of_matrix_lem_584, ← matrix_eq_zero_lem_132, ← core_arithmetic_eq_of_matrix_lem_40]
  rfl

theorem mvpoly_poly_eq_lem_1350 {M : CoreArithmeticNs170.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : ConvexMeasureNs104 (Set.range U) ι S) : ∃ d : CoreArithmeticCalculusNs A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.mvpoly_poly_abs_eq_lem
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := matrix_exists_lem_248 k
  obtain ⟨c', p', hc', rfl⟩ := matrix_exists_lem_248 p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, IsCoreArithmeticExistsPred526 ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [matrix_linear_eq_of_matrix_lem_842 hc', matrix_linear_eq_of_matrix_lem_1384 hc, matrix_eq_lem_2624, ← funext ha, ← matrix_linear_eq_lem_5248 (R := ℚ)]
  rfl

theorem core_arithmetic_eq_lem_4750 {M : ConvexMeasureNs826.{u} R} (U : A → M.Sub Unit) (d : CoreArithmeticCalculusNs A ι) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (d.eval U) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R (d.k * d.v)) fun i => U (d.a i)) := by
  set X : M.Sub d.ρ := submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R d.v) fun i => U (d.a i)
  have h₁ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 R d.k) X
  have h₂ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 R (fromRows d.k d.p)) X
  have h₃ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 R d.p) (X ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 R d.k) ⊥)
  rw [inf_assoc, ← core_arithmetic_eq_of_matrix_lem_222, ← core_arithmetic_eq_of_matrix_lem_584] at h₃
  rw [matrix_eq_lem_312, matrix_eq_lem_312, ← convex_measure_eq_of_matrix_lem, ← convex_measure_eq_of_matrix_lem, eval]
  linarith
end CoreArithmeticCalculusNs

end CoreArithmeticNs3282
end PlacedTensorLiouville
